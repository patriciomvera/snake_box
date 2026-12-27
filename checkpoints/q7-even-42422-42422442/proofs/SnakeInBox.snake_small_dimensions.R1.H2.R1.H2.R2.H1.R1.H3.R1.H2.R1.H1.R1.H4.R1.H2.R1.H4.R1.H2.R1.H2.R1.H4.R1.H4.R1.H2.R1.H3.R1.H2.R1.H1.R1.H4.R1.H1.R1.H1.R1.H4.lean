import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1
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
private def s28986 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3195205) (lf 57349) (lf 57349)) (node (lf 319523) (lf 113259898847256) (lf 319523) (lf 319523)) (node (lf 97926681115941660810297348) (lf 1004399485335765034) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1990851) (lf 8781496947082539794470) (lf 1990851) (lf 1990851))) (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1044931881915957384) (lf 9150503881753393463326) (lf 1044931881915957384) (lf 1044931881915957384)) (node (lf 114912724082829) (lf 8707800026287440527368) (lf 114912724082829) (lf 114912724082829)) (lf 16040960235)) (node (node (lf 1187857) (lf 1597484) (lf 1187857) (lf 1187857)) (node (lf 106114751733905) (lf 1008911876090232884) (lf 106114751733905) (lf 106114751733905)) (node (lf 1990867) (lf 6936741461720796839950) (lf 1990867) (lf 1990867)) (lf 16577781943)) (node (node (lf 3691192343) (lf 1143993478645383184) (lf 3691192343) (lf 3691192343)) (node (lf 103916399583387) (lf 116561923440716) (lf 103916399583387) (lf 103916399583387)) (node (lf 614427) (lf 846770199171924010) (lf 614427) (lf 614427)) (lf 3178761))) (node (node (node (lf 1597579) (lf 3440975) (lf 1597579) (lf 1597579)) (node (lf 125355399856260) (lf 1144006672784883740) (lf 125355399856260) (lf 125355399856260)) (node (lf 13490512007) (lf 1062965522482430002) (lf 13490512007) (lf 13490512007)) (node (lf 16443580645) (lf 9003056036550084984874) (lf 16443580645) (lf 16443580645))) (node (node (lf 7379454313395251101828) (lf 10939924496) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 59926403964965) (lf 7600923341861002149928) (lf 59926403964965) (lf 59926403964965)) (node (lf 8707854109071898083468) (lf 747685508469276684) (lf 8707854109071898083468) (lf 8707854109071898083468)) (lf 15906726093)) (node (node (lf 79724190736521) (lf 900827140340645946) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538661834789) (lf 17046683700) (lf 33538661834789) (lf 33538661834789)) (node (lf 680007) (lf 1071944682177413140) (lf 680007) (lf 680007)) (lf 136905574121688)) (node (node (lf 119307280490633) (lf 112159850332176) (lf 119307280490633) (lf 119307280490633)) (node (lf 35738221912093) (lf 136354475212896) (lf 35738221912093) (lf 35738221912093)) (node (lf 9224371956932425629850) (lf 1098976176351641650) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 3178773))) (node (node (node (lf 10000343173) (lf 3318163) (lf 10000343173) (lf 10000343173)) (node (lf 22542605918217) (lf 927847081589604380) (lf 22542605918217) (lf 22542605918217)) (node (lf 128106595147913) (lf 720654014831771656) (lf 128106595147913) (lf 128106595147913)) (node (lf 15638257863) (lf 9002857882564526833714) (lf 15638257863) (lf 15638257863))) (node (node (lf 1155085) (lf 13086654492) (lf 1155085) (lf 1155085)) (node (lf 11879669903) (lf 112155286732844) (lf 11879669903) (lf 11879669903)) (node (lf 8781650092566125265038) (lf 6936723446222775697420) (lf 8781650092566125265038) (lf 8781650092566125265038)) (lf 7852679219)) (node (node (lf 6493974569610265067656) (lf 13087801408) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 1107986125593821334) (lf 9150449853951027707962) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2023623) (lf 8707655917696434176020) (lf 2023623) (lf 2023623)) (lf 16443613405)) (node (node (lf 837756402512576650) (lf 6862900447727854010392) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 1532087) (lf 122606285078542) (lf 1532087) (lf 1532087)) (node (lf 778271) (lf 6936723459416915230756) (lf 778271) (lf 778271)) (lf 3522847))) (node (node (node (lf 11208302727) (lf 3244397) (lf 11208302727) (lf 11208302727)) (node (lf 57727649128457) (lf 92369580261406) (lf 57727649128457) (lf 57727649128457)) (node (lf 5302214667) (lf 6936714436824497684488) (lf 5302214667) (lf 5302214667)) (lf 136904835915945)) (node (node (lf 112159850864772) (lf 864780749256523806) (lf 112159850864772) (lf 112159850864772)) (node (lf 16040386703) (lf 1144030862041055276) (lf 16040386703) (lf 16040386703)) (node (lf 123709085573321) (lf 9002812825677532119052) (lf 123709085573321) (lf 123709085573321)) (lf 136905641205973)) (node (node (lf 46732801155093) (lf 17047249022) (lf 46732801155093) (lf 46732801155093)) (node (lf 4362412057) (lf 9150539929242110165056) (lf 4362412057) (lf 4362412057)) (node (lf 14564368585) (lf 882795697656070180) (lf 14564368585) (lf 14564368585)) (lf 8523817057)) (node (node (lf 88521357598865) (lf 1116976278525083672) (lf 88521357598865) (lf 88521357598865)) (node (lf 12953559217) (lf 129757338665068) (lf 12953559217) (lf 12953559217)) (node (lf 876647) (lf 8707664933691781955620) (lf 876647) (lf 876647)) (lf 3178801)))) (node (node (node (node (lf 77978150488493595035746308) (lf 3342661) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 123155503644696) (lf 1368227) (lf 1368227)) (node (lf 125908377215173) (lf 950367284923760682) (lf 125908377215173) (lf 125908377215173)) (node (lf 1876069) (lf 7674638261661448142890) (lf 1876069) (lf 1876069))) (node (node (lf 84122371432583) (lf 3506559) (lf 84122371432583) (lf 84122371432583)) (node (lf 10994520700901422022666) (lf 123155906297886) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 130306155323589) (lf 6936615359831718608908) (lf 130306155323589) (lf 130306155323589)) (lf 16846282987)) (node (node (lf 26939175854089) (lf 107215269134388) (lf 26939175854089) (lf 26939175854089)) (node (lf 92484965266054652776169490) (lf 1117002666804314164) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 102762974726248130400632900) (lf 8560136005003482988558) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 8121147497)) (node (node (lf 10671562903) (lf 100065222246416) (lf 10671562903) (lf 10671562903)) (node (lf 16845856939) (lf 116562057658446) (lf 16845856939) (lf 16845856939)) (node (lf 1810643) (lf 1062942981286101034) (lf 1810643) (lf 1810643)) (lf 3178765))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (node (lf 10847144904496058220550) (lf 100059182432284) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 8486430125394151096454) (lf 1004417078730031164) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 15906676933) (lf 9002812845468741419056) (lf 15906676933) (lf 15906676933))) (node (node (lf 1006739467) (lf 107212584681496) (lf 1006739467) (lf 1006739467)) (node (lf 33538393350181) (lf 109962437656616) (lf 33538393350181) (lf 33538393350181)) (node (lf 61028197556295) (lf 882793497290637324) (lf 61028197556295) (lf 61028197556295)) (lf 69826438324303)) (node (node (lf 97316511015049) (lf 1008913531397734458) (lf 97316511015049) (lf 97316511015049)) (node (lf 7852236853) (lf 105565330604086) (lf 7852236853) (lf 7852236853)) (node (lf 103367511432038938879508502) (lf 6567779561946705330196) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 2089211)) (node (node (lf 972861642219094152) (lf 123154966773776) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559227) (lf 116009215262728) (lf 12953559227) (lf 12953559227)) (node (lf 6241820749) (lf 1062952876890751036) (lf 6241820749) (lf 6241820749)) (lf 3424537))) (node (node (node (lf 11074117765) (lf 3514795) (lf 11074117765) (lf 11074117765)) (node (lf 57727649128487) (lf 13422362652) (lf 57727649128487) (lf 57727649128487)) (node (lf 128106595131529) (lf 6936642379230459625480) (lf 128106595131529) (lf 128106595131529)) (node (lf 16040911015) (lf 8707746011679214305340) (lf 16040911015) (lf 16040911015))) (node (node (lf 42333143965709) (lf 107214866432028) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040468647) (lf 12214255660) (lf 16040468647) (lf 16040468647)) (node (lf 53331750412365) (lf 7231889365801174908940) (lf 53331750412365) (lf 53331750412365)) (lf 16846315699)) (node (node (lf 7674638256168252833928) (lf 13691805772) (lf 7674638256168252833928) (lf 7674638256168252833928)) (node (lf 8120623157) (lf 9150512904345811009594) (lf 8120623157) (lf 8120623157)) (node (lf 1777753) (lf 9002812830075578630164) (lf 1777753) (lf 1777753)) (lf 137455329968348)) (node (node (lf 10478164998020038606868) (lf 9371657641756916432920) (lf 10478164998020038606868) (lf 10478164998020038606868)) (node (lf 2089147) (lf 950352989795991572) (lf 2089147) (lf 2089147)) (node (lf 1826975) (lf 6936741473815424745508) (lf 1826975) (lf 1826975)) (lf 3260709))) (node (node (node (lf 11208417415) (lf 3342703) (lf 11208417415) (lf 11208417415)) (node (lf 128104447402149) (lf 10603626526) (lf 128104447402149) (lf 128104447402149)) (node (lf 15772278987) (lf 6936741458422261956616) (lf 15772278987) (lf 15772278987)) (lf 136904835670185)) (node (node (lf 9961593089371192508422) (lf 1008913529518686238) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 35737416605737) (lf 900819985864507444) (lf 35737416605737) (lf 35737416605737)) (node (lf 114912724066449) (lf 8707709956493916209164) (lf 114912724066449) (lf 114912724066449)) (lf 8523817079)) (node (node (lf 117108257235091) (lf 9150269686876188377104) (lf 117108257235091) (lf 117108257235091)) (node (lf 11511308769137906745368) (lf 136352327729216) (lf 11511308769137906745368) (lf 11511308769137906745368)) (node (lf 16711950553) (lf 1071946882005975076) (lf 16711950553) (lf 16711950553)) (lf 3162371)) (node (node (lf 123705863954577) (lf 7527109335172172431384) (lf 123705863954577) (lf 123705863954577)) (node (lf 106115489988768) (lf 1004399484933111844) (lf 106115489988768) (lf 106115489988768)) (node (lf 1892581) (lf 8560136017098110894116) (lf 1892581) (lf 1892581)) (lf 3195187)))) (node (node (node (node (lf 1335429) (lf 3457353) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 139648178307096) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 7822338331541218279556) (lf 1071972721200316458) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7047258149) (lf 8707664936990316838954) (lf 7047258149) (lf 7047258149))) (node (node (lf 92919001325701) (lf 107212047613968) (lf 92919001325701) (lf 92919001325701)) (node (lf 15772115115) (lf 954855485616848936) (lf 15772115115) (lf 15772115115)) (node (lf 130306960629957) (lf 6493920523659648335884) (lf 130306960629957) (lf 130306960629957)) (lf 9224444023324234301610)) (node (node (lf 44531361882121) (lf 1597492) (lf 44531361882121) (lf 44531361882121)) (node (lf 1089973376620322978) (lf 13825065012) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 134704470204565) (lf 747685509006147604) (lf 134704470204565) (lf 134704470204565)) (lf 991337)) (node (node (lf 6715326495144419672198) (lf 7527136352371890192400) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 35738222026805) (lf 136353267253326) (lf 35738222026805) (lf 35738222026805)) (node (lf 1827019) (lf 882802294725836848) (lf 1827019) (lf 1827019)) (lf 3293455))) (node (node (node (lf 4630585349) (lf 3359063) (lf 4630585349) (lf 4630585349)) (node (lf 11342766215) (lf 136347495333916) (lf 11342766215) (lf 11342766215)) (node (lf 57729259970569) (lf 1071979319478042684) (lf 57729259970569) (lf 57729259970569)) (node (lf 15369543845) (lf 8707709976285125509168) (lf 15369543845) (lf 15369543845))) (node (node (lf 2885804043) (lf 954852741401444376) (lf 2885804043) (lf 2885804043)) (node (lf 59927477755949) (lf 116559507521576) (lf 59927477755949) (lf 59927477755949)) (node (lf 100948774286038799349235726) (lf 6272631652368769122316) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 17114718443)) (node (node (lf 114908697043081) (lf 918839888039215168) (lf 114908697043081) (lf 114908697043081)) (node (lf 64325524299813) (lf 113261912113206) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023641) (lf 6936723450620822208532) (lf 2023641) (lf 2023641)) (lf 17114816755)) (node (node (lf 2080612379) (lf 83566373601304) (lf 2080612379) (lf 2080612379)) (node (lf 12953542815) (lf 950349690724188172) (lf 12953542815) (lf 12953542815)) (node (lf 15101305037) (lf 1044942876427747396) (lf 15101305037) (lf 15101305037)) (lf 3473693))) (node (node (node (lf 13221798021) (lf 3309923) (lf 13221798021) (lf 13221798021)) (node (lf 3288670245) (lf 1117004865827602460) (lf 3288670245) (lf 3288670245)) (node (lf 8560262142083443769540) (lf 765699906710355976) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1908841) (lf 8781587031169715273788) (lf 1908841) (lf 1908841))) (node (node (lf 81000834017453136196747268) (lf 113260637044764) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 1400999) (lf 13422362668) (lf 1400999) (lf 1400999)) (node (lf 53331750412305) (lf 6567833600744187363340) (lf 53331750412305) (lf 53331750412305)) (lf 13724918087124272316468)) (node (node (lf 10134659219) (lf 14228414548) (lf 10134659219) (lf 10134659219)) (node (lf 3691323417) (lf 139650460008506) (lf 3691323417) (lf 3691323417)) (node (lf 5973385241) (lf 8781496937186935144468) (lf 5973385241) (lf 5973385241)) (lf 1126034063100707004)) (node (node (lf 1302559) (lf 954846689523761176) (lf 1302559) (lf 1302559)) (node (lf 17114259615) (lf 116009483894820) (lf 17114259615) (lf 17114259615)) (node (lf 123709622460577) (lf 9002776810074652622884) (lf 123709622460577) (lf 123709622460577)) (lf 3211559))) (node (node (node (lf 40133315338247) (lf 3228021) (lf 40133315338247) (lf 40133315338247)) (node (lf 97318121808009) (lf 102265185058846) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535388872717) (lf 7674647250169005228040) (lf 44535388872717) (lf 44535388872717)) (lf 1117020816129196200)) (node (node (lf 113809185431687) (lf 819747502097350696) (lf 113809185431687) (lf 113809185431687)) (node (lf 11215908654132547092496) (lf 12214255668) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 941365585509941392) (lf 6936642382528994508814) (lf 941365585509941392) (lf 941365585509941392)) (lf 16712130803)) (node (node (lf 116558434312338) (lf 9663905808) (lf 116558434312338) (lf 116558434312338)) (node (lf 11585104750433446215706) (lf 9150512912042392404040) (lf 11585104750433446215706) (lf 11585104750433446215706)) (node (lf 16711884953) (lf 801732003874881574) (lf 16711884953) (lf 16711884953)) (lf 3227907)) (node (node (lf 123708011454617) (lf 7822284261949826400280) (lf 123708011454617) (lf 123708011454617)) (node (lf 1663171) (lf 1004406082002976804) (lf 1663171) (lf 1663171)) (node (lf 1876131) (lf 9003074047650059616292) (lf 1876131) (lf 1876131)) (lf 3391803)))) (node (node (node (node (lf 1335431) (lf 3457357) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 864783491727163420) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 1630279) (lf 950362887279837232) (lf 1630279) (lf 1630279)) (node (lf 7852564549) (lf 8560136020396645777450) (lf 7852564549) (lf 7852564549))) (node (node (lf 110512261177481) (lf 864780748316999696) (lf 110512261177481) (lf 110512261177481)) (node (lf 26941055131661) (lf 8264961092519480180776) (lf 26941055131661) (lf 26941055131661)) (node (lf 8707854109071898132676) (lf 7674512144379207122956) (lf 8707854109071898132676) (lf 8707854109071898132676)) (lf 13429720636300764741676)) (node (node (lf 10035389073414974177288) (lf 12215148598) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 4094074931) (lf 1144030862041055284) (lf 4094074931) (lf 4094074931)) (node (lf 9002984002601856041108) (lf 846764700808478740) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 136905708437736)) (node (node (lf 10330573011789929414664) (lf 9371810759746200797200) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 33539064504349) (lf 9371954912317672259668) (lf 33539064504349) (lf 33539064504349)) (node (lf 1728667) (lf 1098975076840013872) (lf 1728667) (lf 1728667)) (lf 3457297))) (node (node (node (lf 2483200005) (lf 3391835) (lf 2483200005) (lf 2483200005)) (node (lf 8486322021408760414342) (lf 1116992771199516700) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 99135754527527676485877768) (lf 6051162634893771505672) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 7986864231) (lf 9003056039848619868208) (lf 7986864231) (lf 7986864231))) (node (node (lf 13624254603) (lf 13087473688) (lf 13624254603) (lf 13624254603)) (node (lf 59926403915789) (lf 9150593959243499175976) (lf 59926403915789) (lf 59926403915789)) (node (lf 131405532684431) (lf 7674584201973245181964) (lf 131405532684431) (lf 131405532684431)) (lf 16040911055)) (node (node (lf 97317584773257) (lf 1008913531800387648) (lf 97317584773257) (lf 97317584773257)) (node (lf 3691405351) (lf 9371954895824997842998) (lf 3691405351) (lf 3691405351)) (node (lf 1728663) (lf 8707628896098669903892) (lf 1728663) (lf 1728663)) (lf 16846250171)) (node (node (lf 3959676955) (lf 1008889885857382424) (lf 3959676955) (lf 3959676955)) (node (lf 17114341559) (lf 1004399483322499084) (lf 17114341559) (lf 17114341559)) (node (lf 1810637) (lf 1062977066146562152) (lf 1810637) (lf 1810637)) (lf 3408159))) (node (node (node (lf 2617368583) (lf 3309929) (lf 2617368583) (lf 2617368583)) (node (lf 7046766629) (lf 14227767324) (lf 7046766629) (lf 7046766629)) (node (lf 8560262142083443769480) (lf 936836692550746120) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 108807751456828358694338600) (lf 8781713131959281877052) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 918813498284261508) (lf 1335324) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 1958059) (lf 13825065004) (lf 1958059) (lf 1958059)) (node (lf 53331750363153) (lf 8707655913298387664908) (lf 53331750363153) (lf 53331750363153)) (lf 136905641320661)) (node (node (lf 12013756563) (lf 15033983072) (lf 12013756563) (lf 12013756563)) (node (lf 4362510361) (lf 112163071557696) (lf 4362510361) (lf 4362510361)) (node (lf 8120901705) (lf 765702107344224292) (lf 8120901705) (lf 8120901705)) (lf 69827243729007)) (node (node (lf 1288081172555022350) (lf 864774695634239512) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 4362575921) (lf 122607358967856) (lf 4362575921) (lf 4362575921)) (node (lf 1013431976714698912) (lf 8560081973902582349860) (lf 1013431976714698912) (lf 1013431976714698912)) (lf 3162411))) (node (node (node (lf 40134926016521) (lf 3449251) (lf 40134926016521) (lf 40134926016521)) (node (lf 792726454291169416) (lf 105563719991326) (lf 792726454291169416) (lf 792726454291169416)) (node (lf 100344827885064449117683724) (lf 8707709954294892953608) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (lf 7315742763)) (node (node (lf 113810124955787) (lf 13086654508) (lf 113810124955787) (lf 113810124955787)) (node (lf 11215908654132547092496) (lf 12482723892) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 696403) (lf 792721504877281294) (lf 696403) (lf 696403)) (lf 17114783987)) (node (node (lf 1237015) (lf 92368640737296) (lf 1237015) (lf 1237015)) (node (lf 16845873339) (lf 136352864600136) (lf 16845873339) (lf 16845873339)) (node (lf 761883) (lf 1062940782262845478) (lf 761883) (lf 761883)) (lf 3326211)) (node (node (lf 1008911880453079192) (lf 9150485864056349065240) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 55531042086981) (lf 1099000915631702052) (lf 55531042086981) (lf 55531042086981)) (node (lf 1892515) (lf 7231970444888118886438) (lf 1892515) (lf 1892515)) (lf 3277117))))) (node (node (node (node (node (lf 90117) (lf 3227973) (lf 90117) (lf 90117)) (node (lf 352291) (lf 8265096191712208519192) (lf 352291) (lf 352291)) (node (lf 97926681115943859833552900) (lf 950357389318963242) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1990819) (lf 6567833617236861780010) (lf 1990819) (lf 1990819))) (node (node (lf 79791760605869319544422404) (lf 3359103) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 1044931881915941000) (lf 113260301500446) (lf 1044931881915941000) (lf 1044931881915941000)) (node (lf 130305886871749) (lf 8781587002582412951560) (lf 130305886871749) (lf 130305886871749)) (lf 16846266603)) (node (node (lf 9346855575561) (lf 139648916504620) (lf 9346855575561) (lf 9346855575561)) (node (lf 105564995911824) (lf 12885426228) (lf 105564995911824) (lf 105564995911824)) (node (lf 1728659) (lf 6936768483318561112078) (lf 1728659) (lf 1728659)) (lf 9372063017957968363702)) (node (node (lf 2080563207) (lf 864770297587728400) (lf 2080563207) (lf 2080563207)) (node (lf 138001394393259) (lf 123158993305676) (lf 138001394393259) (lf 138001394393259)) (node (lf 1007643) (lf 882798996190953514) (lf 1007643) (lf 1007643)) (lf 3227913))) (node (node (node (lf 1335443) (lf 3457359) (lf 1335443) (lf 1335443)) (node (lf 1368103) (lf 360476) (lf 1368103) (lf 1368103)) (node (lf 15503843527) (lf 1062972119552196658) (lf 15503843527) (lf 15503843527)) (node (lf 15638241477) (lf 9003074050948594499626) (lf 15638241477) (lf 15638241477))) (node (node (lf 7379454317793297612932) (lf 13087408144) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 33538124898317) (lf 7822284270745919422504) (lf 33538124898317) (lf 33538124898317)) (node (lf 1695823) (lf 765699906978791436) (lf 1695823) (lf 1695823)) (lf 15906676941)) (node (node (lf 88520417992845) (lf 918841538850160698) (lf 88520417992845) (lf 88520417992845)) (node (lf 64324987412517) (lf 102266795671606) (lf 64324987412517) (lf 64324987412517)) (node (lf 679959) (lf 1098966279941685268) (lf 679959) (lf 679959)) (lf 2056315)) (node (node (lf 119307817394313) (lf 9150503874056812068880) (lf 119307817394313) (lf 119307817394313)) (node (lf 33538661785629) (lf 139653010145376) (lf 33538661785629) (lf 33538661785629)) (node (lf 6510321749) (lf 882808891795603516) (lf 6510321749) (lf 6510321749)) (lf 3277077))) (node (node (node (lf 11074084997) (lf 3375457) (lf 11074084997) (lf 11074084997)) (node (lf 57727112241189) (lf 954868679756480540) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107132035269) (lf 6936615357632695353352) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638257831) (lf 9003074055346641010738) (lf 15638257831) (lf 15638257831))) (node (node (lf 15944059559947) (lf 100066497314844) (lf 15944059559947) (lf 15944059559947)) (node (lf 16040468651) (lf 116553870114860) (lf 16040468651) (lf 16040468651)) (node (lf 8781650092016033906830) (lf 6494019602851450667020) (lf 8781650092016033906830) (lf 8781650092016033906830)) (lf 16577896691)) (node (node (lf 7674638247921714299016) (lf 13423370312) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 4362526773) (lf 109963645616186) (lf 4362526773) (lf 4362526773)) (node (lf 1630359) (lf 9002803822876323872788) (lf 1630359) (lf 1630359)) (lf 16443613373)) (node (node (lf 33537050976269) (lf 7084261376612771282968) (lf 33537050976269) (lf 33537050976269)) (node (lf 12550856863) (lf 950352989393338382) (lf 12550856863) (lf 12550856863)) (node (lf 1843423) (lf 8560036937906308562980) (lf 1843423) (lf 1843423)) (lf 3178789))) (node (node (node (lf 13355786375) (lf 3342701) (lf 13355786375) (lf 13355786375)) (node (lf 7046766601) (lf 10603560990) (lf 7046766601) (lf 7046766601)) (node (lf 13893214411) (lf 7674584199774221926408) (lf 13893214411) (lf 13893214411)) (lf 128108608430249)) (node (node (lf 1171471) (lf 878307491057238046) (lf 1171471) (lf 1171471)) (node (lf 1958031) (lf 15033172012) (lf 1958031) (lf 1958031)) (node (lf 114912858284177) (lf 7231970430594467725324) (lf 114912858284177) (lf 114912858284177)) (lf 16443547861)) (node (node (lf 46732801187861) (lf 684626310076760080) (lf 46732801187861) (lf 46732801187861)) (node (lf 8120705049) (lf 9371900858127027437632) (lf 8120705049) (lf 8120705049)) (node (lf 16711885013) (lf 936838893184614436) (lf 16711885013) (lf 16711885013)) (lf 8523817025)) (node (node (lf 106113677910169) (lf 100065759117336) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953559201) (lf 950352990869733412) (lf 12953559201) (lf 12953559201)) (node (lf 942183) (lf 9002812838871671652388) (lf 942183) (lf 942183)) (lf 3211569)))) (node (node (node (node (lf 1106053) (lf 3375433) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 9150593950447406153752) (lf 1400995) (lf 1400995)) (node (lf 117111478853765) (lf 950373881993625642) (lf 117111478853765) (lf 117111478853765)) (node (lf 7315726437) (lf 8560081977201117233194) (lf 7315726437) (lf 7315726437))) (node (node (lf 92919001325703) (lf 3539327) (lf 92919001325703) (lf 92919001325703)) (node (lf 10994736881380184383522) (lf 136350046027806) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912724033677) (lf 720657313635139596) (lf 114912724033677) (lf 114912724033677)) (lf 16040943787)) (node (node (lf 44531361898505) (lf 116561319460916) (lf 44531361898505) (lf 44531361898505)) (node (lf 92487031301390908245950482) (lf 13690830900) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 102762089264516544363790356) (lf 8707709957593427836942) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 8121131113)) (node (node (lf 10268893319) (lf 102264245534736) (lf 10268893319) (lf 10268893319)) (node (lf 138001260109995) (lf 9371900865823608832078) (lf 138001260109995) (lf 138001260109995)) (node (lf 1810635) (lf 1098971778305130538) (lf 1810635) (lf 1810635)) (lf 3244301))) (node (node (node (lf 872488965) (lf 3424597) (lf 872488965) (lf 872488965)) (node (lf 88859811120682653817520134) (lf 102258474123292) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1646665) (lf 1044951124644003900) (lf 1646665) (lf 1646665)) (node (lf 15906676901) (lf 7231970450385677025328) (lf 15906676901) (lf 15906676901))) (node (node (lf 2885787659) (lf 878301993096364056) (lf 2885787659) (lf 2885787659)) (node (lf 26941055082509) (lf 9150485872852442087464) (lf 26941055082509) (lf 26941055082509)) (node (lf 61028197556239) (lf 1044923083876270092) (lf 61028197556239) (lf 61028197556239)) (lf 1648386740300103782)) (node (node (lf 114909770817679) (lf 13087752250) (lf 114909770817679) (lf 114909770817679)) (node (lf 3557072917) (lf 9150449851752004452406) (lf 3557072917) (lf 3557072917)) (node (lf 1777875) (lf 6936714443421567451156) (lf 1777875) (lf 1777875)) (lf 2056435)) (node (node (lf 972865490711134344) (lf 136349106503696) (lf 972865490711134344) (lf 972865490711134344)) (node (lf 12886450362) (lf 950352988990685192) (lf 12886450362) (lf 12886450362)) (node (lf 6241820701) (lf 1071960076145508412) (lf 6241820701) (lf 6241820701)) (lf 3375389))) (node (node (node (lf 13221601413) (lf 3539297) (lf 13221601413) (lf 13221601413)) (node (lf 2751782921) (lf 1117002666804314140) (lf 2751782921) (lf 2751782921)) (node (lf 128107668971721) (lf 7674512142180183867400) (lf 128107668971721) (lf 128107668971721)) (node (lf 16577781927) (lf 8781532987974186729532) (lf 16577781927) (lf 16577781927))) (node (node (lf 42334217707533) (lf 107215269134364) (lf 42334217707533) (lf 42334217707533)) (node (lf 1450127) (lf 1144014369366392876) (lf 1450127) (lf 1450127)) (node (lf 44535523155985) (lf 7674611223571009454092) (lf 44535523155985) (lf 44535523155985)) (lf 9224480056519836713138)) (node (node (lf 1204243) (lf 954876381639639118) (lf 1204243) (lf 1204243)) (node (lf 4362526761) (lf 116560715481146) (lf 4362526761) (lf 4362526761)) (node (lf 6510288981) (lf 7231970434992514236436) (lf 6510288981) (lf 6510288981)) (lf 137455329968316)) (node (node (lf 10478164998020038606860) (lf 756688303771942936) (lf 10478164998020038606860) (lf 10478164998020038606860)) (node (lf 17114292383) (lf 950356288330924052) (lf 17114292383) (lf 17114292383)) (node (lf 1843297) (lf 7674611236765148987428) (lf 1843297) (lf 1843297)) (lf 3309861))) (node (node (node (lf 13356032135) (lf 3482023) (lf 13356032135) (lf 13356032135)) (node (lf 97318121824393) (lf 1116979577059967006) (lf 97318121824393) (lf 97318121824393)) (node (lf 13893197963) (lf 7674611221371986198536) (lf 13893197963) (lf 13893197963)) (lf 1117020816129425608)) (node (node (lf 87420906365067) (lf 10940039198) (lf 87420906365067) (lf 87420906365067)) (node (lf 26941055115281) (lf 918834384642424884) (lf 26941055115281) (lf 26941055115281)) (node (lf 123709085556881) (lf 8781496932788888633356) (lf 123709085556881) (lf 123709085556881)) (lf 8121147447)) (node (node (lf 117108257235077) (lf 711647907975233552) (lf 117108257235077) (lf 117108257235077)) (node (lf 1531963) (lf 139650862661696) (lf 1531963) (lf 1531963)) (node (lf 15101272217) (lf 1098968479770247204) (lf 15101272217) (lf 15101272217)) (lf 3187075)) (node (node (lf 123708011454623) (lf 7822257240352062128152) (lf 123708011454623) (lf 123708011454623)) (node (lf 565315) (lf 950357388916310052) (lf 565315) (lf 565315)) (node (lf 1925349) (lf 8707709969688055742500) (lf 1925349) (lf 1925349)) (lf 3227961)))) (node (node (node (node (lf 1597573) (lf 3375437) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 954849988058529820) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412634141899923931268) (lf 1098994318964588586) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852630117) (lf 9002812842170206535722) (lf 7852630117) (lf 7852630117))) (node (node (lf 110512261111941) (lf 878288798419763216) (lf 110512261111941) (lf 110512261111941)) (node (lf 1053944578863022218) (lf 1008898681950601256) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 121509793800333) (lf 6567707499954620760076) (lf 121509793800333) (lf 121509793800333)) (lf 1941613)) (node (node (lf 44533509398541) (lf 878307492667850806) (lf 44533509398541) (lf 44533509398541)) (node (lf 1089971177395601554) (lf 1008922871206674484) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 9003002018649834406084) (lf 765699907515662356) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 136905775554793)) (node (node (lf 1253401) (lf 7600923328666862616592) (lf 1253401) (lf 1253401)) (node (lf 35738222026797) (lf 139651802185806) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056415) (lf 936845490254381104) (lf 2056415) (lf 2056415)) (lf 3375377))) (node (node (node (lf 1409392645) (lf 3424599) (lf 1409392645) (lf 1409392645)) (node (lf 15503532199) (lf 864791188308672540) (lf 15503532199) (lf 15503532199)) (node (lf 57729796874249) (lf 1099008065611399276) (lf 57729796874249) (lf 57729796874249)) (node (lf 1892455) (lf 8781496952580097933360) (lf 1892455) (lf 1892455))) (node (node (lf 9597722763) (lf 954870333587488792) (lf 9597722763) (lf 9597722763)) (node (lf 59926672416781) (lf 9150539916047970631720) (lf 59926672416781) (lf 59926672416781)) (node (lf 100949364644900102929465358) (lf 6493992581253686394892) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (lf 16040943823)) (node (node (lf 97317584773261) (lf 918841539252813888) (lf 97317584773261) (lf 97317584773261)) (node (lf 64325524299797) (lf 116560447045686) (lf 64325524299797) (lf 64325524299797)) (node (lf 1777815) (lf 6494019607249497178132) (lf 1777815) (lf 1777815)) (lf 17114816747)) (node (node (lf 1946378259) (lf 819738698689249304) (lf 1946378259) (lf 1946378259)) (node (lf 17114341563) (lf 1004392886252634124) (lf 17114341563) (lf 17114341563)) (node (lf 1843421) (lf 1062957274937262148) (lf 1843421) (lf 1843421)) (lf 3490077))) (node (node (node (lf 7231862348606289805445) (lf 3178857) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 26940786647049) (lf 954876376337989660) (lf 26940786647049) (lf 26940786647049)) (node (lf 7969930299079227113608) (lf 792721504474628104) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 66527500509225) (lf 8707908141265799938108) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 112709673787531) (lf 116559171977244) (lf 112709673787531) (lf 112709673787531)) (node (lf 11476983951) (lf 1144024264971190316) (lf 11476983951) (lf 11476983951)) (node (lf 53331750395977) (lf 6936768482219049484300) (lf 53331750395977) (lf 53331750395977)) (lf 112434528969722038816768052)) (node (node (lf 10403094675) (lf 14228676692) (lf 10403094675) (lf 10403094675)) (node (lf 8120623145) (lf 7527172407557188288576) (lf 8120623145) (lf 8120623145)) (node (lf 6510288969) (lf 9002857866071852417044) (lf 6510288969) (lf 6510288969)) (lf 134156258083004)) (node (node (lf 10551960965571011592206) (lf 1008889885857513496) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 2089119) (lf 122606553661476) (lf 2089119) (lf 2089119)) (node (lf 1013431976714764496) (lf 6567833613938326896676) (lf 1013431976714764496) (lf 1013431976714764496)) (lf 3227943))) (node (node (node (lf 13745036271621) (lf 3277173) (lf 13745036271621) (lf 13745036271621)) (node (lf 128104984289445) (lf 9150422816960100646942) (lf 128104984289445) (lf 128104984289445)) (node (lf 59928820162573) (lf 7231970428395444469768) (lf 59928820162573) (lf 59928820162573)) (lf 1117020815994978472)) (node (node (lf 10671497359) (lf 11275624488) (lf 10671497359) (lf 10671497359)) (node (lf 1369129474381414440) (lf 1116992771199516724) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 1008921229322190992) (lf 738678309348737038) (lf 1008921229322190992) (lf 1008921229322190992)) (lf 17114800375)) (node (node (lf 954846693886673028) (lf 1116971880478375952) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12685107379) (lf 116561655005256) (lf 12685107379) (lf 12685107379)) (node (lf 9150593986187708924056) (lf 846768000148668454) (lf 9150593986187708924056) (lf 9150593986187708924056)) (lf 3252619)) (node (node (lf 123708011454609) (lf 105563317338136) (lf 123708011454609) (lf 123708011454609)) (node (lf 1613893) (lf 1062965521542905892) (lf 1613893) (lf 1613893)) (node (lf 1925351) (lf 6936741474914936373286) (lf 1925351) (lf 1925351)) (lf 3440955)))) (node (node (node (node (lf 1597575) (lf 3539277) (lf 1597575) (lf 1597575)) (node (lf 92370051022980) (lf 1008898681950502940) (lf 92370051022980) (lf 92370051022980)) (node (lf 5302198343) (lf 1004406082808283184) (lf 5302198343) (lf 5302198343)) (node (lf 7852564517) (lf 8707709972986590625834) (lf 7852564517) (lf 7852564517))) (node (node (lf 110512261243017) (lf 878307490117713936) (lf 110512261243017) (lf 110512261243017)) (node (lf 59926672416811) (lf 100066832859176) (lf 59926672416811) (lf 59926672416811)) (node (lf 8117504253868195217548) (lf 8707529812508821061644) (lf 8117504253868195217548) (lf 8117504253868195217548)) (lf 1639370194860736556)) (node (node (lf 10035389090457605750796) (lf 12214362166) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 3557187621) (lf 15033172020) (lf 3557187621) (lf 3557187621)) (node (lf 9003002017000365523092) (lf 882793497827508244) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 136905708437720)) (node (node (lf 84122774184073) (lf 109960827043856) (lf 84122774184073) (lf 84122774184073)) (node (lf 33539064438813) (lf 136353669906516) (lf 33539064438813) (lf 33539064438813)) (node (lf 2056395) (lf 936846589766008882) (lf 2056395) (lf 2056395)) (lf 3522833))) (node (node (node (lf 4630683653) (lf 3440987) (lf 4630683653) (lf 4630683653)) (node (lf 1384489) (lf 864793387331960860) (lf 1384489) (lf 1384489)) (node (lf 99135754527527676485861384) (lf 6936606350433440595976) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 7449927719) (lf 9003074054247129382960) (lf 7449927719) (lf 7449927719))) (node (node (lf 11476787339) (lf 107212987154460) (lf 11476787339) (lf 11476787339)) (node (lf 59927477723149) (lf 136350717116456) (lf 59927477723149) (lf 59927477723149)) (node (lf 8781650092566125297862) (lf 8560027917512914272268) (lf 8781650092566125297862) (lf 8781650092566125297862)) (lf 17114718415)) (node (node (lf 114909770817673) (lf 12885426211) (lf 114909770817673) (lf 114909770817673)) (node (lf 12282388647) (lf 136351656640566) (lf 12282388647) (lf 12282388647)) (node (lf 1827015) (lf 9002776801278559600660) (lf 1827015) (lf 1827015)) (lf 16846332141)) (node (node (lf 10671579283) (lf 10200776728) (lf 10671579283) (lf 10671579283)) (node (lf 1581215) (lf 950362884863918092) (lf 1581215) (lf 1581215)) (node (lf 794719) (lf 1099005863165591656) (lf 794719) (lf 794719)) (lf 3440927))) (node (node (node (lf 79187223900077411688054791) (lf 3342697) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 57727112224777) (lf 15033171996) (lf 57727112224777) (lf 57727112224777)) (node (lf 8560262142083443753096) (lf 1044923083607834632) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 13282196222757367775272) (lf 9003074085033454960744) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 918813498284261508) (lf 1597468) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 16040419471) (lf 1144027563506122796) (lf 16040419471) (lf 16040419471)) (node (lf 114912858317001) (lf 9002803818478277361676) (lf 114912858317001) (lf 114912858317001)) (lf 16443662549)) (node (node (lf 1220629) (lf 16644333688) (lf 1220629) (lf 1220629)) (node (lf 8120705077) (lf 113262583201856) (lf 8120705077) (lf 8120705077)) (node (lf 5973286937) (lf 792723705108496420) (lf 5973286937) (lf 5973286937)) (lf 14093884496544902529118)) (node (node (lf 10805829787) (lf 900803493190074392) (lf 10805829787) (lf 10805829787)) (node (lf 532541) (lf 116012436684880) (lf 532541) (lf 532541)) (node (lf 1013431976446263456) (lf 8707655926492527198244) (lf 1013431976446263456) (lf 1013431976446263456)) (lf 3195179))) (node (node (node (lf 40134926082057) (lf 3187075) (lf 40134926082057) (lf 40134926082057)) (node (lf 1044931881915957412) (lf 9150449838557864919070) (lf 1044931881915957412) (lf 1044931881915957412)) (node (lf 100344827939109294114947084) (lf 8781496930589865377800) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (lf 8255299691)) (node (node (lf 113810124955783) (lf 100066497314860) (lf 113810124955783) (lf 113810124955783)) (node (lf 12953460905) (lf 900825483422728244) (lf 12953460905) (lf 12953460905)) (node (lf 679955) (lf 846764700405825550) (lf 679955) (lf 679955)) (lf 16577880247)) (node (node (lf 1677910035) (lf 9150341744470226436112) (lf 1677910035) (lf 1677910035)) (node (lf 103916399648939) (lf 139651399532616) (lf 103916399648939) (lf 103916399648939)) (node (lf 680011) (lf 1098969579281874982) (lf 680011) (lf 680011)) (lf 3350935)) (node (node (lf 1008911880453079184) (lf 8265060162915189489688) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 46734412128261) (lf 950352991003951142) (lf 46734412128261) (lf 46734412128261)) (node (lf 1990891) (lf 7674692302657953431590) (lf 1990891) (lf 1990891)) (lf 3350935))))) (node (node (node (node (node (lf 548869) (lf 3260741) (lf 548869) (lf 548869)) (node (lf 417827) (lf 116558433779736) (lf 417827) (lf 417827)) (node (lf 117111747322053) (lf 950362886877184042) (lf 117111747322053) (lf 117111747322053)) (node (lf 1597603) (lf 6936768498711723900970) (lf 1597603) (lf 1597603))) (node (node (lf 79791760605869320014209030) (lf 3383707) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1400875) (lf 8265096195010743402526) (lf 1400875) (lf 1400875)) (node (lf 112713566560397) (lf 9002947931467330224136) (lf 112713566560397) (lf 112713566560397)) (lf 15906726091)) (node (node (lf 26939175854093) (lf 139651063988268) (lf 26939175854093) (lf 26939175854093)) (node (lf 1466419) (lf 1116998268757737524) (lf 1466419) (lf 1466419)) (node (lf 1744981) (lf 6936777490517815869454) (lf 1744981) (lf 1744981)) (lf 2039929)) (node (node (lf 3691241495) (lf 9664102416) (lf 3691241495) (lf 3691241495)) (node (lf 12550824107) (lf 136353133035596) (lf 12550824107) (lf 12550824107)) (node (lf 104576584825608356753915930) (lf 936842191719497770) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3293449))) (node (node (node (lf 1597587) (lf 3539279) (lf 1597587) (lf 1597587)) (node (lf 10846928731713944436742) (lf 136347495268380) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 13893165191) (lf 1098994319501459506) (lf 13893165191) (lf 13893165191)) (node (lf 15638241445) (lf 6936777509209513541680) (lf 15638241445) (lf 15638241445))) (node (node (lf 7379454317793767399558) (lf 107212584484888) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 59927477723179) (lf 8265006128515753967656) (lf 59927477723179) (lf 59927477723179)) (node (lf 61028331806795) (lf 792721504743063564) (lf 61028331806795) (lf 61028331806795)) (lf 130307833233612)) (node (node (lf 97316511015053) (lf 954870335869190202) (lf 97316511015053) (lf 97316511015053)) (node (lf 4094074917) (lf 7527136373262611120182) (lf 4094074917) (lf 4094074917)) (node (lf 581655) (lf 6272631656766815633428) (lf 581655) (lf 581655)) (lf 8523833403)) (node (node (lf 720660063086346376) (lf 113259361976336) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 11658630518499585720364) (lf 9372063005305799114848) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 6510321741) (lf 936852087324147772) (lf 6510321741) (lf 6510321741)) (lf 3375385))) (node (node (node (lf 13221568645) (lf 3408225) (lf 13221568645) (lf 13221568645)) (node (lf 3288670247) (lf 12885426204) (lf 3288670247) (lf 3288670247)) (node (lf 114912455598217) (lf 7674485120582419595272) (lf 114912455598217) (lf 114912455598217)) (node (lf 16577847527) (lf 7674728343549600366652) (lf 16577847527) (lf 16577847527))) (node (node (lf 15944059559941) (lf 107214597963804) (lf 15944059559941) (lf 15944059559941)) (node (lf 1450151) (lf 426028) (lf 1450151) (lf 1450151)) (node (lf 1712209) (lf 6567806579146423091212) (lf 1712209) (lf 1712209)) (lf 16443662515)) (node (node (lf 7674638256168252850316) (lf 954875282128011340) (lf 7674638256168252850316) (lf 7674638256168252850316)) (node (lf 3691421737) (lf 9150485882748046737466) (lf 3691421737) (lf 3691421737)) (node (lf 2023575) (lf 6936777493816350752788) (lf 2023575) (lf 2023575)) (lf 16443482301)) (node (node (lf 10478020865789331144716) (lf 7822131139562495524888) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 17114292407) (lf 1004406080526581774) (lf 17114292407) (lf 17114292407)) (node (lf 1827023) (lf 6494019616045590200356) (lf 1827023) (lf 1827023)) (lf 3195173))) (node (node (node (lf 11208351879) (lf 3162479) (lf 11208351879) (lf 11208351879)) (node (lf 97318121824421) (lf 864777994169122846) (lf 97318121824421) (lf 97318121824421)) (node (lf 15772262603) (lf 6936723444023752441864) (lf 15772262603) (lf 15772262603)) (lf 136904835899561)) (node (node (lf 43432789811215) (lf 918841536971112478) (lf 43432789811215) (lf 43432789811215)) (node (lf 1071953479747289230) (lf 16643981356) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 123709085573265) (lf 7674692288364302270476) (lf 123709085573265) (lf 123709085573265)) (lf 1117027414004498644)) (node (node (lf 83418980840614172431630340) (lf 684626311150501904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 8120508441) (lf 123158187999296) (lf 8120508441) (lf 8120508441)) (node (lf 14564368537) (lf 1044925284241702948) (lf 14564368537) (lf 14564368537)) (lf 8523620417)) (node (node (lf 123705863954585) (lf 9150404799263056248856) (lf 123705863954585) (lf 123705863954585)) (node (lf 12953460897) (lf 1004396186398179364) (lf 12953460897) (lf 12953460897)) (node (lf 942115) (lf 7231970443788607258660) (lf 942115) (lf 942115)) (lf 3244337)))) (node (node (node (node (lf 1138821) (lf 3408201) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 9371954879332323426328) (lf 1466531) (lf 1466531)) (node (lf 125908377247941) (lf 1044951123436044330) (lf 125908377247941) (lf 125908377247941)) (node (lf 7852597349) (lf 8707655929791062081578) (lf 7852597349) (lf 7852597349))) (node (node (lf 110511187370119) (lf 878285499884830736) (lf 110511187370119) (lf 110511187370119)) (node (lf 10994736873683535806474) (lf 139648580960286) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 121510062301325) (lf 6051198665889813790732) (lf 121510062301325) (lf 121510062301325)) (lf 16846250155)) (node (node (lf 44533509398543) (lf 123158389325876) (lf 44533509398543) (lf 44533509398543)) (node (lf 92487031319405306755432466) (lf 1117004865827602484) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 102762974726248130400632852) (lf 8781496933888400261134) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 991349)) (node (node (lf 12282175639) (lf 9150422809263519252496) (lf 12282175639) (lf 12282175639)) (node (lf 9224218816401005428890) (lf 123159127523406) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 2056413) (lf 801737501433020464) (lf 2056413) (lf 2056413)) (lf 3162383))) (node (node (node (lf 1409359877) (lf 3473749) (lf 1409359877) (lf 1409359877)) (node (lf 10847144912192639614982) (lf 105557411659804) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 57729796874309) (lf 1044957721713770556) (lf 57729796874309) (lf 57729796874309)) (node (lf 16443547845) (lf 7674692308155511570480) (lf 16443547845) (lf 16443547845))) (node (node (lf 5033271307) (lf 878304192119652376) (lf 5033271307) (lf 5033271307)) (node (lf 59926672416805) (lf 112161460944936) (lf 59926672416805) (lf 59926672416805)) (node (lf 61028197523471) (lf 1062937482385784844) (lf 61028197523471) (lf 61028197523471)) (lf 1648378493627318350)) (node (node (lf 88520417976457) (lf 900825489529700416) (lf 88520417976457) (lf 88520417976457)) (node (lf 7852171301) (lf 109963377180726) (lf 7852171301) (lf 7852171301)) (node (lf 1827033) (lf 8707601874500905631764) (lf 1827033) (lf 1827033)) (lf 2056427)) (node (node (lf 972865490711117960) (lf 139647641436176) (lf 972865490711117960) (lf 972865490711117960)) (node (lf 12953542839) (lf 950373879711924232) (lf 12953542839) (lf 12953542839)) (node (lf 6241755165) (lf 1098981673909780540) (lf 6241755165) (lf 6241755165)) (lf 3391773))) (node (node (node (lf 11074183301) (lf 3162467) (lf 11074183301) (lf 11074183301)) (node (lf 7046766631) (lf 954875276826345500) (lf 7046766631) (lf 7046766631)) (node (lf 128107132035209) (lf 738678308946083848) (lf 128107132035209) (lf 128107132035209)) (node (lf 15503777959) (lf 8560226102284798001212) (lf 15503777959) (lf 15503777959))) (node (node (lf 42334217805837) (lf 112161125400604) (lf 42334217805837) (lf 42334217805837)) (node (lf 1958065) (lf 12482723884) (lf 1958065) (lf 1958065)) (node (lf 53331750412361) (lf 8707628891700623392780) (lf 53331750412361) (lf 53331750412361)) (lf 2007157)) (node (node (lf 3422724115) (lf 13826023502) (lf 3422724115) (lf 3422724115)) (node (lf 4362526745) (lf 123157785346106) (lf 4362526745) (lf 4362526745)) (node (lf 5973385289) (lf 8560136008302017871892) (lf 5973385289) (lf 5973385289)) (lf 137455329837244)) (node (node (lf 85837127663780156267462668) (lf 92369177608216) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 1499295) (lf 1062965520469164052) (lf 1499295) (lf 1499295)) (node (lf 12986944728738600517712) (lf 8560054952304818077732) (lf 12986944728738600517712) (lf 12986944728738600517712)) (lf 3326245))) (node (node (node (lf 1122313) (lf 3178869) (lf 1122313) (lf 1122313)) (node (lf 128104984289447) (lf 7822239229252087496734) (lf 128104984289447) (lf 128104984289447)) (node (lf 1679437) (lf 6936768480020026228744) (lf 1679437) (lf 1679437)) (lf 1117020816129425576)) (node (node (lf 9731956875) (lf 13087522846) (lf 9731956875) (lf 9731956875)) (node (lf 35737416605713) (lf 954863182198259764) (lf 35737416605713) (lf 35737416605713)) (node (lf 123709085524113) (lf 9002857861673805905932) (lf 123709085524113) (lf 123709085524113)) (lf 8523800631)) (node (node (lf 83572884127876) (lf 864770297587531792) (lf 83572884127876) (lf 83572884127876)) (node (lf 67624059232307) (lf 112163608428616) (lf 67624059232307) (lf 67624059232307)) (node (lf 16711885001) (lf 765703206855852070) (lf 16711885001) (lf 16711885001)) (lf 3195139)) (node (node (lf 106113677861009) (lf 102264782405656) (lf 106113677861009) (lf 106113677861009)) (node (lf 1614019) (lf 1004400584444756004) (lf 1614019) (lf 1614019)) (node (lf 1990885) (lf 8781496945983028166692) (lf 1990885) (lf 1990885)) (lf 3277113)))) (node (node (node (node (lf 1138823) (lf 3391821) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 10603446300) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 1004400585250062384) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7315693637) (lf 7231970447087142141994) (lf 7315693637) (lf 7315693637))) (node (node (lf 92919001391241) (lf 107212047810576) (lf 92919001391241) (lf 92919001391241)) (node (lf 26941055131685) (lf 11274715176) (lf 26941055131685) (lf 26941055131685)) (node (lf 130305886822541) (lf 6936642381429482881036) (lf 130305886822541) (lf 130305886822541)) (lf 1639370194860933196)) (node (node (lf 44533509398537) (lf 1008906383028650038) (lf 44533509398537) (lf 44533509398537)) (node (lf 1089973376418857106) (lf 14227767348) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 8117540287063797563540) (lf 792721505279934484) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 136905641238745)) (node (node (lf 1677910025) (lf 105562780467216) (lf 1677910025) (lf 1677910025)) (node (lf 35738222026781) (lf 123159530176596) (lf 35738222026781) (lf 35738222026781)) (node (lf 1728715) (lf 1044931881311469616) (lf 1728715) (lf 1728715)) (lf 3408145))) (node (node (node (lf 2483134469) (lf 3539287) (lf 2483134469) (lf 2483134469)) (node (lf 127005875314855) (lf 1008906378532012060) (lf 127005875314855) (lf 127005875314855)) (node (lf 99135754527527676485877828) (lf 5460866824533992112136) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 7449944167) (lf 9002857881465015205936) (lf 7449944167) (lf 7449944167))) (node (node (lf 10403029131) (lf 1008895936929988632) (lf 10403029131) (lf 10403029131)) (node (lf 33538124849165) (lf 9371900844932887904296) (lf 33538124849165) (lf 33538124849165)) (node (lf 100949364644900102929432590) (lf 6567779557548658819084) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (lf 140203773452495)) (node (node (lf 114909770817677) (lf 927847087293972544) (lf 114909770817677) (lf 114909770817677)) (node (lf 64324987297813) (lf 9371900852629469298742) (lf 64324987297813) (lf 64324987297813)) (node (lf 1728711) (lf 6567806583544469602324) (lf 1728711) (lf 1728711)) (lf 17114816699)) (node (node (lf 1946378251) (lf 864774695634042904) (lf 1946378251) (lf 1946378251)) (node (lf 1581239) (lf 950352989259120652) (lf 1581239) (lf 1581239)) (node (lf 14832804045) (lf 1098986071956291652) (lf 14832804045) (lf 14832804045)) (lf 3522845))) (node (node (node (lf 1006706695) (lf 3211625) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128485) (lf 13825064988) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560226109437932765320) (lf 846764700003172360) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 13282196222757368004648) (lf 8781695117560772362300) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 112709673787525) (lf 116561319460892) (lf 112709673787525) (lf 112709673787525)) (node (lf 16040419495) (lf 13690830892) (lf 16040419495) (lf 16040419495)) (node (lf 44535388905489) (lf 7231916387398939181068) (lf 44535388905489) (lf 44535388905489)) (lf 13724918087123332661300)) (node (node (lf 12013707411) (lf 1144030866671910996) (lf 12013707411) (lf 12013707411)) (node (lf 8120623129) (lf 109964048269376) (lf 8120623129) (lf 8120623129)) (node (lf 8120967257) (lf 9003074038853966594068) (lf 8120967257) (lf 8120967257)) (lf 2089087)) (node (node (lf 1288081172555055126) (lf 10200907800) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1144019870952112286) (lf 116009886548010) (lf 1144019870952112286) (lf 1144019870952112286)) (node (lf 8302034753247350751392) (lf 6936768495413189017636) (lf 8302034753247350751392) (lf 8302034753247350751392)) (lf 3309863))) (node (node (node (lf 22541666230281) (lf 3211639) (lf 22541666230281) (lf 22541666230281)) (node (lf 128104447385737) (lf 7527136360068471586846) (lf 128104447385737) (lf 128104447385737)) (node (lf 59928551661581) (lf 7674692286165279014920) (lf 59928551661581) (lf 59928551661581)) (lf 1925227)) (node (node (lf 113810124972175) (lf 13087604776) (lf 113810124972175) (lf 113810124972175)) (node (lf 1369121227708629008) (lf 1144014369366392884) (lf 1369121227708629008) (lf 1369121227708629008)) (node (lf 1008921229322158224) (lf 747685508603494414) (lf 1008921229322158224) (lf 1008921229322158224)) (lf 16712130791)) (node (node (lf 116558232961156) (lf 7084261372214724771856) (lf 116558232961156) (lf 116558232961156)) (node (lf 12685107371) (lf 123158724870216) (lf 12685107371) (lf 12685107371)) (node (lf 761939) (lf 882796797167697958) (lf 761939) (lf 761939)) (lf 3285391)) (node (node (lf 864779649745617040) (lf 9150449835259330035736) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 46734412161093) (lf 1062972118612672548) (lf 46734412161093) (lf 46734412161093)) (node (lf 1990887) (lf 6936768496512700645414) (lf 1990887) (lf 1990887)) (lf 3506491)))) (node (node (node (node (lf 1204363) (lf 3359055) (lf 1204363) (lf 1204363)) (node (lf 125355601207458) (lf 11274616860) (lf 125355601207458) (lf 125355601207458)) (node (lf 13893181639) (lf 1062972119417978928) (lf 13893181639) (lf 13893181639)) (node (lf 6778560549) (lf 8781496949281563050026) (lf 6778560549) (lf 6778560549))) (node (node (lf 6198790635083801870468) (lf 918841536031588368) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 33538124898341) (lf 102265856147496) (lf 33538124898341) (lf 33538124898341)) (node (lf 8707854109071898132620) (lf 9002677717688710758412) (lf 8707854109071898132620) (lf 8707854109071898132620)) (lf 13429720636300764741676)) (node (node (lf 10035389090457605750792) (lf 13087719478) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 3557187605) (lf 1144037459110920244) (lf 3557187605) (lf 3557187605)) (node (lf 729159) (lf 1044923084413141012) (lf 729159) (lf 729159)) (lf 1121531563521933528)) (node (node (lf 88520954929289) (lf 9150485859658302554128) (lf 88520954929289) (lf 88520954929289)) (node (lf 35738221977645) (lf 139652204838996) (lf 35738221977645) (lf 35738221977645)) (node (lf 1663131) (lf 1044932980823097394) (lf 1663131) (lf 1663131)) (lf 3391763))) (node (node (node (lf 4630814725) (lf 3490139) (lf 4630814725) (lf 4630814725)) (node (lf 26940786663461) (lf 12482723868) (lf 26940786663461) (lf 26940786663461)) (node (lf 128106595147973) (lf 7231754255613330292744) (lf 128106595147973) (lf 128106595147973)) (node (lf 16040927463) (lf 7674692309255023198258) (lf 16040927463) (lf 16040927463))) (node (node (lf 11476885643) (lf 10939105308) (lf 11476885643) (lf 11476885643)) (node (lf 11879669927) (lf 139649252048936) (lf 11879669927) (lf 11879669927)) (node (lf 8191291231262545068174) (lf 8707601870102859120652) (lf 8191291231262545068174) (lf 8191291231262545068174)) (lf 1144045712696983758)) (node (node (lf 114910844559497) (lf 12886237248) (lf 114910844559497) (lf 114910844559497)) (node (lf 100617327796375) (lf 139650191573046) (lf 100617327796375) (lf 100617327796375)) (node (lf 2023647) (lf 6567833605142233874452) (lf 2023647) (lf 2023647)) (lf 16846332093)) (node (node (lf 10671579275) (lf 1116976278524887064) (lf 10671579275) (lf 10671579275)) (node (lf 2089153) (lf 1004406080392364044) (lf 2089153) (lf 2089153)) (node (lf 778319) (lf 1099008062188847212) (lf 778319) (lf 778319)) (lf 3473695))) (node (node (node (lf 9597689991) (lf 3178861) (lf 9597689991) (lf 9597689991)) (node (lf 3288670217) (lf 16643981340) (lf 3288670217) (lf 3288670217)) (node (lf 1663051) (lf 1062937482117349384) (lf 1663051) (lf 1663051)) (lf 13282196222757233557544)) (node (node (lf 112159850864778) (lf 139651063988252) (lf 112159850864778) (lf 112159850864778)) (node (lf 1368207) (lf 1008922871206674476) (lf 1368207) (lf 1368207)) (node (lf 123709085573325) (lf 6936777489418304241676) (lf 123709085573325) (lf 123709085573325)) (lf 16712114405)) (node (node (lf 29139004497941) (lf 16644595832) (lf 29139004497941) (lf 29139004497941)) (node (lf 3557105689) (lf 9150512907644345892928) (lf 3557105689) (lf 3557105689)) (node (lf 8120901657) (lf 801730904363253796) (lf 8120901657) (lf 8120901657)) (lf 17114783983)) (node (node (lf 10805829775) (lf 954846689523826712) (lf 10805829775) (lf 10805829775)) (node (lf 4362575921) (lf 122609506451536) (lf 4362575921) (lf 4362575921)) (node (lf 843877) (lf 9002803831672416895012) (lf 843877) (lf 843877)) (lf 3244331))) (node (node (node (lf 79790579942186610048679940) (lf 3195259) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 8560081976655523119240) (lf 109961766567966) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 100344827939109294114897932) (lf 7674728314962298044424) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (lf 7449960523)) (node (node (lf 13892837519) (lf 107214597963820) (lf 13892837519) (lf 13892837519)) (node (lf 11879653521) (lf 918839882200645684) (lf 11879653521) (lf 11879653521)) (node (lf 1745107) (lf 6936714440123032567822) (lf 1745107) (lf 1745107)) (lf 17114783975)) (node (node (lf 2080579607) (lf 79168327221264) (lf 2080579607) (lf 2080579607)) (node (lf 103916399648923) (lf 9372062992111659581512) (lf 103916399648923) (lf 103916399648923)) (node (lf 679963) (lf 792727003643379754) (lf 679963) (lf 679963)) (lf 3424519)) (node (node (lf 1008911880453030032) (lf 112160387203096) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 97926681115943860034904130) (lf 1004406082137194534) (lf 97926681115943860034904130) (lf 97926681115943860034904130)) (node (lf 1925315) (lf 8560136018197622521894) (lf 1925315) (lf 1925315)) (lf 3547567))))) (node (node (node (node (node (lf 90119) (lf 3293509) (lf 90119) (lf 90119)) (node (lf 1351843) (lf 9150539907251877609496) (lf 1351843) (lf 1351843)) (node (lf 125907840344261) (lf 1004406082405629994) (lf 125907840344261) (lf 125907840344261)) (node (lf 8929278100447367282850) (lf 7231916403891613597738) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 79791760605869320014209028) (lf 3441023) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 32438613270539) (lf 116558836432926) (lf 32438613270539) (lf 32438613270539)) (node (lf 130305886871693) (lf 720654015100207116) (lf 130305886871693) (lf 130305886871693)) (lf 15906726059)) (node (node (lf 44531361898509) (lf 100066497314868) (lf 44531361898509) (lf 44531361898509)) (node (lf 32439284441139) (lf 13422362676) (lf 32439284441139) (lf 32439284441139)) (node (lf 64327135043605) (lf 7674692289463813898254) (lf 64327135043605) (lf 64327135043605)) (lf 8121147509)) (node (node (lf 10268893331) (lf 7084369458605781860368) (lf 10268893331) (lf 10268893331)) (node (lf 12550758555) (lf 139651667968076) (lf 12550758555) (lf 12550758555)) (node (lf 1827037) (lf 1044928582776586282) (lf 1827037) (lf 1827037)) (lf 3326217))) (node (node (node (lf 7158066364012550996100) (lf 3375445) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 10847144912192706764834) (lf 139646432804892) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 15503777927) (lf 1099000916571226162) (lf 15503777927) (lf 15503777927)) (node (lf 16443613413) (lf 8707664940288851722288) (lf 16443613413) (lf 16443613413))) (node (node (lf 7379454317793767399556) (lf 878288798956634136) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 59926403964941) (lf 105564391079976) (lf 59926403964941) (lf 59926403964941)) (node (lf 61028331806735) (lf 846764700271607820) (lf 61028331806735) (lf 61028331806735)) (lf 1957999)) (node (node (lf 114908697059469) (lf 1008908582051905594) (lf 114908697059469) (lf 114908697059469)) (node (lf 4094074901) (lf 8265006136212335362102) (lf 4094074901) (lf 4094074901)) (node (lf 974871) (lf 6493992585651732906004) (lf 974871) (lf 974871)) (lf 13946306040905086091322)) (node (node (lf 972865490711134356) (lf 116557896908816) (lf 972865490711134356) (lf 972865490711134356)) (node (lf 11658630518499183001628) (lf 139654620758136) (lf 11658630518499183001628) (lf 11658630518499183001628)) (node (lf 6510321693) (lf 1044938478381236284) (lf 6510321693) (lf 6510321693)) (lf 3408153))) (node (node (node (lf 10000375941) (lf 3440993) (lf 10000375941) (lf 10000375941)) (node (lf 26940786663433) (lf 1116998268757737500) (lf 26940786663433) (lf 26940786663433)) (node (lf 128107668906181) (lf 720657313366704136) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040911047) (lf 8560172059089269456956) (lf 16040911047) (lf 16040911047))) (node (node (lf 24740957921293) (lf 102265520603164) (lf 24740957921293) (lf 24740957921293)) (node (lf 11879637135) (lf 139646432870444) (lf 11879637135) (lf 11879637135)) (node (lf 44535523156041) (lf 6936741460621285212172) (lf 44535523156041) (lf 44535523156041)) (lf 16577880243)) (node (node (lf 7674638256168252850312) (lf 954875284275494988) (lf 7674638256168252850312) (lf 7674638256168252850312)) (node (lf 3691421721) (lf 7822347331036307374138) (lf 3691421721) (lf 3691421721)) (node (lf 9076798002143725928598) (lf 8707664924895688933396) (lf 9076798002143725928598) (lf 9076798002143725928598)) (lf 15906611389)) (node (node (lf 10478164980977407000588) (lf 86871619387416) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1532063) (lf 116009215361044) (lf 1532063) (lf 1532063)) (node (lf 2089183) (lf 6567806592340562624548) (lf 2089183) (lf 2089183)) (lf 3227941))) (node (node (node (lf 13355835527) (lf 3285391) (lf 13355835527) (lf 13355835527)) (node (lf 92919941079177) (lf 954849988058710046) (lf 92919941079177) (lf 92919941079177)) (node (lf 13758980235) (lf 7674593206973476683784) (lf 13758980235) (lf 13758980235)) (lf 128108474212521)) (node (node (lf 9961376916589078724614) (lf 954870333990141982) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 1450033) (lf 17046683692) (lf 1450033) (lf 1450033)) (node (lf 123709085556937) (lf 8560136003903971360780) (lf 123709085556937) (lf 123709085556937)) (lf 2023543)) (node (node (lf 83418980840616371454885892) (lf 83572547584016) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11511308763640348606488) (lf 9150593972437638709312) (lf 11511308763640348606488) (lf 11511308763640348606488)) (node (lf 15101272265) (lf 1062939682751217700) (lf 15101272265) (lf 15101272265)) (lf 8120967233)) (node (node (lf 106113677910161) (lf 7379535382582227583000) (lf 106113677910161) (lf 106113677910161)) (node (lf 106115557105825) (lf 950356289404665892) (lf 106115557105825) (lf 106115557105825)) (node (lf 106994141370981130044981282) (lf 7674692301558441803812) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3162419)))) (node (node (node (node (lf 1204357) (lf 3424585) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 136349643374616) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 1062965521945559082) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7047258181) (lf 9002803834970951778346) (lf 7047258181) (lf 7047258181))) (node (node (lf 84122371432581) (lf 89619861569552) (lf 84122371432581) (lf 84122371432581)) (node (lf 10994736881380117200906) (lf 11274649640) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 130306155323533) (lf 6272559594774731063308) (lf 130306155323533) (lf 130306155323533)) (lf 15772246187)) (node (node (lf 26939175837705) (lf 1335348) (lf 26939175837705) (lf 26939175837705)) (node (lf 837769598262853778) (lf 954876376337989684) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 134705007206549) (lf 738678309751390228) (lf 134705007206549) (lf 134705007206549)) (lf 8121131113)) (node (node (lf 12282224791) (lf 7379562399781945344016) (lf 12282224791) (lf 12282224791)) (node (lf 1548349) (lf 9150593980134220103758) (lf 1548349) (lf 1548349)) (node (lf 1810587) (lf 846773497706807344) (lf 1810587) (lf 1810587)) (lf 3244303))) (node (node (node (lf 2483101701) (lf 3539285) (lf 2483101701) (lf 2483101701)) (node (lf 12282306727) (lf 426012) (lf 12282306727) (lf 12282306727)) (node (lf 44535120437257) (lf 1062972120223285308) (lf 44535120437257) (lf 44535120437257)) (node (lf 16443547813) (lf 8560136023695180660784) (lf 16443547813) (lf 16443547813))) (node (node (lf 1812062219) (lf 918841536568459288) (lf 1812062219) (lf 1812062219)) (node (lf 33538393350157) (lf 113260972589096) (lf 33538393350157) (lf 33538393350157)) (node (lf 100949364644900102929465414) (lf 1098966279404814348) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (lf 140203773485263)) (node (node (lf 97316510998665) (lf 900827140743299136) (lf 97316510998665) (lf 97316510998665)) (node (lf 7852171285) (lf 112162400469046) (lf 7852171285) (lf 7852171285)) (node (lf 1777863) (lf 9002749779680795328532) (lf 1777863) (lf 1777863)) (lf 2056379)) (node (node (lf 1269787) (lf 83565836730392) (lf 1269787) (lf 1269787)) (node (lf 1581243) (lf 950340894631034892) (lf 1581243) (lf 1581243)) (node (lf 15101305045) (lf 936856485370658884) (lf 15101305045) (lf 15101305045)) (lf 3440925))) (node (node (node (lf 13221666949) (lf 3195235) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 13690830876) (lf 57727112241161) (lf 57727112241161)) (node (lf 128107668906121) (lf 747685508200841224) (lf 128107668906121) (lf 128107668906121)) (node (lf 9076870068535266164902) (lf 8707800054874742849596) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 81000834017446539126980612) (lf 112163272884252) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 16040468623) (lf 12885426220) (lf 16040468623) (lf 16040468623)) (node (lf 44535523123217) (lf 9002776796880513089548) (lf 44535523123217) (lf 44535523123217)) (lf 66528305913909)) (node (node (lf 82814444134824463330082835) (lf 1008922877850550356) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 8120705079) (lf 136351925076026) (lf 8120705079) (lf 8120705079)) (node (lf 8120901717) (lf 8707709960891962720276) (lf 8120901717) (lf 8120901717)) (lf 137454792966332)) (node (node (lf 10478164998020038557708) (lf 83566373732376) (lf 10478164998020038557708) (lf 10478164998020038557708)) (node (lf 2089143) (lf 1062972117538930708) (lf 2089143) (lf 2089143)) (node (lf 123709890896033) (lf 8707628904894762926116) (lf 123709890896033) (lf 123709890896033)) (lf 3162407))) (node (node (node (lf 13745036271623) (lf 3195253) (lf 13745036271623) (lf 13745036271623)) (node (lf 128104447402121) (lf 100066161770526) (lf 128104447402121) (lf 128104447402121)) (node (lf 59928820162629) (lf 7674638242969750470664) (lf 59928820162629) (lf 59928820162629)) (lf 1049465172316979368)) (node (node (lf 9731956871) (lf 1144021518340046878) (lf 9731956871) (lf 9731956871)) (node (lf 35737416572945) (lf 1008906378532012084) (lf 35737416572945) (lf 35737416572945)) (node (lf 1008921229322191048) (lf 9003074034455920082956) (lf 1008921229322191048) (lf 1008921229322191048)) (lf 113039213253971786519593014)) (node (node (lf 954846693886673028) (lf 900799095143366672) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11585104750433446281242) (lf 113263120072776) (lf 11585104750433446281242) (lf 11585104750433446281242)) (node (lf 14564270233) (lf 792724804620124198) (lf 14564270233) (lf 14564270233)) (lf 3219847)) (node (node (lf 123705863905425) (lf 7379562404179991855128) (lf 123705863905425) (lf 123705863905425)) (node (lf 1630403) (lf 950362886474530852) (lf 1630403) (lf 1630403)) (node (lf 1876163) (lf 9002857874867945439268) (lf 1876163) (lf 1876163)) (lf 3359035)))) (node (node (node (node (lf 1204359) (lf 3440973) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 92362466721820) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 846773492539424816) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 7315693605) (lf 7674692304856976687146) (lf 7315693605) (lf 7315693605))) (node (node (lf 110511187435657) (lf 878304191582781456) (lf 110511187435657) (lf 110511187435657)) (node (lf 33538393350187) (lf 1116985074618105896) (lf 33538393350187) (lf 33538393350187)) (node (lf 130306960629901) (lf 7231790286609372577804) (lf 130306960629901) (lf 130306960629901)) (lf 1639370194860933164)) (node (node (lf 10035244958226898321416) (lf 12214255651) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 8929061901273685835922) (lf 1117009263874179124) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 9003002018649834406036) (lf 801728704534691860) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1121531563521933528)) (node (node (lf 1677893641) (lf 9150449830861283524624) (lf 1677893641) (lf 1677893641)) (node (lf 33539064504365) (lf 9150593983432754987092) (lf 33539064504365) (lf 33539064504365)) (node (lf 2056403) (lf 1062946279820984368) (lf 2056403) (lf 2056403)) (lf 3440913))) (node (node (node (lf 4630618117) (lf 3359067) (lf 4630618117) (lf 4630618117)) (node (lf 15503646887) (lf 12214255644) (lf 15503646887) (lf 15503646887)) (node (lf 99135164195684672269221896) (lf 720652915320127496) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 7047274535) (lf 8707746005082144538672) (lf 7047274535) (lf 7047274535))) (node (node (lf 11476770955) (lf 10939990040) (lf 11476770955) (lf 11476770955)) (node (lf 59927477723173) (lf 123156577386536) (lf 59927477723173) (lf 59927477723173)) (node (lf 131405666967695) (lf 6936714439023520940044) (lf 131405666967695) (lf 131405666967695)) (lf 17114718439)) (node (node (lf 114910844559501) (lf 954870336271843392) (lf 114910844559501) (lf 114910844559501)) (node (lf 1499191) (lf 123157516910646) (lf 1499191) (lf 1499191)) (node (lf 2023635) (lf 6936741465019331723284) (lf 2023635) (lf 2023635)) (lf 16846315707)) (node (node (lf 3959660571) (lf 918817891967795224) (lf 3959660571) (lf 3959660571)) (node (lf 12953510047) (lf 1004396184787566604) (lf 12953510047) (lf 12953510047)) (node (lf 1810645) (lf 1044949473497514064) (lf 1810645) (lf 1810645)) (lf 3359007))) (node (node (node (lf 2617319431) (lf 3228009) (lf 2617319431) (lf 2617319431)) (node (lf 2751766537) (lf 1117005965339246620) (lf 2751766537) (lf 2751766537)) (node (lf 8560262138234951729288) (lf 882793497022201864) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 13282128667113555558440) (lf 9003056046445689634876) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 79174300680324) (lf 123158389325852) (lf 79174300680324) (lf 79174300680324)) (node (lf 1400975) (lf 1144026463994478636) (lf 1400975) (lf 1400975)) (node (lf 53331750395921) (lf 8560081960708442816524) (lf 53331750395921) (lf 53331750395921)) (lf 16712114419)) (node (node (lf 12013723795) (lf 15033720928) (lf 12013723795) (lf 12013723795)) (node (lf 4362510377) (lf 9150485886046581620800) (lf 4362510377) (lf 4362510377)) (node (lf 6510288921) (lf 747687708834709540) (lf 6510288921) (lf 6510288921)) (lf 8523833455)) (node (node (lf 1288081172555055118) (lf 819738698689445912) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 1581121) (lf 122606956314666) (lf 1581121) (lf 1581121)) (node (lf 1013431976714764448) (lf 7674638258362913259556) (lf 1013431976714764448) (lf 1013431976714764448)) (lf 3326247))) (node (node (node (lf 40133852274697) (lf 3252619) (lf 40133852274697) (lf 40133852274697)) (node (lf 128104984289417) (lf 7822284265248361283614) (lf 128104984289417) (lf 128104984289417)) (node (lf 100344237589254090412032012) (lf 8560136001704948105224) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 7449976939)) (node (node (lf 13892722831) (lf 10939170860) (lf 13892722831) (lf 13892722831)) (node (lf 1369129474381381648) (lf 864793387331960884) (lf 1369129474381381648) (lf 1369129474381381648)) (node (lf 1008921229187940496) (lf 765699907113009166) (lf 1008921229187940496) (lf 1008921229187940496)) (lf 16712130743)) (node (node (lf 116558434312324) (lf 86871082516496) (lf 116558434312324) (lf 116558434312324)) (node (lf 12685107355) (lf 9150593976835685220424) (lf 12685107355) (lf 12685107355)) (node (lf 761931) (lf 1044926383753330726) (lf 761931) (lf 761931)) (lf 3293443)) (node (node (lf 1008894837821472912) (lf 109961363914776) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 46734143692805) (lf 1098994318561935396) (lf 46734143692805) (lf 46734143692805)) (node (lf 1892547) (lf 8560081975002093977638) (lf 1892547) (lf 1892547)) (lf 3244349)))) (node (node (node (node (lf 1335435) (lf 3408207) (lf 1335435) (lf 1335435)) (node (lf 1026913085091496068) (lf 1116985074618007580) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 15503794375) (lf 1098994319367241776) (lf 15503794375) (lf 15503794375)) (node (lf 15906709733) (lf 8707746001783609655338) (lf 15906709733) (lf 15906709733))) (node (node (lf 7379382255801213173892) (lf 1008913528579162128) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 24741897609229) (lf 7527136365566029725736) (lf 24741897609229) (lf 24741897609229)) (node (lf 8707854107422429315212) (lf 738678309214519308) (lf 8707854107422429315212) (lf 8707854107422429315212)) (lf 1639370194458083372)) (node (node (lf 10035389090457605734408) (lf 878307492936286266) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 7852171315) (lf 16643981364) (lf 7852171315) (lf 7852171315)) (node (lf 729111) (lf 1062937482922655764) (lf 729111) (lf 729111)) (lf 136905708339416)) (node (node (lf 88520954912905) (lf 8265060158517142978576) (lf 88520954912905) (lf 88520954912905)) (node (lf 35738221977629) (lf 9372062998708729348180) (lf 35738221977629) (lf 35738221977629)) (node (lf 2056347) (lf 1062947379332612146) (lf 2056347) (lf 2056347)) (lf 3424531))) (node (node (node (lf 9463472261) (lf 3539291) (lf 9463472261) (lf 9463472261)) (node (lf 2751782949) (lf 900825483422728220) (lf 2751782949) (lf 2751782949)) (node (lf 128107132035271) (lf 7674476113383164837896) (lf 128107132035271) (lf 128107132035271)) (node (lf 16577798375) (lf 8560136024794692288562) (lf 16577798375) (lf 16577798375))) (node (node (lf 13624500363) (lf 13086588956) (lf 13624500363) (lf 13624500363)) (node (lf 1450155) (lf 105557411659820) (lf 1450155) (lf 1450155)) (node (lf 8781650092566125297806) (lf 9002749775282748817420) (lf 8781650092566125297806) (lf 8781650092566125297806)) (lf 8255348851)) (node (node (lf 114910844690577) (lf 12885450816) (lf 114910844690577) (lf 114910844690577)) (node (lf 12282290327) (lf 105565599039546) (lf 12282290327) (lf 12282290327)) (node (lf 1826967) (lf 6936768486617095995412) (lf 1826967) (lf 1826967)) (lf 16846266557)) (node (node (lf 12550660251) (lf 6715326495137909162008) (lf 12550660251) (lf 12550660251)) (node (lf 17114341535) (lf 1098994316951322636) (lf 17114341535) (lf 17114341535)) (node (lf 1040479) (lf 6494001601647080685604) (lf 1040479) (lf 1040479)) (lf 3490079))) (node (node (node (lf 10134560903) (lf 3195245) (lf 10134560903) (lf 10134560903)) (node (lf 7046832169) (lf 17046683676) (lf 7046832169) (lf 7046832169)) (node (lf 5302231115) (lf 1098966279136378888) (lf 5302231115) (lf 5302231115)) (lf 136904835915977)) (node (node (lf 112159649513604) (lf 837759151492251678) (lf 112159649513604) (lf 112159649513604)) (node (lf 1958055) (lf 14227767340) (lf 1958055) (lf 1958055)) (node (lf 114912858316945) (lf 8707664920497642422284) (lf 114912858316945) (lf 114912858316945)) (lf 16712114389)) (node (node (lf 46731190542357) (lf 17046986878) (lf 46731190542357) (lf 46731190542357)) (node (lf 8120606745) (lf 116561118134336) (lf 8120606745) (lf 8120606745)) (node (lf 15101272277) (lf 846766900637040676) (lf 15101272277) (lf 15101272277)) (lf 1148555360443678942)) (node (node (lf 8191075032088930599054) (lf 10200973336) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 532529) (lf 129756533358700) (lf 532529) (lf 532529)) (node (lf 876645) (lf 6936777502612443775012) (lf 876645) (lf 876645)) (lf 3326251))) (node (node (node (lf 79791760533807327459983364) (lf 3219847) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 1044928033423917192) (lf 112160789856286) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 130306155323595) (lf 8560226073697495678984) (lf 130306155323595) (lf 130306155323595)) (lf 7449960491)) (node (node (lf 7600770206283894702214) (lf 1335340) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 12953460881) (lf 954868679756480564) (lf 12953460881) (lf 12953460881)) (node (lf 1728707) (lf 6936723447322287325198) (lf 1728707) (lf 1728707)) (lf 17114783927)) (node (node (lf 1677910023) (lf 9664036880) (lf 1677910023) (lf 1677910023)) (node (lf 138001394393267) (lf 113263388508236) (lf 138001394393267) (lf 138001394393267)) (node (lf 1007691) (lf 801734202898137130) (lf 1007691) (lf 1007691)) (lf 3457287)) (node (node (lf 303139) (lf 9150503878454858579992) (lf 303139) (lf 303139)) (node (lf 97926681079912863791333380) (lf 950356289807319082) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925283) (lf 8707709970787567370278) (lf 1925283) (lf 1925283)) (lf 3178821))))))
set_option maxRecDepth 524288 in
private def p28986 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x141c10286c1029a0c343f3876b0f421ffc0b380cd08051d4e43d87e68e971d2c2c687529db30fb420b4ed3900a21ce43388728f471a5c17987758972217a0b2c14d0d8208143ff88050ed61dd43f387a310e6059418546d386aa1b4a0b2c6d306aa0592560c47515811fa61038049043512e643f87e2843b081c10e40d18fd203441b58207097231c475e8c85065e3b4a75ec2071d793b4e625804d02aa08842f683149d6f081c75b486382aa0af23bdc77b10c53b3643d87ce8fd30814638820318d6081c3f48c4b009a055411085ed0c5e0c547668c8481a303443e98c85040e086c026832f18951f4e103862f0439034606884b918e11dce3b987d28973081c18e831f18963214026862f0441019e1f780670972191c2144ecd86f60ca463a40d181a2312c103804d044217b43178c8502aa0c54194837318e93b2e34186850b413afe1ec82f29d770bcc63fc7cf10f61f82068c0d118d61fa61038ebe8f13012461f800d045a31bc10382af056631d4640828f86f63b3a068c0d1066e0a241978c848513081c31786c50442003c18940d1865e321411d822d18de081c31786c50442003c0098029009201441898c3f18fa02ac14c82890fb21f6c3b5876f0fa203441178c6681a30fac11385dd0c6618ec0688607190611d43408c80845b081c3c48c4b0fd20c7475d8327065e08b46388c6b18ea321411d826504e61b14101862f18ce31fc1108637001e012415e8313187e0dac19b8227051e3aa63e8887190fe1f6a3f4c7e904ca08b67648c7d040e0874116821a851f02ac14786790e8632023f4c7e9190a21c47544ec7840e0882754cc810c5e081c110804900a230fc63e84a108ea2b041538ed290e31fa464288710e8631d2438c7e9190a18bc1038871057e31ac1518abf987e01241104871871e3aa47638abe8fd3319c3c48c4b040e1fa46388ecb066e3ae463a8ecd18fe09cc3128ec9043e31f401480490a0e30fc0e188709d73081c75c4ecd8e1e183412686371d9a195276bc3ed00a218c42094ed587da014431884149d9b1c3c30687891896081c42a876f10de3b3436a4ed3857e31aa767c68705253b2e3c48c4b040e3b2c766c50718fa014431882209d97319c766827318fe18dc387823b04023b2c7674ed18ac61462767c60d10da1b52766c78918963b2463e86190a0e3a2463f870f0daa093431b820110da3b2e3b587cf044d3a26103862504392eb643d87d890e331d430c83eb1d521c3436a887110e61dcc3ba87f7100a0e9c20182bb054611b46408c6b15d71a1c35247e984021e24625814d0d820ce418587e70ed621b43f48ec918fa1864283870d0da51fa619c82010d821e24625814d06161fa43b787d1047609cc63f8637044d1e26103804d0f1232043158220909b21fc3f447898f1230fc0268207175a088410d86090c4a18c4317826518fe3214633884d18d62bac18f8c7102aa05d40b685650b6e3a22575cc850e1e08ec57580d702663162575c637003a02cc6228eb50f9e1dac43681750a0a1b52426c207009a086c3c48c3f05fa111a3c4c693009a081c0608ecb18d6088410d884d1d7617b431286310c5e099415d8c7d094231d423a8789190a31fc3878b0d18ce31c419c8aeb0dee0d04299871c9d970a9c426c0c10d26013410382210bda18c43178c7d190a11d44268c7509422b0418f8c7102aa0dcc18a484d8d260ca456084a18b721282401c5b70a2d1a7643b8802857b1b1418a422d809a312c0248c3f0052003c1f582070bda1824312862b0c5e31fc6408c8508ea141c20187ff10061dac3b987cf109a21841168c6b0cf20a9c34e422d85860b0415e8c83188a319c33b863500b208042f3822d0d820cdc1898c709d93081c0288631043d3b1e1f28c589d8b2184761c8770f8d086630b803904313b0634780bf05253aee75d8c4b1d7f0c9c18e832f18ea31c4642837b1d7b18bc3628315001e088275dc04d044217b43178c8506520c7c63a8c710f130dec0aa831481a31e243ff80d102c6100a75cc3731d6f0c3c188800f0bda088275ac20300b208a2759c8850f6d3ac631487489d5f14a43dd887910653ab654589ab01ca2e42755c6c50dc93a9e7558ea71342131c4d24eab93362db42658b6e9d530f6c63a4ea789aa133c5bf4ea580ae18dc1144811850209e4312866a8ce721ac40846718ce617a43384ea38b8615a42eb4ea18b86137423184bc9d0317147404447816e035a21ec447087a151a22dc7390e6e181a22ac45b0a5e115274fc3ed0a2218b420b4e9d8ade06a274dc56f03553a66422865d910220a232dc65d0bba196a74bc5ab0a163a560e38e9390563a4643c87ae9d1f169c0e385cd1d1b1eb444088449d17117c23b4e89840e08840ba862f0a253a1e37a86f10e5a181a742c5670b86138473f858b0ba53a0e2e2841d08c6136c25e4e81883a130273fc41d1cfb170c27084bc9cf7170c27385b10ba539e639787509cef15c40d548898f7e212444441ad836e0e641b741a5835a14cc0d24e75870202f41494e738c6a19fc3564e718c4219aa737c6a10d46181a736c5c1036239a2735c5410a62026c22b49e593ca39ac5958347160927964fa89e506862782735c359069a2bca734c18503a9399e2d284d708ed399605a80b90b41398e2ff85eb1cc301341104e5f82aa0c4a72ec1ff0429) (ReplayFast.packedGroup 6 0x194c2ac80790836133c21c4f498a66151438d4f478b721d227a2c4090a25200e36f88029e8737fc2398cc09e8316e43a74e9182be07223d4c1990b5a03243d48e91038d3cfe0db839902ba072279ec0c9038d3cee0b185ab0d9e31aa79cc18d0aca069a79bc5c31e5d3cd604b8e9a9e67023c04480268fe322043f84f3189f20fd42844f2f8ad6175a418c885106214a2796c6f90dfa181a28bc5650a2d208e43588229e57170c42741ad860e06b2794ce65004d3c9e37b871a9e2f0ea478b4f2580ee0662791c1bb004d3c862a984d90b993bde27e8ef68f831ff43e04f1f8b6213ac2ea4f1d812e19ba78dc8790f513c6637a86f10c0d3c5e397874c9db714a43d2888510611ede76d87b69e2b1ccc39886069e27011c0b6801d01bd3b4627e8ed09e2303d425e4f0f89fa16d428b4f0d89fa145a785c4050a253c2627e8512851f1a041474f0782aa0c3a782c1b7072a07223edc7ad0f4d029e0d8817d0fb60752052c0a50016029a781c7291dff16cc3a64efb8c7a187c3374ef38ca21c7a776c6b10d6e181a774c077086d3b9e0af8c6b89f231aa770c571034d3b6e4428842988b15c462240eb837a03ac0ef4883910a220a74fc103038d3216193819898df170c6374c838b8206e40ea4c81887620a64148881101920ae43c882a98fb20a444087a698e320a444087b898df15a44274c6b8a1a319e41588790f5e0722625c63d0ebd31160c681a6987f1b5c36e86068f7f21243df47ad91021eb2427c5b30bad1fde0d88e6d0fb707243ecc7b7110a1eaa3e7c5630e351f1e20d8436842b00f410a446b88d639fa326c0810f9e21ec3c044b98c9a192c2a344918c1a1c2c32a406b841219340354417808e037a190c61f0cd90a3e30f86a485171f1c43b88610d2d08b610584b88443049406b4005800a03446318ee71dfe00161108c7101a2318c0ff800518ce0b1416882df05ba31bc6358c83188a0a543ed87dd10ee1f1c1474005844231c40688c63045a31ac0028c810542105a002c28b000a31d2145c22d18d6088463880d118c60c8414e828a800b088463880d118c6001420bc31b051708b463580d118c60a2c20b87c3188a21ec1718ee1190500161168c6b044231c40688c6303fe0a5463782cb059a3114641867f0c763ad43e787d110f621fc3e1884f09221d0c642861b0d82085c00285e68923088463880d118c60c8c248422d81a2318c10582bf05b231bc641863b045a1f3c43d87c30fb20aac15482ad187e31d464083751d9d1f661108c7101a2318c147c31b0517034463181ff0422084c014803d007200d430b861b18fa312c61f8c81190a125474f422181a2318c0ff828b18de09443fb8efb051e3ba43e1887b0f9e1f646338edb18d60b5c1108c449db71f6463387f71df60a3c77487c310f60344631828b18de094477084171db51f663fb8efb051e3ba43e1887b0fb2034463181ff05a20b7c16e8ef318d50a3e1458c6f01a2318c154828f18e912e605b829285e30bc425c87c49dd30344631828b18de094477447f786d60e141b980d118c631d4192828b18de31ac14a83d904a21fda198c0bd0b410a2e106828b06623bb463a8f0187c20eaa198c28b057e31ac77d8eff01a2318c16282cb18ce105c622428b9dfe0344631836b070a0dcc6358c75064a0a7419887c310f61f641454eff81a2318c11f82c518cd0386313874c81bb037400680e0957f2afc3e347f78fee0cc277ec57103513ba60688c6303fe084c108861b1dd23212776c0d11dda318a77dc0d118c60cac1968c4b190a218e10688629dc319fc7704ef3990631143edc67f1df50cc60688c6303fe0cc220bc05903fe105c11485dd0bc2084c7798efa882f07fc3e787d110f621fc3e187db0426177c77d433184260cc41088617190a105c64047f990ce1fe277dc0b105193b8631d8ee09df318ec3554ef78b5e145a77ac56d0cd21c72242c5a11cca121406f4ef3975a1f0a403c841100d398676687c28517034463181ff059a39841454497890e125c2d04ef182aa3bbe023816c9ddb0ad414e82b7187e31ac6408ecf816e3b3a210c421004d3bae1f5850708010a3e10680d118c60aac14a82ad187e31ac64080b7051d3ba60688c63005200f401c8c7d189614440aa8174882f189c0688c63005200f401c803518fa312c61f83ed0a22105a198c1ff0c360cc410947f78f8e21dc3fb83a49dcf09446374ee5809e14440ba406b80d608e2390c04f1d3d1c6638c85310e411dae3b587d89dc71f9442bc87710ad1dae3b587e105e53b8610187cf0fb208a4003828c9dbf18947634edd8b721d3276dcc8305c63112730c67f19051da63b4800882cf041417840d182ce0344562422180b20884114476d8eda002255fc8770fed08b6100822900b20b5c6224167845a31bc0b3862b19020ac463a829b18d617ac10382b3187e02dc1ba829282cf08b4637820702ce31d41578abe844318ec16c8c8282cf081c0b380290441059e1168c6f040e059c64082b3157d1dbe3b7885f0d29059e1038167157d21be437887f10a91f9e63f82f68f430fb420bc495082d1e261f586190a0e100a0b3c4831896059c248c7431909120e1038e6082cf08b4637829918d6081c343816704410c3624884830b41059e1168c6f053231ac0688207001a01443c4829318fa31c41b583eb0c32)) (q (ReplayFast.packedGroup 6 0x142281bc8250f82075a81ac7ab1d6620747fecffd03a540ce316840ea063119c24f502f83160282816c055001140ae05980d6a05306340d55027883a12ea812ce6f2047203c3a450218362072280fc04b082140762a281a6a03718b420a501981ca075a752c41b1d49405e20a8629093940563db85cca027312c3375011812a0692807c729201b1bcc3af500b812a06aa804c52f0a8606a2803c6650c0d40163188ed8a00715140d54fff9ffe1432800c50b1fff197442285cc9ffb14942584ffb89923a927fcc1b91cd13fde2c081d29feb107427946b18d6e1ac461f4ff38d021a927f8c7ad038d3fbe2d88ea29fdb1cbc3a74fd581923f527f0c4191fc132061fa85a91902142a7f5c04b08253fa60be80e503323c6c4104fe7883603947f3882098fb31f42864fe78ffa10e27f2c5670bad10ee2ad86cd0a360fcc387843a9fc708d4380864e9fc301b422b4fdf90321ec242fc17d01ca217a7eec75f0d4e07642598fdb90461ef27ecc80f0b413f5e43f84569fab16b43d68815038e160423b4fd3808e035a7e8ce6f08ca1262049c0930816114a7e7c6770c16195c34c8fcd907621527e5c041013d3f2600e816c905310ec414850890431eec410885e9f8f158c40186df02b63c240cc83f31f8b149421b4fc3883a12f27e0c80f0e993efe20d84b09f7b01142084fbb90d2027a7dcc6270e393ede05980de9f6b15a42e94fb382fa06c40e94fb18e7e16827d7c81910593dfe2d483f51efe142a7d6c55f1e55221e3bf88870eb53eae31684129f53118c25d4fa78b661762178c2f11cb93e962c084b09f470bf40a34fa1905210da7cfcec31cb91dde349874a8bcf1ddc2f34f9d8b663e6e2b385d29f27188c2094f89835e168263ecc7d03313d762d7855f0ba53d56386850c9e4301443188ec69dcf1ca43af4ea588be12ba74bc5a71f353a3e36f88858ac61c647848f0d0cca21f2440c6690e3121fe2a0871e90fb013c209487b88c612f243cc6df0e3121de2b6866908ae150438e48758b62174a435c66908a921a602080450a29018e031854690cf103478448658c4e18a438b854108a1217e2de8f9290b715947c4440989fa1022428c5ab1eb9029e2e080a6909316ac7734165863e0592420c4f91d2d20fe2dd8e8e85d30ba47aa483d8b763c8210ac61d04290c2e1278ea4843307fc10c41d78b82075a112c20104490816102830a861308141844229840208a2113c201044d0a36101828c87ff0fac1ff440187d610021fec3eb07f9100e1f58402842707fc10944b18b7a12c2286c4f90a19142627c850883a717040e941d98b8207623adc5bf0eb512d62de84b4895f16f425744b38b7a12ca10bc1ff042d08460ff82109067212441947b390921eca3b8c8770ee11e0e43b87828fd721dc3f5472790fe1c9a3b6c87f0ed9200643f88008f8b21fc3e2483b90fe217a02dc86b00b5206643588188f3321ac3cc477f90f21dfa0a7c879029d1de643c87788f3b22043ce477d91021df240ac88110291e7e442879e8fdf22143f747fb8ff621a241cc7fb10b520263fd88088f2321043c8478590821e123f6c8670fd91da643d8768906f21ec432478d90f61e32393c87d0e4d1bbe43a86ee8bcf21442f34585907e161241ac83b0b0920ce41e85848f3f20dc2c2479d90721612294c8350a511dfe4198528829f1e7c0a7477d8f3a053a02dc77f00b51de63be805a80131de400447718ee20022115c201045507562e081d49f37155c2e6c5bb0b993e6600e83149e1715842da8f0a9e8b16dc7a24c4b8b8e312a78fc5c31e3d3dce2b88f729e0f0834783484f8b8e213a3c4c03b0f113aae3178eaa857b083415e440f87da103a20ac3ed08291b2e28086ca9ceb082c73a421f840e087a10dc207043508e610482388bb3170c2ec45d78b86175a2eac5c30ba9174e2e185d28a3713f428d451589fa145228cc4fd0a3110461f6841088270fb420944bd8b8a12f22edc5c30bb510a61f784288527082c14944bf8b8a12fa25dc5c5097513062e284c089871714261475f8b8e1d7a631c0d118c50c561068314862f083418b4313841a0c4a187c20d061d0c4610683109cbf083472f41df8b92077a767c20b1d9d3b061058ec09cf7159c73d4f7b8ac63dea7cbc1b91ef13e5620f85469f27074c2c084b09f2300fc04e4f4589fa1b8c7a24c4b8dfa312a7c7c5c5083a151a7c6cc3b1982093c6734f8b8fe21ee27c4c1a7035605a479940eb8b9203aa7c3c4410a8d3e16379871e9f0718943374f81831a06a27bfc82908693df62d884dd09313dee36f871a9ef317040be81d49eef16ac0af8f049eeb27540af8ade9ecf3d9c573480f8e5a1cac30347fd90f2203a3dac7fd0f693dce37b871e9ee31c940d64f118b9210742718f109edf0eac3a64f6d81aa009a285c4f90a15144e06481ca8813144c78584090d493dae03c811e9ed32a3c567835715893d9e3b18ae49ecb194c5684f63883610e279ec5ad1e79200e2b1880298d716ac6354f618ae21c6a7afc71f0c82151a7aec16318d53d6e379871a9eb3058c0e44777801221043bb451789fa16dc28b4e698b8239a27abc7ad0f291e6e3fe879a903b221440e4f5585de25fa7a9c5b31e5f170c0f28f2e9ea31d94573480389fa200a7a7c4f90a9e058c36785ab0a193c2e27e8f0a9e9b0324265811a9e97) (ReplayFast.packedGroup 6 0x306c11e8bfca2730104050513780aa020289ac10300aa01f2899ce61224944c630d86c10da1288650d8765144144be02b87a2a25b02c4146512b80ae08aa894c67f0519449e31a8656a24b01643d1512380b208a2890c63d0b8a171c34086bc8f4718ec11445e1825a0a0a2eec5dd0bc21e8a88fc1b10b4e071a557c4d1155d447642190558a96415288dc657223320e43eb5117806a084288ac5710e3d444e193832b1bdd44462b685710145443e0178e5ca21b3b1434c510981564422885c4451dad442633f82f510e20a32883c2f518fe08a2882c5dd0bc21a62881c081220320243c34f1f8ad607bc78f4947883613342584945928e251401350ff8a8a0b7c3af50fd8d8a0c4a857c03f024242ba5b7cb6f16da13345bf50fb86560c746e950f986560c746f04b6f8992134c5b750f78ac616dc36f8f089fb316e47ec50f58892188c022841493a7132c4e94fb98a1a3a4c79e4faf8a9a3eba3dbc61f1f71147628e85250b9a1edc0ea50f399a6375415c8e30a1e31a1c31586a4a1df012406f50ed8b6e16e476c50eb8022007c2dc80dea1d3004400f80d69c1718a4316874a9b9b377415a8cda99af335c70c8de9052a38ba66bccd7052e0aa46e64cd79bb20a747054cbb997637a467382ab1c5d32ee8748cd7055232ea874c2b5055e3762556c979143a2adc5588aad09ae058c7ff50e78b721a8c3a74f65951e3d9457250e585fe037265cccb91bce0a7c6724cb985460a7465c4ccb9c2e332c15a8dcaa19f43948678cc7054232da867c2a7219d43966748deb053e386a871d0e305460ad46e750e3999a0a7465e50e1848609246ea50df891e03722bcc62b0af2087a86ec62b043d436e30586949fff152c7ff41778a9605da86cc39910a1435e064811ea1ab13742e950d383e23caa868cabf0cd9433e15c8dc8a0bf417c3dc50cd9cca3f4a758c5b70dc63ac478450cb9d1a072a6f8cdd11be20a6c6ee4091997e37c41598ddc811702440458026a1930a8468f50c783963d5c08d50c584e2086a6e3cdc7218a389c14a8de0a18b0a6c1508dd2a18700740ba4dc79c22380c1568dc6a183399485280d6a17f3c240ba4d499a92378c1978d289a930cb41958d489e7742fc65a829519a1153e2a78f3aa17f0a7c14c8dd2a17b331470182ab1b8d42ee315821ca173011c0ba45798022004c79641cf8b5a03340e641c5838a15e40e750b792ce135c4fe50b58aee1732859cced0e16339a858c04b215f02cc06c50ad816e0362855c04d0a3542a602680510a2941ce83988448af71ef441187bb0b82039420d877f0af612c27f8cff10f71429e7848f0d009e05b2852c0470096145213ec80f0e9d03be30f827c81db03b40778026a147012483850a18a66150c22b509f908e3a5a078c42501e212f284ec5fb0dc938f61cb8e3ca13716e478b50998a96169c3dc8eb30f5a197442181c70a1611c42e647778a9616ac26b80c90b9a20fc4228581102a197423d87770a1941ae062906aa12f195c04090958f0a21627cfc2f90c2e3e7c3f25093896e13ca848c0b7007e0362847c7611421421e2d89086a11b13942ec44358e1610d2845c56709da176a844c1b11ef1421e27585d8a10b17ec3524faf8b520fd47d7508388363fa2840ccdb053e383a83dd07b2106420470282b51985420e14a82ab0552331a840c29d053e334a83dd07b1baa32cc1518dc4a0f741ec65882af1b9141fe14a82ad0552386a83ec29d054238c283dc299052e32da83cc2950556333a83bc04d0aab18bc763444b8aaa112a443c41b110d3fa603b8fe88897153c2ae8a02887f112c21f8546a0eb190431f8546972f168c2864a07940e155c5cb5073902a11ea832d06d163d2afe3109064874f084c55f83a6a0e318ac763506d96361d84590506387ea142a438c8710fc5321e6438c41021e33e235acadf0d6a275282fc7ad03951ad656786b5144615440af81eb03e616ac4bf8a63036205f463e86cd0b663c5c5668f970f721eec3d68f1b038e0664064807715aa39ec56846b58d6a275282ec1c90f661fd20bbc7b720a905c60bb800f02e11ad68318a230d6a2b3c571905d20de2b241db8ae320de2b240af85ab14c641b40be86f70e3615b456883ad159a3e5c3dc87bb1d66417a837c3471589418e51186b5159e2b9c1dc8ac920c60d545725063877e418c531906d8d9a06c40af85ab0a1a209c74fceb31ef131f60be81b10aa2057c2d58c7d0a1a209c4178eb30f6a3a7c0e947778d9a1dda828c5b320a131c60ea8c710a1941462b49050a0d70324061906987fe00264048008a0cf012406b50658c3e1d2a831c3e30e321d2c30f874b0e521bcc3a6875f0b723fca830c58b0ba532163f88f1b0332321418e836ea0bf197478d88430332142c2179054a0bb1d84572505b87e2168282cc8390011415e03c811ca0ab168c2e650538d9a3c5a828c7290de61d7c1f18f5b0e3e1d3c36e86d70c7a4122827c0491d8d4136117827a8ccf198c3338606a0973acc7cb50498d02181a823c8891f2d3fde0728ff709654116334871e95bb160423d49d381ca04624e8c0e503a51ad635a89d10aae2b7235ac5510a96274a357c6b50d5e181a821cf0d1e121d240b590418c52104a81fc3f502c6210281ec1631efd40de3af86a7206e12d281dc1b103a93ebe2848faf08f940e62d48e8b1f5e))) (q (q (ReplayFast.packedGroup 6 0x117c7fec0e51ff9101e2038498a47f1ca48f3523d8a72062c79444238846151a91dc3a3039d222644481d2a47316dc786874d02b60e3c27d50038a62400a91bc39b159d48d60af850ca46703040e2521d81824872918c15f15fd3f6e008802302d93f4673280de8cc70e6c7ed44558b7213a404c8f0b080a1b6c22a86631fa2199a917cf0d0a36158476b522d899a2d6a915c2a11b0148a60178617042d489e0268174a44b312c3358e710e9145be027916ea4470ae46cb52218c6210523ebc7fb0fad3eae28a8fab1e1927ae026821a8ea339bc3a849e993d627a290fc18503b1014e2b7816b00a548760a0814901c61314258521b848e44ba90cceb319053e8e04c8fa2a42f1ed40e752158836131c21b52138c52189c7845211808e05ba412c8250f82074a43dc4df10f539d63438e74a41f3b2424f4f8b9f160dc2906c05d004d482e06483f51081405e80b849aa41315dc0e5501f8916407a7edc5ad019a072a206c40d0a350ba61748fdb12f1481e0dc9018a40b031c0e5440ba14a0362029c40b10d2429485480529d4b131c7524fdf88be3f7c23b52038a6a1682900c40d232d47fe0ad8c6aa06b039422f9035039547f60b1839f18d5275e1a7835b06c6275a5a1c3f5168547ee2708b549f2b1c047ca46fb8b8a107428086fb0a8d142643481a8886b15642d483f5086a14228fcc56723c547de2658e8aa3eb391423a8ce49fc30fcc7f051f3899612c28f8c5370ebd3bde2af8ef6a3df159c20e84e108a510861f7842090371e6c40d51ed8f260472774c4d51dd147ae2af90a5239d47a62708b5aa3cb17048f251e78dfe1d7a8f2c45f01ca132c72d81d30a421e743dc51e389c2174a8f0c0990cd7187c335464d8402015c32651df89c63a0225cc4b9047119b62f785f70cd947762f785f70cd5476e83a866aa00b014480249eb87ea27aa41ac77f1069103e705840ea3b3312c86851d7809a087a8eac44d0ce1474e0269070a3a3055418a45ff8be217fc35251cf8abe3bdc7d59170a39b11144348412a10b17b4842447d8d0e0a4a23cc4790aee11f27c9c4431f25472e3188482a3930394258515d8c5e45728e3cd1f032e317276cc62d00963b628e2c17d13a1470e18d8d46a38314b42d051bf8c4e18a428d51bd8c5e087a8ddc7290e9d46e648c891d004d3fd622b8ff508a946de03080a0a36b12fc261841d09ed46ce03b843aa13b17ac84e44098ac210228d8d1b106aa0d7c57851b193be0d244f14fdb85d20bb45474e5b88be03940e98fdb096138e66ed90211c1938de14985eb1d8d38861f784ff0a8d37c66f88e21055a0a547114e219c760a847074e1f9c72396c14d8e2099b7336c2838c909c0f381c15982991c3d381e71b82a71c0d46be2958539034d4076298901ca35b08341048340a33314dc2808315068145360c6919903553f0e7158e2d08de38c246ac05d007e0282469c4f90b521e72462c8d311aa009a043c8c51186009a042c0850002021a2eac4e31f8514ce27285d50a5e14cc25e859d03bd418e2d490628a2716b42894c818a9a32027bfc54d1efd219630f8864a22704f48a64fff8b463ffa83ec32f2225408614a907c940f112c50340938ac2024a27dc5a72041053e27d814e8efb13ec3be519f8b8e467a8b7c62d22dd46ae31e8320a1ab16c486a50ef816e43ba862c043218908562b48f5a83ff07fc10a50018a96168c80051718abe45c2869c56b21a546a62d98fb49e8b15847a25051a0a231ba257c4cd083612ba8d3c1bf0b921cbc2dc85a0a34b06fc0ef51a383c206240d580eb1e65468622f8946a33f13fc1f785710de6151a8cec4c309dd466e3b08960a33314c41a04f7d87da0fc47be51978abe16bc784519587e20fbc27280f70979464e37991148337066c2a351919a920c6c697518f84e2087a850c59f0e9d332e8508e9a997332e4665504ba096209a8c6c20f219e0adc871518b870e16828c4c7b5039945fe2a6885098e316ac63850738dfe45fa2d2c5a50992117c8399054a30f0fb41f79185812e15bc22950cb8b46432c82a518384e6457a8c0c57109fe0fbc37b917f831a151a8bec1891dc145ee1cc81b703913a3674b8e8d1e7d05de0bb81d498e3058c0d88c70a2eb0e7c8ba517987da43da8bbc56d208906460c88546a2eb058c2d587f6a2e715c47ad51718b5e14528b7c5110829401e33090069093154442451658c7a1a24303484f8ad6213a600cc0122ca301c1548be4a2cb0a5c8b24c0198362fa414e8c00a2db0ebc767516b801630be00a80da983b30bc8b582a9056e30728b5cbe905622fd23d0c04b0c521e828b4c22f06811126224849aa20f0b7c140430b80b2441a100c2010615459e030809ca2cb0a545f851638022037a617cc2f18360ab45f85161809243725eccbd317b20a545eb515f8c4a4576024821ea28b170c29f85c90a5a45140d34be197a62f841568bd8977345745dc8bbd05522eca8aed15d17d20abc5f8515d85560ad460d515b812a07e28acc62504ea455e021821ea27f09bc89f51558f961e1403e51538f0a1f2a8a8c66f229f17cc3525109853244228a6c2770605452e25389a4a293192411c5147889a02828a2c1fb025a06a28a1c64304714506030805d05c92f060728bc0a27f190c0308238a27b297c52d876114b944ee33b86989ce7129c7394bfd97e2) (ReplayFast.packedGroup 6 0x472433e857f0aee0dc41b78f05051a05343ee87df0ee21fec03881831df2016a21acac926162ca41768101146e0f24591839514de1ac459b856b0b8e246448e87290b6610d45998eb120860eac3a78cd3059a0b2c3af8c890a823cb4072868509862cc221ac729146e0e540d885ab0396431c3d587af01ca3acc3fe882b1662320c86a86bb09c21494597900d165a10d459d50c7946e2b2492580c7218d40d60d880c9099640d2987d02f0f554c3673d8b2e909f07bc427530b8d624c268698b368d630ef435853058a962142358d3051652246448e8767167615c43585307856631e2982c6f316761d9c1de8b28a60731bc59d53018eca2cf297fc76316753bd60cc850d00ee1b3477a8b2ca5fb15b433752fba04e0b8c74152f98ada1c7a97bc76116794bce1ca91aca3fb169c1ed91ac9e231b348fe459d8ece2cea210ca370b4e06fc59181bd037616742cc81af0b1e172448c8f1116624bcc2e684c509922cbc97a87af10560eec59487670eca2cec59e856d24ca1bcc59985470a1610841f980d509354bd697781c8a5e706fc5918a37108a1eb478283bb16514bc63d684fb25df0e6c56452ed8ada11628ebc62f23ad49ae307926a800f18ec33f8006a5d708a488c8654a5d316d42028498a5cf134c82a4add81922b7441f52e59d821a1c1988292a5c713cc78584f4a5c30c6c72152df8a020c5289cc06122714b7637581850ab203940dc92db8af6074a174c2e9159e2a9c1758994a5b332940818c52a5af20243c3807ea0e7171c83940638316018a969d2d31ab54b561538dc4a5a735f414f8ca4a47b061c91e52d18b66174a810c5b31e6d105631f9075087a10542b186709b93372483f90211c0937266ea8deb05363722967c55102fa49e41948c70a59b158c2db92b09caf1c4472b52cb84ae092c6e051d98e5247626efc31f065a377a964c2731d11395e3868e56a433055472f83ad062920a626a83f510513d6628f92190f5516362d58f5880cf15c437981890b92079479b85890b1a163c2a3900d00ce077a963cf110b2a3e3a962c1e50bb54b0e2b89044a5830e7c3fbc5a70fed4afe016860d0862141c20092bda48a196295dc37b06294ae60f58c6ea56f05d40d452b58ad23e12358cee70d623d6a959c6f30d623b9a958c74d0e321c6c31f880e811b062c0468e9aa55f1a843a752ad90d23eaa8e7c5af10d2473a955c61f0e314aa617987e50ee64492953c3af052548de1ca9236a37f46fc28d8f0d092a15847f552a58c461052896c67922593b4e237842f07fd176e2b585da8dab3b4c36a52a3894e4a7a950c13701b94a7e5ad8b8d0eca2e4a947d28d251d01a6035823900d2151a899d133042d4a7600a800d01414a6e6c7823d1ae5438e00a800d0139433e86790e305760a9465852998d82081219ac61b066a00e410b51538062454c04052978c22085a94ac33925094a4e11f8216800f08a4003828ca16342c485784529f3707a484544ed89da3e6a948c1ef1e6d49060f88f36a05f207475981b124813f7e2d68ef7232e056c1f98fdf038914ce2728532834f069c81781a49feb4a447fa84f6883f107c22b52918ada15a427b446988d2130a947cb6917421d945d3528da51a2dac3b08b64a51b1d8c3b38ba2a3134624417528b82a60702944c207041209e28a9d15303fd4a1e55d8ab70ec22af2942cecd0ea644ac2f18204a507183c218808522020ffa940c625043d49fe28184fd02e93ec63a38fb08d8b1b14188527d837206140e950f38c1618dc2198656a097183c1008e4187fe20043e84cb79e9e058c41787b5038910e68798cb6832b156c2928195087138f62a885ab0e1a412c91a468d8d1a0a4a6f1ce3d1bc60c947204e3d86320c6c6f74bdd860e38f25edcbdb17ba1682879d27d21e60aa41558ce8a1e749f466c82b521e549f615b82b9055a334a65bd27d196e32cc15d90f2996f0ac465b527d9bb632f41578deaa4f735ac68785071ac1275e1eb89d713c949e60ae80a6a4ef20747598ffca4eb16dc3948748a4e7054c0b6524389b2490a938c52109521e72299c0f50a6607a42c5858f097a150c0ef526f801e00341bd82930bf60c52936c02b0c1611d4935c43107fd49a60b183a31929499e2db86df1e2d43660db90d8a35b057c05350c18372075a85ac18d0dee46b27fbc81d1d663fda82bc2ef20ad219e370856310cd14ce0f4853290cb15b44324b978a962e5a831c54d20c5235609088d49f8f16dc7e34fb98b563ee2821c4fd218140fe2db90428af7133c2bd503d8a9a40f2414c54d105140662a6903e8a3b06e407284d12032147485a52658dbe3c2a931c5630dbe3c9a43fc52f10fd49864ca911d8eca26b23a8c6b90d6630fc3a8482589a2498488e44b381ca2094259526189a2495292fc1611ffd3eee00284251f7532de1598cb6a4bb1bd438f525ba00e0a0a92cc62509051ce61198280881b15542068ec68e6f1cdc39c900708b61bd438e497b92f601dc55552578a061404189522da45a2d52787c5631e1d495640e8eb301ca3e960ec81d70a4a3e9282dc4ff20b5494e176811aa4a306348b4524f81ee137c926c463097d480e23192030985492e1768ac8a4931344598524780da06a2922c80110a93fde0728ff70a4a12d2813c46309b6409a921c077023942d63de8eb31046210c85a84b0a483)) (q (ReplayFast.packedGroup 6 0x28dc0af85ab06c2038c4c4891b122e030c5918f050f5e1ec41b18f1b10561e6459d81990a1646a40bd817f0c322cdc26c906b07be045a061c3d700e628dc02d89e3018a2ccc0af83611312030c59b81fd09ae492459780f901f6118c8d38503178e2ea402091b8818713148d48ef480e728dc02d89e3018a2ccc0af836101c626240398b370186431c5948af1073e28dc564924b018e04747ab81c4818701cc59b898900b6278c03b8b2d0ace3dec4c486cd00b6278c03a8a9b00ee2cb41b18881167501ce02d89e3018a2ccc2a88a3702be0d8407189891236245c82a9001109618643cd85190186046441f807300ee01bc0d981b520d1146651b805b13c626240628b3320aa21143d6815f037703240e2838f0eed03161b080e3037603f4062419589b2135c83040c580b6278c59b85570d9a28dc4c4891b122e2cc492492e31d2e210c423884b103a1ff478d879b0a32056c2a18b2f1e1616d45968077128e106c7b19243023206640ca8461096a097c30686350caa03140bd817f20b1150e02d89e3146e3a5c425879b108a2054421881d0192117c2a191f3234204641f98419165a01b42b084528a33016c4f18a3724923a5c4238f1b0ffa211440a8843103a2cc42ab86cd1dd22cbc2a191a107e62cb42b085189dd31b3402d89e31e1616d47878b2d167601dc0ca41bb8abe06ec7748f7b88762ca20ddc6cd232e3bdc0ad83f306c228dc4c481bb038a1cdc07e8b30887707ac79543618d9a262421d83611ef62cec02d89e31fbe2c8c1d8836316513f7e8cb8ef7009e16bc2af8a3723462ca41ca8763167a49d42e984892082131459784e101923f7c59851a383d63eb27bdc989078e2c8c8cb8ef7009e0fcc2d7855f1ef61cdc59890d50ba63e4c38c4f7b946e06dc8cb8ef702b616bc48c891d1e7a2cbc8d4920109121d2440786f51ef53ba68d18a368f8f016c4f18419083a2cb42ad8ee88e6f1ec440c87af0ffa016c4f18a370a862cbc7858b2d0ab601dc26787c68a8716b406491f686c310ec2d9843b1666431c59486cd1312150c59d856900b6278c2a88a3702be172448c891d0ba613141b0871b0e322a6c29b86f10ca219a43329007165a01dc6408b2f09ba11945988f63101a1eb47bb8b23037e1cdc2d051a3873e2bc22a1c5431665431e0f585b31d463bd659d85438d9e2bc221dc989166e10ec59990c713122cdc0de8543164628dc02d89e302be169c2ab85cd108e3c6c422865d165207f48d281790a8a0d8c1b08b3b1dea2a6a863c1bd1666150c3584fc78e1a2cea2a1ca3700b6278c0af8557036e030c41f443b966e26240de8a3700b6278c2d385570b9a211c78d87fd0d9a150c59490c7164616dc33e8b2f1e162cb403b81951f8e2cea0cac43b02b6066438781948cfb28dc02d89e30b4e155c2e688450f5a06dc79e815b077e200c33e50c78a860ec45945061965e3c2c59650238b6e16827b5cb3d0ec2499c59d4543966e26240de8a3700b6278c2d385570b9a211c3fe88450f5a150c743cb2307964c022a1c6cd146e016c4f181b7072a3c14289815b165e3c2c78785b5165a46cc59d405b81da016c59e85430eca1d8c9818b368a8703b402d8b3d1d0e07942a14e8781da28dc743898915e20e7c1eb805b167a246448e8a6f03f606c42b585b30ec6174c59d84c51e8a2ccc2d581630b1a1eac3d78eb324aa20ac0ea8b310a3e4354270850b165e0fd45964f458ad616cc2e986df21ee200c0b58f610e321bd47c986230912408a743c0ed00b62cf47438ee10a853be6759903a9dc307bc6374e8781da016c97f8b3c8bb716e490145438eca2cda0dec1bd09b22cb221ac1ef0bb503b65949309011b03b4594805b167a02343d68543086a0ebc5914435946e169c7438ac9073607240ad88031666058c57842eb85d63daa0ddc989146e030e0638ac8811b28dc2d387b9108a023453781bb131220f459681bd018617320dec4d724923a0c59741bb80b62cf451b85a7108a1d8459d8571011a29bc3dc81ed0186173426284351e6a06ac596809509a613345978b3108c612fc25e85410c8e445438d86dd0cdd030e51b851f20750236422805b167a246448e818903c6077c0dd81bd011a26242a185712345023651b85a71232247441e80c3165a2cec2b78ee10356023402080269d0f28dc0d881b714de1ac61d88b2281db28dc59480ed1312038c2d3805b167a246448e86b1164606dc1dd8a6f0ec22cec0eb85710f723acc3d68843107a2cb47438b3320aa135c92492fb165d3a1e7a286df0f9e3a1c91c484f80860692358c3af165119f62a18b3c8aa7056c79e40ed80b62cf407685438ec22cea076c0ed01c6150c0798a6e8a8707b451b85a70a86173482a855316662cb436f8f491e69150e51b81b110863acc0eb40ed898a03b459684cd01ee2cc221aca3702f23d2436686df15e231c459940ed83da246448e856f012e3cd40d28543030e114c02780ec81874bdc02dc3d30d622cdc02d884f1311016e3588b370ad6016c26292d080b728dc9858b2907922c8c1ca8a6f0d622cdc2b581b100b621d459785ad0192072c81a87ab16623acc35d81d701c6418425f405b946e4c2c59483c916460e5453786b1166e06c43aa891b122e10d406280c70192030c59784e709ba2cb4598841b01ca495486087ab0f721ef43f88823096a) (ReplayFast.packedGroup 6 0x1448c891d20c610bc5978e970b72137c231884501e2126c3d680c101aa034c0e3911f004e06dc5378503234e2c8a062c5c5146e169c02d89e30aae142c1f98005123224740be8a6f01ea03145969063165e16e426f8463097e12f4078849b0932191c29a80d501a61a8c4078f230b410316002805b13c605f453780f502f2155c2718e810842077c0f38b290eca2cf43ae92c70ada1672057c05b13c6031459480af02fa053e1dd8a6e815f02bc596882b172e28dc2d3805b13c6155c28583f30d9a06640368fc700b6278c43b8a9b06ba2bc2062d301015e2cb44158b970d9a1c340628b3a815f28dc2d3805b13c620ac5cb86cd20c613345978e970b7221143d680af0b02072456483a107362ca478b8b22815f016c4f18a37099a3a5c42287ad1086207420d85a70aae20ac28583f7172e186427c85bb095e251c0bf80af080a06cc0bd814f03921e7c3bf86c106da1d6433d87070c721c9c37740af815202bc061440589f228dc2d385bb000a040402d89e31236245c3b8878f080a150c2f386bf0849150e2d385bb0cf610963cf81b101cd10162ab85bb0c72039c0be877e82ff01540bf8198837b209c40e8ea4812707cc75140059312024c26280051eba2cdc0de84d909ae49245968b2f08c6107420285610b6a114c24d88692055001604989891666109459b84d7165e49242318a3700b6278c0028c7d14de057c2a18b23234e05c41d881fd178d150e02d89e30aa2001451b85ab02be143441787b50a3306dc97a442580b6278c2a88005146e16ac0af850d105e1ed44c48c7d14de024c26291a9084a2cec59487631eee2cf41e58b2288d716ac91a44258b66024c26285188127016c4f18093032b2ca41ac8af08127065451b805b13c626240498b23036e10942d8846b0a862cc473d8519165a01dc2a981eb0ba229bc0be89d10af63f9c37386510e121c7c59d4553946e06dc002805b13c63eb459992ef1091150e2d884dd0a3300144c4805b13c628dc7ae85d9166607ac63e8a6e884b28dc0498b23036e0654002805b13c6262459780fb166610943d58eb323463de45374425946e16b402d89e3036b3cfc57840fb82be15447dc40938126065451b805b13c60ec4537817d08d6109407d87bb1e3606d2212c98900b6278c03b842488d7016c4f1855b084b39ec59640fb832a28dc4c4805b13c6001463e8b330b5e157c0d8817d13a2074c59880e309ba3a0c7dd8ea0812728dc4c4805b13c60ec453781b102fa2cbc0498b2d0ab601dc07d87a8823b03242d7855f0a261ebc78d819902b6473c8f58c3a81270ec45378989165e28dc02d89e3000a31f459981950b5e157c049811d23c62cc208ec0c9205e1e4c4e94093876229bc21280fb00b6278c4c48075153601b45978a37000a31f45998195023a03240d88f3d0f5640bc59884e108d647bc20e809301b2144464c4425931228dc59780c900b6278c0d8817d01c6074c3dc87bd0f5a1e6479e81970231065651b805b13c62cdc2d38195084a2bc474686b0884b2ca41b0caf100b60d644f14195832a2cbc02d89e3146e2cdc74b88471e36210c7598557131229bc0be81b113a2074c59880e31d062cb403b81b580e606620cac05b13c628dc59b8e97108a1eb44c480c9032a01cc88f4195800a016c4f18a37166e169c2ab8e97108a197491a8b330f5a26245378195164606dc33e8513072a2ca20cac05b13c628dc59b85a70aae3a5c4228989019220543d680fb15ba0714349838f1fda28dc02d89e3166e3a5c42285570b4e001432e92350b6e2cca07dc05b13c628dc039c15d15e1001651b805b13c62624366807314de05f40d880fb000a01dc5968195166e169c74b8843108a3acc3d681d30206030c0e38b3302b615842db8f0c832b262402d89e3000a01dc596806d01f601cc53786cd261a28dc0d8805b13c6032408e8b3302be154442080c307e61eac8f7902f1661047651b80c90b5a06c402d89e302fa465c77b83f302b63f5479e87b90f621cdc0e988191662038c23b845d1cfd001607d8a3700e629bc0d8805b13c605f43668989023a2ccc0028b2f0b5a03240ca91971dee0fcc0ad8fd51e7a1ee440687a70f621cdc0e9819910322cc4071855b08ee1f1c596845d1cf9065651b80fb00e629bc0d8805b13c62cdc74b8e9f108500164c4807314de03ec08e8b3300b6278c0be86cd146e3c2c596855b000a06640ad8ef71dd22cdc3fe909e800b26240398a6f01f6047459986cd1e1628dc0d8805b13c605f43d28f1b1d66211c4e881d31d2e2cc40718b371d42137477b84251f96001208eca370362016c4f1817d0b56057c2a881990f4a1e9c78d8eb30f5a197442389d101863cf42858e971662030459783f3166e118c07ec5b109ba126a07dca3700e629bc0d8805b13c605f4366898901f603f4599815f0aa206643d287a71d661eb40e98107018503f64c486cd098a06547ae8b3681f728dc0d8805b13c605f403b811102162cb40e987b90f5a030c59981951e162cdc59785531ded030e2d5815f038d01ce4c4805b13c601cc061806d00ee01d454d8b2d098a03ec7ce8b3681f72cb42629249083a03e459d87670ec22ca41df8b3c81f319a497640c380e613141b0898901862ca407c8b370b6607ac2ec40f981fa4922062c56d1eb5030e03984c500b6278c0628b330aa2)))) (q (q (q (ReplayFast.packedGroup 6 0xcbc4ed440d82ca356434984250842012410d81651ab21a4c2128421009215546c586130eba314411d840d090618943188d871b0610c4200880710b21c3c32d4401806210c4200926b0a0a11b40ba801d082d10360b28d590d26109421080490eba3144689877d1b063b5c910849308191df6016823b02ca35643498425084201243cd88090f0e065c3be84311b0e1e9e312904e8f3700b40b28d590d26109421080490aaa362c3098eeb08623b7c6c3475d82ca3564349804322b2361c305875d084a10842aa8d8b0f3608ec1338d6d0c6e1c3c32a88531d9a448c67b87a5824240aa3cdc04304351d760b290c51ab11d6604f801501ad1c9e0978707807e4a7406b46b188da0ffa287c73d0e8a399406b41658d26185c15082ad1afa0ae4651850f18a21c1c0b2812f007e2f5c3ac86ef01ba035c35884931cca1cbc78046b185420ae465182ad1afa143c628812f01ba00fc06b84670d260dfe2dc849882cb1c9c01c812f007e2f5c3ac86ef041e1e6c3ae80dd01ae11b4245848d003a399435885070f1205941bf8d7e8f3704bc01f8bd70eb21bbc06e80d7091a1cf47324707855a0a846be82b91946143c628812f007e2f5c34987590dde037406b801d02ea05b42da85651cca1c1c245873d1e111c1e15082b91946143c628803f055a35f4097869301ae03742da902b19ee119c30b849925d2144494e875d047609dc13587071ada1e5638787378c6e1b4e02c92ea8a1f0a8415c8ca3055a35f430b8693041e01b401786d30d62095c39b8d13008e1e6c6c28ed3085e201c3ca87cb01ba035c10b801d08ce0cb40ba84990a1e362a3cdc047026e037406b846d091a00740ba816d0a0a159420181ab1e12201c0c687cb21fa085c18d8d7e8f2b0404092813719ee361402a91031da51b4e34982570f2a1b4c0cb87268da71a4c15082b91946095c3ca804b005e01b430b87a7042e1f0c3e488730da61e946c546d38ea6064c0b8816d0a0a052c0aa8d7f0d821b4c94c479585420ae4651804b005e01b41568d7d0c2e1a4c39b8d130f361e9c10b87cb0f0a1e5403e47a78f4a0cb43ae47a5809614448b7817502e2061c74d479b8202012c06e902b091633dc0858d848f2b015467b8221816608823bec083010a0154080902b19ed1cde0cb832b02b601b40d289de8d631cdc6b045538fa641dc3178555209e08ec014805100861df421286b1259209943ca8d891a3e36cc2a98db9238e35e410180ab07d618dc02b80830f023b343b4912b029a0cdc1448d9e8f2b0a9c6898d831b0e35b4218926d032e015c3c7c8090f0e020a3bec23b191610846568ca9186e4b24132861519563284218863700ae065c04187871072195a2a4c549194e328c1528cac8eef35646b382a51abd1d766c582a11b791d665ea82a117bd1cde6d982a11b051c9e8648d128e130b3477347079b0e0a846dc46ef8dde0adc91546ef9b120a746d446bf8c6e4baa358cc5d054e314233ec043231d19ee1f083028ca7268406689708c7318e46ac82b51b0118e6151829f1abd179e32c90950105146683b84830c1218ac28c45e5a232196228cd2c90056013428c821b047609942e882a71b7236cc2a98d790c6e015c32c885510b220043c283ff019602022e8cd891b0e360c6b6926d086218dc95e44b5896a031c0658a508aa736e42188db28a3314642a9459d9b0e0a8c6d345538906189431585528a330a9c6c584830c4a14622a9cdbd0e1e36e22a4c5491b120a8c6d4454985760a9c6c045438e1a1c446dd45198e1e361a25ac9a3019a25ca257c4af19460a5464f44af85560a646ac41b581ba126c6be8ca50546363c3a38ca5053e356c1518d8f0e8618ac2418d1520e236640da80511b22141c4d380c70196293224dc42501ba10821bfc37f0d920c52212c42505660a9c6be44259b120a646cb4421994a32b414d8ca2880b025473b42ed81ca06c406382ed02361e4c3ca92770f5a48221fbc81f0f723e921b6c56d1fad0d862b686f7208906f60de9062836b014485541b38b564bca0cac41b08be4874745417f860202540a0417b830a1bb496d414f8836133c25a40c587d618641ff87ff100a21cc36885e50d821df43b440af82be142a039c5b709fa200c36f90f70e92013c186904080b7016c4f18a3700e6001451b80af166e16cc1b08b2903e6024c2768f2b1f5a17648438b3b165a152459984c509ca2cbc2d58b3120c60fd422f841b104e20b47bf881d0ce6206432984b1242a3a2c54d80e300da03041808140815f031459480af16661d9459e8767167603c636f85631eb503160578b3300b6278c07887ab1d6603145918f97029d03c651b85a700b6278c0bd80af166603161d98f6a815f016c4f18557146e169c05787a71e361eb432e8847172e142c74b86cd018a29bc88f91fd08e22ca49788b2f21362c8a062c0af0f4e1eb40788b290d6228dc2d380af0f4e1eb428c40af80b6278c51b85a7015e1ebc062817d14de03c459483b102f706d459140f1946e169c7828e86818b016c4f180af0aae066403680c514de0eec0ca40c580b6278c51b88471d2e13143d787bb000a06c488f81d323fa03040718b2905fe050a057c05b13c6155c51b85a7000a20ac5cb850b07e602bc59880c5033201b40788b2d083a138c229856d1f8d03c651b85a700b6278c2ab850b07e6) (ReplayFast.packedGroup 6 0x195c88c8eb48077012c06e83ab01ae124c3978e6480130194036803b0a921004153829b02ca06d46ad8c9f1aca002468781a5032e01fc6ab826d058e33cc0588d63026e19ea058c055006218542178ed302164b5a03fcd0f032e0a9c64f829b1ab600c430a83f307d6015c125807f1ac610bc3c78ed280ff343c0cb8bd317a204dc03f8d5d016235ac93d83fd065e2772058c0dd0902123439e850f0b42003c1be82bc80ff092c0a6831d0406015c19c82250fa221343b68287061100260b281b508020a9c64f829b1ab601942a48047044233cc02a800917a600c430a83f3067a064c0ba85050aca02c440487870b6e3c2439e9043020204dc03f842f1ac502c601886151da61ac42014009806218541f58203003a052c06b8125026e33cc6b180b100aa0024769433d808e00c41f5820302e23c4c0b6850508da00740a5840301ae20240928cf3016240b20dac065006200ec2a4861508020a9c14d81b51b2a32ac02485551b760cf424185ed0fd208ec1328d7706fe367418f83390aa605c4789816d0a0a11b40a58403250a1ffa2a9cd771b3a0ce46dd831f00da0fcc665914d15d210bc6db813701ba035c246801d081a05d21bfc37323a10cf602485551b7601b41f98d1d034a065c19785070a860cf20dac401054e1a4c3d392c90841019601d8401054e0a6c03281b518a630dc8c18c5a836b45648628d9480cb0594626816500763594200829b1ab60a9c64f8065089a00fc09783f30d26037406b80b906fd019613b8726807715241f98401054e0a6c0b2803b085610c421681b50aa62f445e98d5b193e31346b18065008e037406b848d002a007404f81a10a1e42fa2a9c04d20ee154c6528c531b2604c406e80d7091a005400e809f02ea06847844553a0ee01348628c3718b2019424dc0dd01ae123400e817502da10362b28f08836b00ec2188401053605940da8d0f188e431468a41b582ca100415381b5193e00ec2188c4d007e10b414d8d5b00ca2f4c5e8854907e6143c6ad8c9f00ca19446b5927b081906d601d842d086218541f98401054e0a6c3498553036a141c2e88ca518a6364c098870f065e126c23686d50f1117460da8651218a30dc032840d8e1e0cbc1fe8719162d0ff628d85b501b90cf64f08ed113b906d66cc90c518bd0196097813718b100ee20082a70536059401d80651ab61fa46524065807601943f484010076019430a82a70d26154c10d90c5195e013461b8c8b0c621ffc7668201058a3282032c16500ca0b146ab406582ca0194626824f0ba101960b28401054e327c09782a7193e00fc31b824d0f523ad48158cf28077185420082a702ca08ec0328029006200ec0da88050c6e0cf464f8c4d1a1e04bc06e80d7205611b400e8cf31d6a1f4440083fd0a0a05d219ec1b5100a18dc11d8615054e0a6c13885550eba317c75a870f0bc906d611d8615054e0a6c6ad8c530aaa099c3be8d991ade1c3c31b85e51d69019620082a7053605940da85e30c6e01946ad8ca51ade0124133855518a63664206832f063e413c68a8d8d0bda055472f833d02ea05b42b281aa80cb06d431b85e308020a9c0b287c7100a01941328ca1009215546bd840d065e0c7c8278d111ae217b40aa8e5f02ea05b42b2902880cb0594200829b054e06d40328637100a0154058823b0c2a080c64f861307fe3b4c358c46d2542358a309c3eb0ffe20243b487870296020c0c981971dde343a032c63700ca205431b82651942184c67a40658c6e178c6ad8ca519f21df46b78207009202cc032875d0aaa3664206832f063e413c68a8d8d0bde055401341b58476185420082a7053605940da86b11ab632943be80490eba15546cc870f257e19643cd8d148d6306d43d2823b0c2a1004153883f04ca201c6508cf50cb20124059812510aa036c40086b0907f05940da87a5102b33cc1638d56836b08ec3d4861508020a9c0b28eb5102a215442c88010f0a0ffc23681b5100a01540408101107e099406e8c9e907f037465041b58476100414d81651ab635bc0da8267020244dc62948158476185432b480784ca328438780490aaa35ea402c7c7189e099462647c784d609c46ab47a98c2a446a3d2c23b0ba21004153829b02ca1d743be8271193e33cc01f812f20551df66ad8ca519f2010c3d2475d989a314c61b8c410c270124110454988020a6c15281650d261ddc6c78549047609c4139826518aa369c6b985d18c6e10c430a911b0401152634981650a921dda206c70f0c2a098c368886f0cb51006309840d02ca356434984010aa6362c10d821d009a010c3128d1318a2332c6c3832f04c6065c4e545498fd21522200c23b0c26360c30a840d085605946ac86930802154c96490c504ca362c6c38c511ada1c3c31b85d10cb24afc65188551a2601243be440182ca35643098d830c2a1034215823b0d26109421080490aaa362c82786251b0e1c3c32d8855100218c4689840118a2026404d849b1e1605c2318c03b1dd5184e0b28f211ab114660a69294881b05946ac840d1e42360a206c69302ca35643ae840d0c6208ec1398d870c1609946b6863718a210c41f985531b16184c387804d0a321964651879b90aa1df640084008c6310340b28d590c624b246c3463182ca35644f5875d18a205946ac8ec91b0610c43e98d8b0c27344c62881a5032e)) (q (ReplayFast.packedGroup 6 0x18c40028a2302962b7c7d687ff0eaf121400241958c622b9c0768763159e1ad40c9837f083610ac38280050b661e242628a230eae25fc2d681f31f5a3dd456f8f7f20c6052c7b28827105a01b4180881d103206523e3c5b325211ad63e389d486ff03b400283f30d6a3eb42d78f5d22e213140ad8805100e1d8c56781f32482121440489af06fe2592404c0050d6a3eb407688070ec62b3c24281f307e645c40ad8f5d098a1564841835f12f9201e3188ae6900b00141f986b522e2056c7ae8fad0c622b9c07680050ec62b3c0f587c7098a106c076855913aa1d5c7f48a628d6b1f1c35a8a228f8f001407687050c621f1c0f887ff9ece2b3a3e3d02100091ad64ea8adf07ea1f1c03b88050d6a1d5c3ff480581da1c143188f668f8f03b438286310f8e13143ff8f670d691ffe7d380048f8f1b9c0764757800a2b54275897e8dcf057c2d585590dce1c447b146e7901a19747aa414b8b56156c7d080ae81db03b40a58ae486f31b7c87b8719088622120a5c379159e00147a989d5079a052a1bcd2b9000903b657280ed14c50c26072817a81db03b41bc83090b7e00142b489d515aa05f42d88e7b21aa174c5688ad9098a13ac2ad841b12fe15f603b80e51fce2084328871f0dce14862bd877f0afa27421bcc309000a15a41bc90d3159e23fc480897f15aa288c7a28e7b21aa06c456f8ad115b21534072817b15921bdc38d8f1115890de6770800481db11b41bc80ed000a0f5c4bf85b31dc213b451189d5067a3da47478ade86f30de40c98101000a31bc1648804896716b40d885bf08be132c72d89d1096614843dc87570f390de600287c70ffe1314270837901d90dfe0d8930f1e790de6080846d15b24954072879314460de41bf480583ea0f5c35a47c78f8e2b423ffd1a900091f1e51180c913aa23fc48081b1000a3d1456f9019158903b60768ace8f7f156c79247a98b6249023d2c4e508691c9e3888ae48c631c9c318479ba15215523c4c0051eba1ad42ec477d8ab601dc7f34751800a2b448fc8ad887bb1bac1ee921e8e4f1d541848ae5079e0d3c02d45298b563a42258c4f90a5111962d680c90362417c73443dd830a15ea1bcc3dd1e990cf61ed83ea86130014184833d042a22fc45e92b2867b289c184c0ed159e00142b485c306f20c24482890315ae16c473d8ad3067a1c6438f86cd0dbe1b7436b85370dea2b845638607101e15340b1839f08ca3e24635433d861200141bc8ad70ad216c42e984eb130203b45678f69098a435456d8e7b15a6240c48286510cca1984407833d0e361d243788e6e867b106c36686df15c22b1c2d5854d02c60e7c2868c6b104e20b44178581103a19cc3da84b11ec6040c0e24309800a03b456783cf06120d0c19e437981da00142b491a91ed213145738215201e3e1436f86dd0dae19443348adf158a23fc4808ad1207a1abc20d8ad882cb06c442440ed800a0f5c63790d305921ad2002c77d000a0de439387511ec21bd437b8f490e32288c2b88ae30eca2b3c0f686131e6a2b14076866f0c462afc87b83a915be143c5664005958a2b8c51183790e4e1d447b086f70b4e05943be8765159e2b7c002926710062b340ad876d873206dc82e8f7082cb0594573850515c6288c1bc87270ea23d8437886f50dee1d9456780050a1e2b341d483b10eda1d2a3a8c16515ce1e241bc86d70dbe1b345118ae30eca2b3c4bf88ff12022b7c562854b02c643647ff8acd09a2135c26c872f07522b6456a8ad10b721d44813478f836213ec3ec81d48f132b8c3be8765159e1e241d48ae306f21b7c3668a2315be2b14566854b21b11e263938ae30eca2b3c0f6878785fe0fa23bec16515cd1db60468a2315be23fc4808a6312fe39bc0c281b115aa135c0bb4769889a13da390c5451cd6026c3908e9c8ebb05f427d87db03311c9e5718727159e05947a842c98b6e13f487b86df10061c643e783ed0c46013c7ed853d0dea1bc49398607101e0b22393c6d320de275236ac72b1dba42121bcc16506f11b4e1da805a82cb18c457188ff0ece2b94379890125660f3c7b081648d633b140ff467b806249aa318c3bd159d184e0f6900a8bcb05b428a45d1a59631922a9c7bf1ff1152601080250382416a287cf71036e0e643fa87b30b19126e2d48828892742ec3e9874a890b07ac531440183e642321fec0e51fee47b21f5c5ab23590dfe511897f15aa2b641bec5ad20690de65728ae30ec22b9a1bbc4c91d2d0c2647c88f706122b1a19ec8fd159623ec184c3c925660eac78142c99d961d22101c4cd20a905964ea814b869a2b2203fc0550862020484a865a80cb0ddc1bc84968077122c7c9400982ca100403f829b1ab61a4c3bb83e102ca1004153807f193e00246b0829b1ab61a4c3bb804b17a62f44110803b075633cc09781370e5e31346b18377029643b431180648297012c24240659aca182c21980651aae1d146b5820310a620dc739814a850f188c7f542038e1e10cc131865a836b18dc12686d282970b246b4407f80121004153829b1e423644654807f1b5e01242aa8db5026e052c68d832f230636c438790c518ae06940cb871913c1052e0248555093501fe1538ca90fd20a9c654829b1b22460c6d8823b04e2099462b8d7500fe43ca092c197005a020a058c1370916037203fc8531d9a0802032c637049e) (ReplayFast.packedGroup 6 0x414c63e417b929a224445c855102be420c1bb406f9126257444885690b860234037894d123e23240d890d3115a203449285510b56057c2d980930a92174c44b8723098a05ec84189231cf62482449c95d1122170c449918107ae02340d988b92352225427588db122225242d692ce912b07d4637489380260094010801b112646e20ebc1b103ad224e4ae88db07da43dc4a9917512212236002880787420bb2046c08d00de2234037892b0b66201a448c08d12b122361e38928911716c40f48ea2910b01bc1e4892a9103056c923408d811a2136037892a811b0f241d789610eca2502037c06f011a2572414c1f31f591b9e0f99086811b023441486e68cdb169c74844518ade0fb41f7845108a6026c33643bf8b8e0efa414c761077a2582373c08d00de25344ac90d31172236c1f68013004a20342d9816f12a638f447681eb0bb23f9426291dd1286057c68d8d1d08621b9a40ac0cb00091ffe70b8e090552372a3e0c1e103123cd22f2c3ed002600942db85e4811b023403785bd928225743b38958811b01bc4a085bd06d625740468363117116f6037894109632574254c76312c112168b89077232d02362e385b30e523d4c2a4406f80de22044b040878ffe0c7c6a4406f810e2504046806f11da063e1e6805a811b02341a3891080df0234037894d076a016c0c788150dda05f40dc87250b7a20a427c85511f2e1ee43dd87c10f3a1dfc44584a90eb5063e376817d03721c94037894d0b7a155c7bc87b90f822054445875b24e212c40d9408d9172063c04681e3090a45f23bbd0f702e90236476808d00de1ddc0c28959109a06ca440c3bd031d21de002886fa31a433a434c53d0e35212e6f183291bbd063e0438940811b212c2b8806f010e2534010801b011a226c4899181031e238c07f81fb178102360378959010e0ed4046485fa02a40ea425c84b0365213642f817690971414043894103da004c012884b02ea0692425c0871282141442585f70bde025478e484b83da004c012911502ea407240ac81511ae16ac41448158b4e168c40a4777837206dc45d45cf8b3e1d22037c0871282434c2b4808700de250440685cf0876239a2e7c94d00de021c4a087771096117c2368013101a00940b785c306d616f401084f90b5231bc0f581f31176036444981b702be132c0648f3d19321eac2e7879f0e461522425c5690876229a3bbc06f010e25043bb85b11d4607ac47647778ad210ec472439183d231ba037c087129a01bc4a08c6f0b660fb487b81b903a2170c1b581f30a921c8c1c88777102a269c2d6817a8eef117c0dc85bd11a61ee47cb439188be06e42de88b3111a234c3dc920682f705f48f2406f810e0fb487b8c6f235201bc0bd84eb111a269c44885ab259e22520bdc93303e62272037d1a9098a16cc1f690f7037207442e1870506d625342de8013004a008400d817b115e25140be84f90aa227442a488cf0f721eec39185ab18fa057c3d6865d1e363cfc3ce80af21060664230803100dd05ee0dc88b902fa27443dd8f1b06ee06cc3df815f11b5021e1f68087109a23b40dc884b02f621a445590f70eee22cc0bc88a919060e443dc87ad0b1a2292434c17b1096170c8c0805a82f72534043884d11da212c45c85c303720dac43785b30a921ca443480e5129206cc4b083770a9a05ea437c8db03663b841ca85ab206a228a425c84b12b121364258087117221344ac486991463c7c4a4440583c21012426c1e518dd212e42588ed109a06e43b2885f036605dc0bc919f12c1217e4a684c5099a13444a191871145213604388b890971d941e98960840706248cf4087810e0d648bc890a83670fb487b8952810f25340d9884b108e0cdc0c7856d010e3ddc3d6884512b2080c4a1408791ae1d9404388dc909715a40c78847869a016a1bbce7b128506ce1bb83ed21ee254c0d988da86ef253442383ed11de1ca487b85c711ce0dac45d85491eee16cc2dc87ad11d223944228376908f23b40c98847101a236c19e8952908f1d9446b833d105120fe1f690f712a920a61f690f7129d20561f68013004a008400d90f71189021e00980250042006c1e88086901b0fb4009802502da45c23bbc6f70eed201e3978806901301dc61e48078b9206fc82d480587521cbc1f680130c0200942f7874d02da45c437243bf877e1ca42a447ff9a920c748c847778b8615a47104485a2f2004c24246ef8dde1dda0c7c6f70b92063c71047db8362169c1f4838f20be3de23c4c9ad151a03945c9477d873648123abc58f21411d460be877c8e4f04d406e40c582260be2037c06f018916762ce8caa8d6b041461b4631836e156c1fa80c902be2102242c02502e910de63082471b8110160c4840486ff208c75241df9e361efa0a5c729244903ce409847a81db062407981de800b00142d9814b01da201c3b18acf21a61d4456889d51cf63f942768ad512fe288c3ab817d0965052e07687050c623d9c00285b30d6a064c1bf8acf0f1207cc242814b15b21ad40be800509ba2b54511897f158a06c40ae8f3d0fb61efa1bfc00506fe16cc0028f3713a90dfe00285b3000a176407684c5000a3eb40a5870514462b7c56c815f09ca13744bf8ad500ee1c9c640419580ee15640be87111fcd052e20d80ed0ab20dfc35a8195099e01dc21b880b1d66207442f80ed0e0a))) (q (q (ReplayFast.packedGroup 6 0x13f40424211886223da01cca2f006b057c58a4029807230140148bff0552094401a87c50fc60842109c50109fe187c824421197fe3afc602403580522ffc1288039180a0aa41128211042600d430b8c0e806b13f401e803518121e845da42b58b2e16243a740298052089e1628bfa810b10ac21884331812407c605404580aa0424040404188622aaa01cc22500522fec27e85370a5601045e48045175600e45ea822717fe09440428c0d056a304c38e870f162e057c51842b597aa089c5ff8743181e0ab4002408589fa09bc548815f142d00e60228bab00822f2401c822500522fec28084fd010a46bc1138bff04a20ad413790f5227e2a4460483370c3a141c10b8c130f9218843f685e30dc90ad60208085235e089c5ff8251179200e41128c0d252e1f243f68bff181a1c441ef8368844f01145d5802917f604e41f3822684d7303429b852b18261c743878a96844f09ac1814085844a277a022c041179208940148bfb09fa14e4295806d04ae065c0d489cb13ba011460983350a0e1f2c6048785044e09b45ff8085176a0aac4e7408589fa012c952803b0856302c08a8084844f304c29b852b181a1c7438789e0808b089429580410a7201b40d48bc9032e095c4e5803900522fec1078743181e48a43e58785008a2ed41138bc300aa020c03e810b0212302c5ff826d016230342188c08844f01b410485970b2a0b8434882c70a0213fc27e828324b6242a020c4fd0a0608140ba804f044e1d0c0208c12844f30241128bb50b2a1624607849f05722b02020c22509fa05c40c9850302ea01045d58257009e302430e8205176a00d410b87c90fda21cc386836706460cdc4be4225864a0cac1968c051792304c102804517690816023927e808b1d0c00282b9181d00a61118029064a0c6c4bf88bd180a0dcc6014029847e13f401487cb0f0a011430e86170c3618446048c0f182630343d090f5176a2eac01a805711d2020403e842b032e45bc5e44045808a0b2c11f8205176a089419c8c03041a01144b28501066e140c18b8373180a088c1078bff04f20aa454740458052089419c8c030a020cdc281831706e630141b587c90ff201145ff83d905520e92022c23f00520114604803d178644cc1668c10844b00a43e18ecd047e089c112863b00b230441718bc2840b08fc01487c31d9a1d4c2088205056a25345e481c307b60e9a4a6c04124fd25160e18a28840b30141028bd48bc71c141b3420589222f244808c030672053410285e3044d2406280850306e60c52248c4fd0a0601044a7441180520114604803d0f961e1411f84fd1756015c474894500fa2f240c98170808b1f2c3c2894d176a01143e68839047e13f42088901175643d42228c0d203618dc2488c12920300d411f84fd0a06015c474894500fa2f240c9816e91d3040c4804045847e01140278bab1792015c0cb894511d224060878bc305962ffa208c94d176a00d411f8c0b082201140278bab1792015c08889448823302c5da87cd10721f2c3c2859509fa16244808c0d0c6e195c21590170821240627e90f5254a2eac2158057120125363e688390f961e1411f84fd0096255460690f5254a2eac215802f00ae020c44e8193129a2f224aac4fd009618dc32b865508561c3c80d8c12805300a411f84fd0c3a185c30d8c09181e304c3d08bb5222e0ad43a18c0480534a4c014802f00722eac5e4895517a925fe18d897da4ae300a4b2c03f09fe140c059920c92ab13f4281894f833e05ba4a6c4fd0a0648424a3c52b23812516120802f0656065c8aa9292925718ec89289298fae1ab2492c29719d1248e14d8483191d0aee49182bb19860a9466942bb85760a9c702492399b238341518e309243248415582b30532373a490c91f197a0a54666491f85360ab4658491d85560acc5f9491b865a4b8248cc90506e6021a48bc54d1e612416482907d1a560cb46a9491382f607ea485c6210dc9241683e8325065234ba481c67f225e3aa414643898712462a480c111010123fe66d8cd4895f12bc96948fd8d5e403a47dc19f185e3f2a47cc5ab259d23de018904a91df00c494148e9805644d21dfc3b3077d05fe0f6817e815f154405748e78c2a3b4a191c323226122f628188bc91cb0a6c896446b8aa211aa469d19500dd219e2da886691933df403748c58aca40fa45fc5c5240522f629c919891771f6428948b382b61e3a457c6f50c86445242fc5a710bd22b61d0920491571b348ff48a9807e40aa453c4390009229601f80b70262035a44ec1970105225e30b8e5c912b0ab41598c9e9127224c11f8245049a3762449c89304a209646fb48939b7e097c6e148919a4e323469682b30009221626489a4909b42dc5044813843a086c2f5800d0525203664e831f1925201630b910e89530bcc63f822686ef34547838d8c8317025477e402782ea009c0c5885a82f716cc2ec92d10ad607d2037c84d00de0ddc25483b302f62562254c37700de466c4ac4377909a01bc44283770b661c144a090d310090dde254806e82f71d9c4a0411b8dd60604418408da1a62032037c08d11da22442d9806e812707cc845406f80de224c4a0406f91224904406895311b622444ae8093114616ac448895d248215a42e984c500de2534072817b06ee117c81780c9206a1e4c409811b08f60ac40024377915e) (ReplayFast.packedGroup 6 0xa546b34ac9877629a41de83e3071e2c841f58b1f0ec2248658d8fad1629225649088951ace0aac65649219ab6488c65247cb92421f2a563caef15ea1d845794ac580864564560c5550e312ace2db879b9e421e6a28dc5b70a352aae14c8d3d063e350a54dc2b31c052a5e54b8d3b063a384a54bc32f063e34d2548cd330566323a547ce0f199e0acc71145ed8bda0a641538d408bdb324414d8c9a8907120c2f691d094df26049378ec68f371e6c7844a638b4e49e2526c3a915f11f2e3e58a4d05724b52526ccb30542330a34ac7cd0ef61a52521ccbf0532374251bc1ed134d28c647b829b1a59285e4e78086940f281c50b8bb2944f0ab487c91c294470ab418d8cde942f285c156831b1845285e18d8c14940f281c5fa82b317d1281e18d82b91845278e3958f990d1927865a7876116a127763a191be93b715c43668f2693ab2754195831b1a79275687d8d2693a7007400780d6939f003486149cb816e105a4d7c31f17d5242e14282951215262614c8d24930317ac2f6897f9f320a4a4bec347137525960dc8f8b1ff12556317904e929f09a4744494d87ea134c800494586220c3c2fd801d0525161e2c385930e91242e1958d3312030a846a048f79a7234cc1568d2491df0d7c4dd48e98ae222ee793805a913b348c3a18d1e9127031c65b48898de64be242fc17d0aae217a43ec87d1abe0cac68c487d864a0c9c68748739ac60c6c6cd487183da023c0d247fb917639b23fcc5b520611fb625d84bd0d4e038c444875a8d8f0c4436286c71ec10bae06382ea8117022c0d241bb89ae41540b188450f5a06ea3efc56921a91f2e4908ddb1c1a0a7c66c47c985de26aa212c1b10a9d108621284208f03399420b46a38d46127a3a9c7531c520c6c6ee4753865a0c7c6e9471da00e1c62387d19710fa3bda370c39f0d97058c2c686579d26418a326c29f05462fba311c5e9229d186e5ba83f51729179e2388b6c8bc71b5c365449d8b7212722ccc02b0c9916560048cad1b120a7c6b3457b8ada114a2a9c74f0b72036229ac29b0212239443882f48897281c225854b0aa2282a28cc90523a2212a281c34700b512a63d5851f1df112462bd89d0858f0b1c632445982c605744f84445801a3f22208c29f159d0f662b183d90dc21c5a1edc16114850f6631186211e110c8e19181ac874f169c41e43a582063192163c2c71bf90d9e27681f4867741ec00240ef8c5603ba19acdc900090c8e2a987f485c331b41278e2e858f096c6e042b58a064b7a135c09505fa0a0a132c5711e4d086630b910d043107760ee812b03f508ae2228fbc844f016c4f9822586aa2da20e1cbef04aa30aa0b9c27b11262a3a041c67f225218d43ef87fb0d5500b62cb91f0805300a45f1802d22b200a45f1850109fa14dc2958083182618bc38f86e48107020c604802d17aa12445e485070d9a303427e85370a561c74197870f162d021623a88ee8083491432b402d975600a45f185390a5608945e481a9032e05cc606802d176a012413280850aaa276c1978c12805b05cc5d5802917c608945e481970a5614e40d4802d17fe13f429a810f0082401476a845909d2259a020c02d17fe2eac0878173181a00a45f18041044a2f240cb852b0a7206a412e85351812115c477843108ea276c607832f0e86304a0b9cbab00522f8c1128bc902e62ed40e1826900523a245f141c397f6015c015802d17fe043c12e8041032e01f43c0890118060c7428c417380521e9c5f1404180522f8c27e8503244e301428185010b2e1664020838d06260cdc1d6833b17f605cc5da802d17fe0f645e48327038628b20b9c02d17fe0f64122802917c6428c60782b102e645646068637095105ce0148be3009200b45ff83d909fa140c5d5822702e62f240cb832713b1089e27e85030a7214ac95b40418a02140c18a822704562ed46018c0500522f8c29b853906320d040208bab0086099c10d422b980630140148be30a6e14e4024822b06820c6413582692501089e1138bb500522f8c85182b484d72eac0148be3181a0214583826589fa14d4295845708b2122c802422b805a2ffc602802917c6428c60782b100924564606831907b2097c115826717f618dc19c84a8845700b45ff8c0d04be00a45f191bd04d5089e2808503062a300c602802917c6089c5d580430436099c5fd8339063230144a689451791089e2808503062a300c6028319008301b4602802917c614e42958225179206a4020422589fa140c91340418386065c4d8402d80522f8c02087d3044a2eac0148be3008241dc5e4802d047609941398bfb181a015c31b8083181210c444e87811d9a08ac19b83390512300a041c0291e422f8a020c22500522f8c29b852b1826089c020823b04ca09cc5fd8c0d0e3a183438791cb181a18dc5d580570a6a14ac6048457006210c432c885310b23b343c2822b01060d1c584404180522f8c0268c13175614d429b852b1d92087c6048625181a1c7422b870f04c60102113c22517562f24016802917c613f429c852b032e06a4113823b04ca09cc5fd8c0d00ae18dc306870f257e302476a842b0bcd089e1128bab032e00a45f184fd1d9230242838a04844b00a45f1827113d62f240148be304e213f429b852b0cfa4564764862f181a3024609871d0a0e1c3c559824d044d084e31e8212810b)) (q (ReplayFast.packedGroup 6 0x211a490c3f519c521ee2b6871681eb03d443d4847879e248442389c692430cf402d917513bd21d6275887491630f3c02d4847879e211a37dcb9b06aa2d7c37d876317391bee5af83cf08c7016c1a18b14880f06dc1ca81ca87a3118c81386b30d721bec3038e6f080d0d9e1b38fe486ab29641d783bb06aa2e045a583b5176e1ee43d683d115bd03ce06485ad08be40bc07941198f7a1e6408c47ed874600123a8c3470786016a331d1b509e515f61cc927887a306dc331435588da0f441aa87a917290d56502894b06aa3fbc23683d117360d7c490435586aa252c73d8b7286ab15f41aa81eb150d0d562be835508da0f441d88a848afb15f42318355129616c40f990d5134e14bc75080e3140a05f43978947035e074c3dd8f1b0f7e2f1c52c457d929607ac543894b0b622ad47da84c50ad207cc4d38a050afa2e221aac94b1cf62dcc4a581eb0ea2137423187df21aa14bc1de8a05150e05f41aa88b1169606e439287ec91631ba45cd4355973e0d541da8b348ea3252c0f585b908da0f4455a8fb5098a1d444a88a67068e0ed4536475183e6269c3a88a050ad2156c03b817d0afa294c5a38b8b03621c947cb87b90f763214587457d82fa156c2e0841b0af91d4603781f3134e41443a888b0956b2e6c4a581f3134e07ac5028b89032a2a1a4e2c0e50836133c81b494b88da0f445ca475180de1bcc2b4871f0ca21d444a5905092a3280c0f589c487a329641d6c3d1075a0f4c58c43ad97020eb41e88b190b722b0c1b585c70e5215241d5874d12a24aca1e8c3d1075a0ef455a83bb150d2ad61da8b150732169c02d81851ff20c8c3c787b90e4a056c3d68ab5134e1df40024ab596da2ad25dbc05b1ff22a1a3bec1b70ef90f465e18bb5140a2c641e88bb716290eb652c83ad16952b0e5e08b5e875b0eb45614bc18ece2e6a561c3c916310e861d0839f15852c665e08b9c90fb130c03743ad97022c641d6887d17920ecc5ce4bc98ec22e6a55ac345156928de063800490fb0ec42d385b90e5e0ea478b8ad700b62a1c4a8895321ce001436b86a11cde2c540c281b11cda0e8c78c87b90f1e44543d6815b0cc23a240e5887d018e28da58ccb1916952d8e1e2928e96332f0c5028bb5078a2f045b1835916312f1e0ae8b1497870ed45da40d381a63db25e0c76516bd2ef606381c4976f2d7c5438a59073e298a5daca0500b60d1c58a4bb3818e0e8c0e54195899e065210ad2b3042921c60b58870975715b404f4b0180864372579ca2d13b22bf45808afb15fe057c4a64459a46227621edc45907b626d2578cc3f0e95241e1ab834b120d0abe56690b885530abc57882a9055633b2578cdcd1c690abe6f78ddd055e32fa48dc1b120311ffe27e90a51fa11c0e3ff8703053a2bc2381caf31bcd1b0e3618702812302445d482ad1235024618d831f0121262664689891a4d2ea665a8dd305663782485c90b1b8d2db60f69010967b3cec85e4b3b9be20c7c6e3490b863a242a599c75306360c7c5214b31a0e215543a54b2f8016005406f4b2d80ae18dc84b4795825a0fa2306c60d0f290e36397838c80ff00c403f4b298e560c5a591cee305ed2c5e6348e1d1613486c6f94af5987633ac90d8cc095e71ffc14b8dd695e3385c14a8e2c95db2ba4576829d055235f2576cd5b052e3562574cd5f1b020a546c74ae787de0fc425d806e95cb04d41f44ae3800a0a966e48ae3054a0a5c1588dce854b376c1528dc495c7372483f82b71c710aee15d800495c302dc767868d0e9d2b4605b8ad095bb3c6438f4adb843e00349534ad9806a001256bc3a91fd927a605b92a6922f16a448b49e793d2279a56ac5b70e561b6c3a64ad3803e458a492c925180e0abc5db492585320a5c5de42bb85762b4c56a829912492b565698e1b055e3332569c2b105660a6c6634acd803a003c06f490b91ee242c518ca311a4d2b263a18aca94df0cbc6b54a4d89fa408a455c011004605d20d0c1631e9e3a4c91d4035945e00d40d090d313bd06861dd8a2f034229340db838f1636261453485a7018e072c360c7ab1d663fe436941a1949a28bc01a8a6f07760f8c4ef90d303420bfc3dc87ad0fe206dc392838f163629a42d384fb03960dc40ad80c1050a404436084ae83430e3c1f18a4d077629bc517803513be434c0db8b1b14d23fe43b0805b03aa2c7c28f86f724c631147b088ab1629066e0d0927f033529be1de8b2090db2b2c05b88949093058c2d591891e9d1b462b28ab28d83086c4f58870853f3c6438d403587c200d41428ac90e0a064c52681b707760f8c1d4838f159a05c414f85ab02be21240e48d150f5e20ac057861915a6343c53788131a2e08ec3608ac50da20b4416c8c4710da34446908ecd225d2b4e15582ad19163b3c68f4acd9d8213f42db90f710063c84222928b08fa1a343edcbe10b410a7e53383bd16321c944b283b515d900d61f18ac90fb60a7c25784211e42474c87b80351a26345414c8c8a853f1f6c1f18ac918de064c52681b707760e3c1648171159a057c4248d1319161b3414f87192592343a566ca67162605f401c878e8fb70f8c0048ac903260b240b887db006a347a3edc19315920b240b880c107c631bc1dd874321461e841f087db02be49ec68a82951a251f6e53387db16252b2e0048acd1596365a568c03f01bd2b360048d889597) (ReplayFast.packedGroup 6 0x7120d9c07307ae06cc947443d80e60f661cf8b1e85db0fbc1f8887c836701cc58f83cf152503b639491e70dfe06342b28eb109fa3e3c35786db07b101ce03980ed05da10f40d944139dee465c02785690825118e36f8264887b1b7c13286df0dee15a41eb8ef7232e013c209cfad1eba1c5c0fa84eb1f250e86117827e836703b417680670742016c0d98f450686243a1d0c2c905d90d5e04c886a85db03b42b4807300ce46a426282ed0dee104c77089a7150e06c458a839f079e2e741e08b4b0e4a10f45c490d51702144c3d583570fde0e8221ecb9d16961c9407283f70fe20d5c1d0c36f03c22ac2176c0ed00e6019c21e8ee1134e2a1c02d83a1235213142b48465170243545c482ed15bd10f60338413940a0d6458a40ed80ce03b493183d7172a0f3c58c40ed80ce01cc231880302b603c4076876500b62a349608b2081db03b402d43ad86e63c1a1a5c71b0e321bd433741e1860a4942039c06700e607847a982c883c33d4c1e68bb482a307947d6407380ce01cc3b280ed02a22e5436f88e882a30b245898359140503b61a18b1a80e701cc03383c701da1b7c07882c902a223a42d3880302b644745a88f050f561ec43d687ef1032211441e90f707e62c845bd81ad24ca15fc2738b8682a303b40788ba281db0f5c1e98b19173101ce1c8807281d707a47d6407380e6019c07681510eca0d2c87b83ed0b9228240c4840503c203ac41f83ac86971d94164840506950f6654288c4875b216c48388f082a3019c03980ed03260b22076c765172901ce1c883ad00ce0f5c1e9815107b216dc36f807305920784076859f1edd0f661eb8b1882a317245cc86df02a2101413286e082a3200c87b804f0dbe16dc2b184fd141a2c74853834702a22ce437b871707b210f420940738dbe16dc27e85c9037e1cbc03987491d96102241fd0b52302216a25ec4bd00dd0eb6033888b08da17241eb83d3075a219c2da86df24ca20fc0398a850b3e22b40f080ec915b1cb440186df0ac613f48538fdb02a2203c78c90750e2d01ce2e481bf0e5e01ca292cf0b0cdd0eb61d68b988a3f16ac29241d5819240620c7c39506f9019e0ea8067031e16ac456894b0ad63d4c968881d098a2d3c54589ab072a2c7c0b1858d0f561ebc75992551056147c64148ad80ce16cc948894a83ab019c0c785ab0b6622ec0b1839f129615ac1e3929125a22a2c4d584c5036216343d587af1d66495441581d50a3f2e4428f90d509c2142c4568b84929722ec0c78359141d22ee0c78b1e80cf019c0c78788915b0fd45bc481d836206dc539478987ae4a3a370c34b15320d5c5774657819a267a273c0c91ccd12a626a807921ad0dfe32b81c486cf16e4812418f80ce16ac27c881d0ad246a40c78f531dc21e242df836700b606341328f730d9a0f041bf86e1073e12a453889db036e1c9486c87ab0a9a1e7c53e84e709c229fc22f8a828dc319442628a6915f20e544a5815b035201b42268b070a9a126c58584dd162249544058f6286cf29b41a185ab14d206f64568004831f31bc2d9856907ae294c0c781f506ce21d455a805b15860e7c1e081bd036222ec4fb86e113f906f65388a7d037a29fa561c9df067a29a255acab522ea0d344e3418f831e0d341a189de8f132a3459081b1073e45d42c6805b0f56099475986cd10a2147c2a681d316f613843c44ab5869a277a529c16302be277a40ec06714a62ad4561876515122c6c1cf881c95872e8c5468b210a9606c41cf91750b9a214255acab50eca2c6c1a1818e956b294c5d18b210a960f1c5a890d90d9a0994549c34300b5294e5298a1106b22c82529c76514120d6458d49db8b5629c453481631e0922ee2d580a6908f1b3445d481da2ea173425447c989ba3ea22e6c9db00b514966339062883b1bb42df8e6d030a3aba033c3cf14a62ad40338847083a3d4c545441d80ce0f4c5618a53073e2a4c0b1841d0e520f5c5458b4f0f92252c3668a84883b2a4c03383d314a60e7c56181630a961ca442385ab07ae2a2c5a7917509f6436402d87ab0f5e1eb43c786cd23ce207441588450a4a2a14353850b0b9a2e147fd83f3098a134c5c88b79083a4612561ca5300ce0f4c1eb8a8b16c62ad68ba805a9527019c5d04a858b723dba529c067163d22b60d88e6d0fb222b24a8c54d24151f264d58b4f170a06dc1ca84d70192432a34bc83b0d2d1f063e48aba8f4b34646d185071b5903ce26580f28ebf0f7c6c741bd836e1b82033c8470f8206f403381b10de61ca43af83c9079e1aec02d917515f22c441ca837d138a2c2c73d8b0680cf019c47688eb042906f603386f30e521d7c35381bd00b609943668ee106ff25dc4c2839f095106f65368f1f03de1e9484581bd1cda45d43de8b0b16220dfc58341bd94d229fc5418a7d02c606f2254c1b10b1a12a442845898d7601bc77640678ae21bcc2e3818900ce4b1479785890a8e10fc43f47c18f8225441e9900f079e1aec02d8a6d14a645d44128b1094db25dc8ba898494cf3c54806434b86960d0c54947c1908e25443e083cf201e0f242d5805b0d760b341718a67036239b40c291750f7205dc57c8b110f5a13142668407160e030404b814294cf016c529c34314d125461e98a89163645d445847c18e5245cc36e84050ae21bcc38f87c12025252e0d885ab03923d64635484787a6))))) (q (q (q (q (ReplayFast.packedGroup 6 0x45435680d505a637fc02b921b007a1f547248785249e020452a842b099a4a947ae8a5a8d5b015400282ad1c9e04544b84695932249348a5405580aa229c4cf8335114e00c402a846d1baa38c471986770c2e02dc7e98d3f0d2a0cac91444038c2e443440240558062229c245846d000a1e0c39380551bd6379433b861505a6370490d876f0fa1015600288a7091611b401782ad1322392402a81090c3a0b4c6ff921b22661f443ea88010f0a100c03e8505032605840b88d4e85a70b4419a42878c2e44ea022c783008a37ac6f48de70cee182c31a8433224e214c76688372436252c1698cfd094e1ab2022c02f055a393c7298115086618448938b2d10b2252c3c2804505a6264210bc431120100c6018806d05062872018c335114e02dc10b89e3114e085c018800500ae1e0c90d87d50f0a0a1c15686771bce0f643938cfc850f393c6f58115005e0204215842f050e3922018c8a7042e0cd405b803113c738b471880df149e012c2378e2a8063229c19a80b7000a252c16980df009600c24edc1150212341a4c3c1231ae524a609183e88f0739641568dec8c7718ec494912e8e4f0b5c19a46978d2e1f4210bc03b130e1c9c018c335016e085c6f28cfd00621e0a10bc005042e26424a5c94b1b81154e40785528f07015408483df05ee1f943c1807d032e105c695499f826a363a393c7271b1d085e017800502120ab472483df0c3a0bdc3f28ec3042e0cac20b8d4e9323340c1568d0a930f049c06e494b9bea0ab46ff491fa15a0cd2488c2d306690106020867a807b187401e824100ae10bc72087a28617043418582f50eea4412487c06104de2212483c4431dad2406018860f008a42548934885807e04c48a347d7910a268236dd21b0fae1b6a33ec62b0cf923ee31e82751f0504f609e84f68c5318a47f548f7894e2952478c0cb149d23a64b88a4900ee26ea473c5b3237522ee4b680e51481207e22f881e9163182c35f48ad991632a42838cae9153345468782ad1a3d22360338b68911728c447b829512011ff60048d1e88cf01dc2ad87fd1e36119a40fc5c10f3a1ee440f8ffc910300246d4487d9a9e220415682b3053616e4695887d24d122066a782ad05660a6c69592691a6e01244aa80b71cf238da3acc03f0eb1029e053855f0b5e3d747d68875026a04fc3e0487da1de34da42dc31b19a120fe3668265130d05560aa90b8900f2d541fa8b588f8f019c06380cd13211f0621c907b24262baa38bc8670ab91c3e1f18c6e8d5711d4723440b89fa102a32bd1791e89104e37b86df0825167e36f817088cf3f143df44078be21c3a1cfc2551abd063e0fe8d7281db31b4716842f1c5501ce63681031a05019e2cf8073079e03b40c7806680e701cc1eb80ed251d045e0638116872b19fc02b834f8c7608a43eb86aa867b17a4059906704f106ce0638656831f0d6c1a78aee81db03b4039839f0b66063c94881b2831f019c3b1818e837b16ac2d68b80831f0e540de83cf031d06f602d81bd073e1f0473687b90f5a0cf42d680c9080e2be219ec39f00ce06f40d887c101da01cc37d8af916160cf473d89df0ad61c5a0dec1bd072b1f044c241bd837a0f140c741bd873e03b403986fb00b616ac0de41b38df61f0419e89de831f1f04590415188ce405a076c0670ec606cc2d7839f25221f040a880ed23f239ec57c89851616063c58840ed8b5e06cc3e09291130a157c2d781b30f82174c03383d7073e4a440d8815115f21c5c1ca8911121e2c8407684f0872b019c2af87c1073e06c40a88af90e2e0e54585846500b51c5e86a8b0716422c4439492dd138a1bfc02d439f8f8206cc7a98a6882a3019c3b1815100b60f141ad8b2082a3019c3b185af03664a4441f871700ce1d8c0a883c916422e1c1cf846482a3019c3b181510f8d1c5e2af81510b5e019c403805b078a1c5c3b185d321aa2a34262888d17251c5e0d98f1f0e2d201e2af81b31e3e05442d780670ec6174c86a84c5000a1f1c403883f879226b2403c80706862c423e3c3c9151905460a881b28f830d6c03341b383660d8c03341b393be06cc0338a11069222c238bc1b313591b8601f88fa818b0acc06246db8c761ab236ac38b13c51a8e2dc86a28d6b0acc48f46af899640ba2f1c6f10bc517a609088a8815f16ac05745db8062239a01dc04b0075167e3b3806680e71c14039411d88da047220ac5e90829157636f92cc86f316dc1bc45238a7e48f208dc55d0235139e36a874a895317142ed44858c6a3f3a21ecc8725b2042435a440b9cca102a1ecc4a7125506ce3b18066814f3c84242406780ce01cc37d81b31eba13147d6855f09520f640f280a700e6016c54584e7170a10f423244e7836601cc86a8522895301cc0d98fad07b207bc4d540a780ce01cc37d81b30b5e12a405381b30b5e157c03983d70ba63eb443a90d5098a2a2c0fa84e70a4722345c840a78366029c2d784a99e5e0f660398a0f06b22c7a053c3c1087a0f3c03981b3014e0f5c7d681f50b5e2e9c03981b309ce2a2c0d885c1170a2d3c2d6837d0a261c945c887ab0f6247e475987ef11061e645bc90c119060dbc07185230a4e0c143cf875b08ba1a9c261854124a21f042548aba814f06cc2d7929100e60f640398b851516283c2d680a7141e057458f44e78f8e26aa211c5c50e02108a08bc1171102) (ReplayFast.packedGroup 6 0x46ec1dc85b71d56389402d88fd1c5e1c4452e48fda3b209a419c8df491ef000416c833491bb0904636407380e6334a42ec10318d91a26133910685df042c681403d907200043a582ef007a16cc3a7868910ba1b742b488db15b9217601e85b30e9e1ca4397872300021a9c51e8a5f05a6297437490d313760eec50a90470eb500f6177874b0002236c42e803d143a1f343e48649047a46f402181fe807b0bbc3a5885d0dbe296451786d70dba296c46d86cd107200f48dd88fd0b72295452784c92326497c4dd403d85de1d2c42e86df14b2296c0008a5f0eca291401e82d905760ed488383af0776016c0968a3d142a07dc0c289710372026c465c17709b2292244bca211431068e46e8765119501163888044833b068c0ce854685df00043a582ef106e0cd44aa82ba85df2afc000863d0e9620e4738885d0b6647e4177485da27a0ef4169485391b6203a41cc20704160cd241bc63d11b61f22402ca1f14321d9c50d47e19b52368c2378da48f9b124c19a47c984161a2c57840a3802a003405146d98db21f3a3e2c3b71ee607da068c6ad01a108f63e2823d049237a23e2cdc104aa37f23d1c63d0c8a1c7a393cdfb08de37e2358c88100091ab608a810f19c90e2e4ed8c75021a310a129c25319f50d966e08cfd1bd218346f740a187162ca2000c001040e0d9405085b111921ac452a874b0e9e18bc396880f0d5a15a478c864f0cc21c7a356ce7b14920b4c52e87a90dce0eec39389ba81430d9423680a11c6238cc33b8001040e1ab438288db0b721d2c36e86d70e9e193c396880f0476401c3198e2f0c1619547e690da8d5b0d9452e86ad14b50d960508e31149e0d94000874b0dbe4014715847512aa334a3c6c94112c21d944ac47838086459a348c4ef1c5a2dbc2378b8286cb028400082d314ba1a4452d85b321a61d3c4dd872b0e5a1e0c1b28a1c8f07236c10383e90e2207cc717866704ea23a46364691814238c452e88db149e0004103876114be1ca43a58ee7237618bc796858b0b6e1a4480290ef1c5611d4669476f886238aa312c47508e638ac4838e2c8143000405086250c9f16e43a5864f0e9d189600080a10ede236c10386250e3218bc2dc874f0e5a203c11984028c4b236c10386250cc21dee2dc827c8edf02841698a5d0d5a296c73d87a9149226ec3588a55007a07cc0f5872792e2065450a46b18f9214bc86a46ad8ec2297c34bc5b923751a560248051093d193e2cd915d241d028605082bb050a0f7c52283b5077a0eec1d7805b14be285451e872512c90276015808080bf017c04e819d07d1185e5ac8b5f16aa25345b244cd9a9e325423a8d4a85a729141698a5c89173b9c9474437a3b24a3a1a9cc3b18f211d463940d19876044c06842ef80de09f2084c10918760414621428ba60e30ea084c109021e3222074c10f18f5028614580e901420a2c0008049215a03648578971002a0b941338a1d21c60bbc52283b500b608e4325911506a62972201cc3f1e321c7c297864e81430a2c8ac800080c70284052857100c50a2e06e828b080607fc50e440387be2914140803d03da26ec11782f580b60d1c51742d38ece1d8c52d88e714bd0a2e06e800121de00048af8269007a048c172426184c2091c6fe4287935226ac3b089ac800f31a463d8c6505e61f943f08773175a001a12bcebb2435094e0848c5483ff097c12e8c76808b386463b8e530a6a3422000c1ff0002011400188a683ff094c000c0451baa000412b8c6c808b00044538005008a0b4c4a5823d03fe094e453803f088e0cd20ffc12d1abd035606a8c6104c237a206ac25504a631da022c001008a0974630404584a20002018c43704a608f46324001806200047198c6d008a0a1c71681ff01a90a1e45388a506690116453803f066a42b4001c12d1b1d000601880450002000c0028783050e379c0ff924d11ee33f2143c0050f0600c4022800100060ab472781ff249a23dc4c841ff8bd2229a001c28b000900060188335114e0004201828b025a357c1568da8800300c4453833500023184074909080030004453800301d304b401ec3e90ebe2912001c8a7007e247a000c045006231d463c8c7b007a310c08684a705ea1f943f08ec30f1a225c000800301d100f60188c7918f600f44888c64807b185c33b803d112e000434b87a2808b229c266846d0916011472c8ded0f06392c30b81ff0f9a1dec41c91050d2a39543888654808b229c0188335008a0a1c4528c60850f229c19a82ad114a31e2022c8a7099a122c2368335008a37ac6f286770c2a1a6442e8ecd05ae33f489282d11b81011626688a7091611b401883350d5a0b5c14386b11a1601146ff4287921e0a1c729861100a90a1e30b828710c23b0c0ff80551c8d1ac6143885d10c23b3476181ff112e37e400087a28d5b31e463986b1050d1a5601d8e4b03fe1f143f183df05e5133601888a7099a04d40988c54899b00c419a88a708070014856803f051731841568c7880ab18d438883df0caa3b8c17940459c92449473081fe807b19dc1454031914e00c402a803d1c5a38cc0228d8f02460356681924d11ed01162368dd51c6238cc33b84030e4e38cc7168d0302161a5201ec03d0f06001201ec055066a00f46f58de70cee0b446e083d905ae33f201ec335114e00c402a8005008a11b401782ad1c9e)) (q (ReplayFast.packedGroup 6 0xf61298d8e805f094417d802f008237f46ff8251047600f4660804b020200142b3827118ca1d2c83b8d31032e02147908df8809700f401780411bfa09443a58d730e2207f402891150de61bd43c688e90dba1b7c407874f0b721c8481984f7048100f6020804b005e010448f8dff04a21c546b981fd0e9625546e0827f007e026c0cf84471a6200f46f9832b0cf2086423684d7027a37ea020c25105fa0102028c88d05a5010615f82cb04a20bec128804110ee09c438a805119d2342c0818c7880a30944020887704e200bc11d805100ae001442e871111610106058802f0166419c020410b8caa215441d869e8083010400240b1805e09440928d0b05f608ec70d8e530c6e3ad43e88801026e09c463c80dd08da19ec72480b11c9e042c38a41379ca601643088136824b094417d802f04a20494138805100ae06d4138805101ba012406b80b50172274c6848c2d18561c540858da71c9a07ec24683c7079a168402d8339165238fa092c02f024a09420dac60b026f08ec35f80dd0d2e4a32092c1370c1608ec00281250dc104de12780048267182c092c0591461014663b81b51885012e0998d72805f094401782bf04e637fc01e8004805f094409b800504a209dc0288c7904e637ac017823b024a088402580471c92353c30e832b25261f0c76682cf225e3962092c051024a04cc6d4412584a20bec028825104ee31e416682bf01ba43a41288273106e1bbc246812480a30144002427d84fa33940818d0684fb04440858c8880a30944028813784e62822028c2cb059a014409b80dd091a43a415f825104e61bbc1f2812585da07ec1e9928f0cc2199413e405184a209dc139823b0d62015c42982210096011c160805107fa0a8421785db22020492429c251047609cc13b86b1057e20de028883702160bec17e871592e2019c4ca46b198ea214c1618c7b0cee0f641608c4284a31ac41288715144129ce37a911494db010c8de41b58c1606d20cecc1b18320672518c7110d7d288612886b10002019c50fcaa714370ef494347139bea37fc4a587131b811c560008067154e2adc3a586df0d9a2a5455883e902c6152c38a81e718d606c4530471580021d2c54a86cd0dbe2adc2d3871501822ab432788a68e2b1d2c36f86cd12222ac2389c02f1f3d097e12f8dfc85c304b46d440638e261c540314249847e3752031cf8700c5091e1708249048e31da50cc12d1ae509766fa825d18c909461288a19143631943588df504be45646fe4a1b8d62286412e8df4943309443588a19049506760ce8d8e849709141258c6c84a31ac450d8df504a2370250dc6b1047e09146ea48dd806223746ea409d80ae027250cc043237a1d2a358c4930d612836660824b18751ac63588a09857e21da502c2c714072e145c18761170d27966af823f1ae5278e1ed89d893b7019c4dd499f970e2d643b28b8284830b1c4cf413f827e09024cfca4f1323019c5ac4129825217424abc59b09391ac64ab82ff0d62255c06e895f8b722b5c5704957860604cc097890111fa0902359caa700ce2872358c6b10d65247e5b2806714b5244654a8a1d156e058c2d5854b038a3a4c2864901912e241c402c9011009241e166900e912f225c480c067154d1ace47e80050d660c0a47ed15d0e9517a66fd824d1c99010606e846d0bd240ac12188530096010247bc8af0e3e15b405242a19a6e34ac1508d4e9193232463a42419ae631541208d5e91d3255c49e876512bd17462e892cb047e3182467ce011bda090463d46b387ca1bba07cc87f01f111be72b89e48083093c35983fd0c2218dc218804084b30964237823f1bd123266f382411bf5218663a8c3b020e310a0dac71103690ff61fe8e4890bb394c70c82a719cd10b6216842f18ed184630586111bd5093e1278e528d6304cc358485398c231e41508c688c670c6c1958d4488df093412c405180a2393a163c46f1c9e18cc674424384860b1a359c03d1bfd093e6f482a11c31090e3598243049e318241bcd0b0dc333f41508d008d6737a463b82411bf91a467238c73049e37e212ccdfd04b23702319c4711c91159e66082b91b8111be8fa847308de338a1fecde505423852028ce170542379a01ecdc1054237ca000c6910ace000437388750ad20b4a000c03d1c62000441c86910b661d3c2b388c9106e38bc3ab8c191836166c3a588f70c5e3f6435c8a550c9237d43198e7b14921cbc3538971099e1acc24f805120361b7c7d683fd05a51ace305846d15c2381433c90db10c2215c388824d0ca9159e000803d0d2216cc3a7872b0e9638c441c88f70c5e1acc7178a4f0ace13b45248ed71c5611bc21884751c5a31b40988cd28acf00f400086910b661d3c3a588f70c5e20e4718872b0d6638bc52789710dc2159c96880dd19a60aec23a82db1c56340c885885c8dc3293c5248ed71c560fd4218847514b231b46698fad0abe1b8495646b3a2ca008446786b30c4a334a41bc72b157e4592359c01311a603621fec9711cf61ea40f588e907fa2852348c8fd0e0a00f471880010d2238bc305890705be2402348c8fd00021a4441b87cc8d23000431e88fd007a38c441c86690cca1d2c36f86d7106e214c19a874f1daa16e471586910d66236c303490f9c5e241e12682df1be9240617187379a061cdc6fa48fda27a0b4c3a588f7007a) (ReplayFast.packedGroup 6 0xe2c0258c6c818b09f443040b18c864342042c043166101667b988af04710156162802e808304bc181402f84a208ec017800100ce01046ff8df500b21c1405880851bfa09ec02a82bb19820b5c1598cff01ce059a02acdfd0c1609ec14083e91bea08ec02a4085805e01641288041010a09c4128802f008202c4042805907d21c146fa800100ce08ec6e08279129604b41dd82f303ee1f940c9819f0fd60da41958d308163016438280411bfe00bc6fa800100ce094411d80b1114e330415980d91bfa039c06281671bf633fc0ee8d7281cf182c08a40d9808202c4660802f114e01646ff800100ce20e4128866905a6039c5ac40b180b201046ff802f0002019c128823b01b202c448f827b024a042c14590ae824b286417040b181620366020802f04a2036413a894b000903660208251005e000402c883904f2012409280b3130e030438a824101b10496128802f000201640208dff04f2019c4a086650cc220e411d810b0ef643ba02cc0411bfe00bc6fa800100ce094411d80590576229c66082b3010a37f430582d70e2233fc0b381158fca1f8c42b883b0cb6195421580e7220902166ff8df519820acc453800100ce08ec13a8c65021e0be43f1883b024a3d0c23a80e71bf6110c6fc405980b201046ff802f1bea00040338251047604540998dfd0c1602141f48055825a0b846f9810b05360b8c02a8e00810b0214099c11505de016208ac02f04a20a040208c6500b237fc017800100ce094411d827907d20454091810b12be43ba08ac0491bfe37d41708df302160a6c33c80b301b211b41a981151bf600ec6fc86150541042e6fa8df3053633fc3b588e480b309fc02c80411bfe00bc000806704a24a3c394874b0e9e16e42db8b590df63b646fc8727100e04c404d818e80b3016413f40e788da11d476b8df880b30104632802f0002019c128823b251e1ca43a785b704a616e437d871302020882020c02f0082229c11482510266016413a87190c5e042c1f4813b0132010c0f381ed0002039c76b82c713fa2e0c53f8a63161504ce085802f0082229c114825100b2010c04c83e902761d2c31780e7077a04ca073c0e7094104ce76b8a0480b300bc02082bb05ae0162092c69b0bbe1a7a073c957015343b43a7405984a200bc02082bb021608a40a182d9098a04040008067047602a410c82f70fca1dcc099805925520492054c001182e38c46368cd31a0638cc054802b00ae08ec89286770faa24ac1a787850f2212b404e807d01ce156c42f841d076a2cda099cc4304ae3432085c229005e094408583e90082229c15d823b061609d416b87c50e3204f4099805b05e2041419c8d05070a1b12178c251005e20e4114804102160c2c45382750e3218bc1f488a307f20bc41dd81f7222a1bd43bd43f984a200bc114830b07d2026c1d3c3bb03ed0c2e01782510216010415d82810cc2199433482d7114e20e403988a30ef60bc627b89a11dae0b1a085c02f00820aec16b82f1005e0104114800104a208ec185846d06a604f40858132827b08ec09e430b80020c2c1d38133020a0324684871117090e9e7178cd30e2203245c2410b820a031c6848d0b0c6e1c44305810a85e300bc02088a7057608a4128827505e20d4c084c2d700e7042403943538d2e0a1a178c2bb114e0c2c16b810905e10c2e1de828685e338c46368cd31a06189408189a0808301041788085007e2cc2178c04104520bbe017825104ea0cd405b803f07d204b406b4041805e094414087a700810b8605b906685430bcc3ba8698845300bc00082510452229c13f82a1123e0a2c3a5891f00ce2d6436f8b5f200a2c0c0b181bb099a1c5404a8170854308a413f802f000220e412882a105020b4e03389410cc219943bd428b85161d2a150c22904fe00bc12882810002019c5ac88a7057620e433086691dae0b1c1a984ef0946000403389410e961b7c3e48af116be19d44038e2b0db6392a13fc02f114e000494787290e9e16e42db900500ce2d6416384c5123e1bec3a586cd1ffe019c94787290e9e16dc37d8163160508a613f8229005e000403382510476250448f82a101320484098812d00062d541708cfb1b4a48b42698b590616493c44086b90f910a8601780010452247c3a580dd05171b3403386df0b721d3c5af8b030e5e152c86c8b3e84ff08a4017825104f20a04138c665209d090648f85a700ce250433086650cd22d541d388450f5a072c0db8b3f08b63d02114c02f0002019c94787290e961d3c2dc85b71db208a41208131025a1f845ac4241805e09441408229005e4a3c394874f0b6e1bec2dc874b1db2162c128823b189639c412082538eae1ca43a785b921de16dc3a58eab071a000437d80c100ce0144127cb3f036e212458142418d9a000408080c100ce247c5ac854b0482131409a84e316b640e41fc83fb1b52357c6c782ad05e109060608fc30482048c3f042418a9610ac08085d516b613242d2903918ea379c02b82ad22a508a694787290e9e16e401780010b6e1bec110c067123e2d6438a81bb160508663f38218836b1f9c0da4125824a396210cc1b505160acc90d8e58836b30ec90d8cea8267339c6748133191104f67188e2f0266340a09bc7111ca61aac67341258bba08a2058c02f05020942042c02f04f60942025c2ef1c590106128802f04f1))) (q (q (ReplayFast.packedGroup 6 0x46fa8e3318da02ac66991d9047644bc3ea8785013a10ac335863f1dcd02ae040875500a200bc0009161047606d2040c0070202014494782e512520204055928f07ae04e61258004815701441224081805e0144947800705ca24a40808df51c6631b466980570056091489787d50f0a0fa4040812b0491001e00383bd0155001e09c80ab0eaa094c11d8051036a063c110810f18d20a641ef800683ff3b9c2a085311e42114a09cc0ab005e000406e8139091e2b9a09cc62b040e3b9c0ff80dc81574a3c1da80aa81d303a467540ab815600bc028828704a60b9412b80d10476000409c86a1000a08f611f805b040e330411e83390946337403784f50512139c3334139a51e0f5c14384f3094608f40878139000d02ae017805104a60b9412b823b1bea38147198c6d19a602ac4818287018e44f212bc0492055094e02891d9251e0f5c1228a1e84a304ec1f4424f84c23192041c0ab0532020a100c2f9000e1f943b9824f1c02080472a424fa2122c22125c2f70fca1dcc57a8299162d092679080ec848b092c12e4241848a097a11fc299021e31a211ecceb1982331c61d867f0db508e66fa8e051c6631b433f863a81a303446368cd3022238b2110cceb1982331c1ca8c3a836b08846fa40c599a606d46604051859600bc06282ff000219f49478ee705fa14c42a0857922c23b2448080510d4211a422b869109de28342f4842d0bcd0316017823904320bec06241ff8d423cb2062c0010cfa18ac103928f1dce0b2c37c86fd05da39bc0ff80c5031d08e600090a3005d08660178121a176000208ac5610ffd00be10c8115067600bc172812104f108a6574800484433814719839518d9086608a802f05ca0cf419d4115805e0bf408a41fd9146228438e9007080504e614380cb140504de0ee80a8822b0b2c09c8907005e001408a822102720bec000813703fa038423f821903f616e42e481db0b421cec38c4221805219345dd42198b7211fc33484f5098614bc2a0871b0e7622fc0ed81fa83fb00bc17d8005022a04e41768001197223a409e80c504ee04fc43f87190982100c94f86a10996267a09ed261135104de0028115026d038633181ff0b16038208ac001027a0452070c59b01c1045608a802f02720bec0ee82ed000208640fe8a7301510866176866101510456017823b1b5635cc6c081151b49077636b84e6827300bc00282fb251e0f4c09c81dc83ff1a94342866283bb07ec09b418f932a26ac3b389a882730bec94782ed00023b9c37c86fd015343a473780dc805f02a409c833b005e062649482e4815304e405489790676000400280dd0676123c3818ab709b22abc8138aa882cf2fbc60c8295005104fe31392aa827304e4017800507ca04da09cc001027204f624792a0827300bc05483e51ae636046d28dab0596045633f83d919f502a608a833b0062042c0178115067600c402a9141110a02a209bc639194d04be09c89e4825347542244125a11e283a08ac115005d048e61f92b0822b0f944f2410b825a03fe94d8d5e81530b941dd91410166235407f844f0882409c858402f805e225c8078804805f00bc19d82e50062048417482491be9015611e8df521c238ba018c8dd006237d2017c901005e04a41814045987e3f02017c901005e33fc11f8cfc805f0964017891f00ce1d940288a5e805f00bc12c403d874a3302017c303005e233c6f68e1d025e1044675402f80020c0c01e8005005e0114889813e80a3241c8ec4045919204bc65c403d8c3e493c8ef9150805f129c5ad40018216011408a8051007a040402a8001005e0aec09e823b04d2099c38c83e903da048c09a80f90dbe0d540b88ed514a6039c69b8d4f189214d46784045805e0b4408a874b00aa0aec8ae8051007a0154017811507d2079c0f682bb0246099c134823b00921d2c31786cd02020004104823305be0ebc176880f0e9e02a42db80e706aa112c0228a53103a31aa07ac5e107d1014601e80550002019c0178b650312045402886f3024a09a4444874b10fe445438f86cd13e6158c5af815f02ca3ffc30b8a7901ea48b2092c18900a21bcc02a802f024a0aec16a8ee680a304540c480550002019c01780510e961d5c394874f0b7216dc8028b590df63aac0b38269026e019c06090ef071a093a0b3c1150e9600bc02a915d02cd062602a800100ce2d9401e802f251e1d2c36f86cd16be2c0c0b18b97105e1ed427d8a79031248cc15d82d5031e08ec1348267080a27cc0b8925f1a7e353c6a88c49192a353443e8473086612120c7c0550002019c5b2928f0e961b7c5af8b0302c61b345cb882f0f6a0624919864f23ae3b24266899e831348cc453403d80aa00bc01e816785a20aea01ec02f007a049402a82d5066a09a4344403d807a0ef401e802f024a08cc02a820905a20cd4024826904ce0fa41dd82dd03ee0bb40b38719222a15c4317854503521b7c4e7855282cf0bb4092802f04ce012402a8209050e1d2c31785530ef6203c05c8a030cc602a41c58fc2807b00bc092823300aa000403382091282265416882dd066a0124133803d0e9607f40fd862f03120f4c94786df0aa6273c77e413d80aa1f32099c1ff1c5e098c636412591fa045602a833502170b4401740d581aa3754636825b1c5d039e6368d031c5638bc03fc71100fd036678c91148097) (ReplayFast.packedGroup 6 0x401a028c051017e021404c40a3a146000204cc099014609ec01e4099817e028c947803d0002001c31e866b07d2026c04c83a6817f028c01e800700020a0407786810c7a1af43358e831fe5028e94782fb007b00f4028c2e3000d00f600090bb01b2225c05180a5007a01b40288251028a2adc54a81ed03ce273450e8a610aae05743ae405181b2225c05180a50f2900f601e8001027e0142047c6df0f41014606c8897007a03a40518101014a001c00080051fe611b408284c5091e12240a08cbb21ee07b41aa808f017e0aac6e08cfd0c1a014205fc0bf0ede31b2082c8970002050c24a90f706aa030438c86cd1221036607480a501b20002055c06f09de3c6443d40a3814a00040519161015625e4580807281570004051862b01d2029405540a381d20294000800700aa028c86f810385b20cea051c0a5000225e402b8007007a03a407686810e0e219405140ed800201cc025848f1fea21e43d040e98002001c340863d0d7a3bec741828e81b3015431580aa814b0b34003408f9982339c61d821119c500f6000800723564a1c06c928f05fe4a1c8d58287059e023c12c867d1f1a0294126803d19fd029663b81031a11023e8b0825880af015c052808e815701548ab80aa81b3090448740a3807e43a405180d6818b386414c8ce6817f02ac6fa8cd31c5e166463640a187de0fc425e405781d23222024c12d15d1001e02483bd009200b42e380070002015c87885b90e520f249724057800e0b5c02480570002001c05f823b05da1a1c1058ee70df21bf479680051cde03bc55f862715a2028465d40bf80ae0124807843700aa2012050c0bf0e160aa2047cd03020e38b2024c001000e023c31580d901da028402480c4811f0364024827b0092036402a8049250e0004003820b0d0e23d404740ed80920004003868704164a3c3c6808e817f32ec3048627055202fc39b82ab06c903a6669810d19c9036607480d905f60482074c0d905f60364003800105820bb402486870416023c1eb8259143d0366003800105820bb4024868704164a3c047c13f011d0316315828100863b1a05fccc10c1a3222051c02101b2438a047c4030e31012600380010092023c34392a7001a2cc2050c68715b5023e30f928f00fa198485d40498002001c047805722da187c3438285041600143528bb901d216e402482d705da4a9c1da801d017e02f41c485a11fb21c8c39d80a10cc20eec425906d158e2be44b28a6a8093000430f80070d0e1a942dc80570092023c8b6800501d22ee410580c50146005400680bf017a16847ec873b01da444432f834a81db04a433840c58bee01bc813866e814b044c0828d0681471a1c953408fa51e0124000861f000e1a1c10580050d4a01f42dc85f70cc2197c37a8641112e03145fe80a5021603a4051857120ea023c7a4818708fe1cec1988f32814b0ba40ce80a4818b4a3c00080070c3e01f43308897009204bc18140b3986230a49518bc4811f15c404786410dea197c2fb85b9033641d4401818702a23cca051c0ff03f2028c1e3847c8093015c13c804880a32adc54a925f13990126003805100ae00c4059800122da0124062861f0d0e00143528bb90b72122423f90f701d21a1c1f481ed254e003400e80bd02de168439d8905152903a65f78c1905562eea062c00122da04244bc4049956e01244bc8149028607b40f380e3139a287453081b11f661ee43d684fb0cda056c4018ab08167015c0188279112d02061ed8af280fb1a1c10586a503ba1e347374057857e001a028c051006209e49434051a51e0bec2e89286809301240288e2d0d5a31d2028c111022631b2024ccd30d5a30ea017d11522ee027a003c02f0002001c015c04320e1001e0408219000e0bec1404007800e040410c802f04e6020411d83d700020014024824b1bea38cc6368cd3005644bc02b87d50f0a01f40cb91d31a7d0126040802f04e60622003c219000e1984334802f04e6020411d83d7000218ac00281dd0092014427b84f50d42128c0fe83b5047a08e2028c62b040e2b9c068855d1cde266c125900501d90126024805105da02a2041c7a5134d0206003802f010602040218ac08103001c041900f010202ac14088968157091c0958df4810702041728007201e0004017862b040e00148ac81dd010608ec33486610156040405980f700de1574737900509de267c06280e907be092a074ce2b08e238b2062c4ef19c633945b7861a8167081c024812715ce39bc7db40ab8156081c09e878d01a239bc27b40ab80920142041c081000e403c12288968103001c807808105fa0862040c007005e0864139887f0e320004002867d0c56081c10790a316623c84009836d08061a8434284f709763a9c6318ce51c9a37ec7228211019604f2028c2070166036c2478ae71cdd001e017808500a200bc000800701021d54055812b0106040407483d7021e092c062410f85024582074c00700a202043aa80ab02560a04402408381020ef4003805101021d54055812b005e0b9412b818f044203a40878c69010631da055cdf51c0a38cc6368247072902060038051015604ac04040c582560804062412b848e093a055cdf5048e02061409286800f02041de802f00a2001c04082450156040417288050e52312c40881ff024e04ac3af813881570204003810100a2)) (q (ReplayFast.packedGroup 6 0x171c00383bd0e5243fc020802d247e403c7738805086e14c406a80610971000e003803d008a0014028800122c2000c022800122da001c01e8045000a01441da805b077600048b083af00ae012406a4057957a2a745308a950e4a0c8c50e40518002458410486430c3e19bc058856d03ba014417686071cde1a1c0b38c01010a020c37b833f079a151c2ae8057055e11048044085876a020e597914280a3187c321868100a21af2001c89701aa000c096839f1b4d014632482092356014477d407f96d6019c52f4045808a01561628006808b0004003804100aa0b4419d862b247e00f4080804480ab015401e8897251e0104003800100ba1c640998a6d00fb0b4419d405d827e0bb410486430cde15b40748687129e0cea02ac041007a0404003800105a20ed419d862b008b0cec002821f1d92002c021914302660112028c4e30baa15b4050858b024500f617e803c808b039c06280450e220f7c591860f0cb61954218863518f501166718e4b2212385201ec0510002001c01e80411dce192c10482ed0df239bc00285410a621ca487f91e7201e00b42e3810105a20f4c02286a508d2015419d8057012a150429882830cd6400c0d48135008e1e04876845280af07e457440558476001c13482671e42115c073808309de31d47228d071c9a085c72840458c560112028c3bd007901163138abf04d611ba01ec001008a1a1434385eb000e0144947823300820154851820905da077473780050aba1e8401e84bf0e060d5c041403d80a201140038041000a0004119805521461a1c01e4045800e08cc0208051251e07741768209008901569478055067604fc03e405584120bb40ee8e6f0c5609a4133860702861a14790805680a301540208005000e08cc117800100a2017434386a10d0a1a0c1d780a318022b9438184bf01063e8c0f6807f0b6e045203fc5fb159a0c5c84e91b110962c7a02ec0070466010402a805105da001400082d1214630040b38001000e082485183e901ea07b489e861f0cd6181c352845509ce121c7ec835508961b340d78a5318d501461768005000e082400081dd00a204fc1f48e6f0d0e1a142ae8135025a1e8425f886b0106428c38140558082001411d8101000e000402a86870d421a1483d8f2104d2099c0a180e7018a015c501913d019a322461d807f19c5015e1b6887f2339015600382d1000e0824119804105da01440bf8005045e08c411d8101000241ec1dd862b04d2099c30386a50286140456a84e7249e13a424480e70aaa1b0c2148925001e0172028c1dd008b30fc38e404185be001a01ec13515d100ee61f87188063015c2268072800f01140288001014a45840038437100a01540208242800f0004003803d00a201140528907006202148b083d30d66244c07f4031806201440228001014a458401e890700aa1aca018c03d120e001c17180070002011431e861f014a45840288681007602840ee8607041623cc05f803080773bec8b080c10d26123c098803b09c600c487b8a1d00ce2a7c5528aa10b4a2a8a052c007059a011400384930205026637c80a8810b123c04c408196d2019c52e405d8ae60642022c0a5008a0004851827b010a16e4022803d0b8e1ca40008005000e428c16c81671cca125c1e483d300ba020205fc12d045102160008045214609ec003828f000101760038001008a428c042805c81572da41a48b02810b0114003803d0d760214028866904f204b43af8da5245a2d92042c001008a123c01e8007010a026635d84f2810b000402290a3026209e2041cb6f16ea2e0c2638b8c808b01440038001008a020c0c782e305b201cc015833a8107001c01e805101060f4c171814522b6050a041c00702060114003803d000218ac7f985b909d22cc40a5804305010116003803d0d7601bc35b872900a2171c000868107a61bcc1e482e305b20f3c19d82070c5616240228c3f0a022b542f185b9200a3c1c1878157010a015c04c8913010502660c581f902890216277843f015502064e981c080bb09ec13c863d23c101461de803d814a014401e805d020e0a0202ec05d014a00f4000808107d202140968098810b0174052803d0002001c16c86810c7a1af407b861f067609d40a184df1fe5020605f8001000e18f401e80510c3e0294040827501dd020605f8001000e0174340863d0d7a03dc01e80510cd202940a1928909be0de404286f10dae3d8448f808100ce0362040c0810c2d03663b28a5e817f0004003805d0d0218f40528051007a02fc09682750002187c002807d15d102fe94481dd010901760528051007a001c02e83e905c60eec16c80bf0676036414082d9158a0cea06cc207000204fc340863d04ea01cc45180d18c0e3c6436b8f6103ed02fe000803d014a0364000803d014a026405f848f0ed102fe000800700a20b8c050863d026d0266851827880bb0294028803d0002001c340813d020a0b6c05f833b040e18ac068805d008609d438c87410132191438f91151755034634080d1096e424c35e84f5091218f42b6841e820b029409e80bf00e6014401e8001000e04fc0828107958a09ea082c63d0cd223ec077c07d067503a661f829e817f001c000803d00a2029406c868103ba021430280be81b3428c13d40bf80a20774000803d000e1a04474900681331e3402240858f1a) (ReplayFast.packedGroup 6 0xcc018806700be16c4001856b0ba6131479787a91cf62d045ab8a7b01ca0f3c5958ff90f721ef43f888231f7e15fc0d68b0480af0f24019c0030b621ea49488715071e39ec00187a90b623cbc2b590d50ba6131402f803100fa019c5b48b6b14f224ec49f8b5516b62cfc0d8841b01ca1c94903925507ee1eec3de87ab0fe2208c02b836f029e3efc18286a90aee11843be81c903960a34019814d0fba1dc403881830ef2088c1ea86f7031a0d0203ec03100ce017c2d880030ad643543d492911cf60e3c03e81b1010a01144c989991132265c20d86571306269c27c854d22fe107441f40858062019c001856b21aa1ea45ad807d006206c4033805f00061ea473d8b6916d624f45aa83c100b60c242a6865716bd01f601880670b62000c79787a914f100c602f80030ad643542d885d3098a1ea49488e7b00fa00c40478a4712da28fc52088bb0de6021451d81b901331ca44e24085878a1cd40428a32811f00c402f80030ad6435403785b12522023c447821512e5023e018805f000615ac86a806f011e295c4688214811f01f4072808f0062017c001856b21aa01bc2d885d3098a1ea473d808111b2292451e86f3037249544e287930e621ccc82b92b5200e2872047c3c9006102160c289c50b023f72018c0030f52291400185b10f524a4438a85b100061ea4797856b21aa017c03e80830ba6131473d838f14be020446c8a4914aa28f432b80e524aa06e43928a5907ee1e4c2a687f120ae00c41b78a1d0dee0782041ca2f06860f0402d407d800616c47978a1480bf017c00187a900f70f241d5405f80be39ec2d8800325221ea4797856b21aa01ec0d880670e0a174c26285c3071e1c545b58b5516b61ba42ac80e509220c240bc805b160649542a7880b0f261eac37d8f4b154e0eac27e80670e5e2b3c5598eb1022e476c173904c80bf000c3d4805f148901ce20d85590b82061437585211041017e2d880030ad6435479787a9252239ec00387290e2a28545248a5500be016c37f83c5138a06e451e405f8ab203941ee40038006421c43a81f30ad2017c03989bd00ce27d2039c05f000621d42b4908703d207cc2758f5d071e01cc03386fb138610944ec40739376017e001805f10ea15a484381f30101017e00188750ad213ac7ae80730df6421c0f481f3071e017c03dc06714f101ce001908703e60d8c1af8a2c80bf1c340b240038b62000c2b485d707c6017a018ca5514be285451e803100b5017e02f806993b627ca02fc5b1000615a42eb81f500be019c58187510755017e522805986b228ba001c003141e000c4b3805900d6017c034805880d70f8c7d6406986aa0e3c031c005112600d2001c05f00b216c473d806307c600142ec8fad006a05c40ae89ab018e322c24787590ffa311c170800312f60bec454406380b20014030c35f0069017e4dd8a5d06be28ba02cc05900bb019c0204059948a26ec1b1808080af1c941b840558aa2057c0cc40519262019c466404b94ee019c509404992ea019c4b54045931e019c4b7404193e600fe5b4803b86be2c0a018c1b9061100be03380078ec6297a001c00300ea01e44fc4003933a01ec4b44001800e0b7400382c500620004020800322c200bc01d8805007e0352001c003005e00ec0c78073008200fe000928f1602012201dc3d7008200bc0188003000e00041de8a1f050e0114030804b22c200fc7c8803b236e017c2b78051076a12e2028c1c31831012e0038001006201041eb802f077a287c0018287008a01f458080008083001c0208267046600bc001800100964a3c168833b05be0bb404c8ee68097001c0208267045e00bc01883bd05a20ebc1dd805b000a335c3888ba715162d3c39281b91ff21ee43f8836f060e2c7a020c02f00060004020928f031e012c039848f09e61aec0704041805e00c40018001077a0a1c0258073091e441c070403b985a306c12a8bf0805f001c0018031005e0104030803b00b23e4201dc001000e000c018802f00822c0402882ed06761a1c104813f00763c6447b405180c20b548a48f731f221e0c19d404580e6458406a4041805e00c4000804500e6458406a8040808b00c40178003026625e2020c02f0062000c0768978805f00c400380410002099c119823100060b7c16882ed067600fc01786f1015101060228003000201048078057027901160038233045e00c488383af0776016c17683e910fe1c64000813f0006001c10480d101da261436286a108d226a44c580e1000a1f5c5ee403180aa00c201ec7d7135100c6000803d000e190c190861f0cde000c104804505be0bb4533813d006201440258e8100c200fc89f8f9101660cfc132806305d23062022c001007a001c32183210c3e19bc10483b500d6450c89f800b003601742bd90ed101e0114047874c80bb001c000803d00060ed48a18045091e45aa022c0450c8601741904045a286006c32183210c3e19bc2b682090d02084c8908f1900d100f601e800704de09b40018001008201140c7805780ae01ca022c2ed000e09bc13680010c3e190c00182090cd2299c09e804500e500f600382df05a20ef41dd800704da09a419d83e904de0004001803d050e015e0258051891e0382022c04b091e13da01ec2ed000e000430f86430006082406886a101b9000e02a8001007a01148b080030093)))) (q (q (q (ReplayFast.packedGroup 6 0x3acc736805a81830d542a582650d9a1fb442840b181560d5407080070a960ed405886cd18fa43644f640b18b960344003810106aa058c0b881f71a460cb418f8d0f1d6e345a055c3bd06aa038406880b10d9a03041328a8d015629c2060c35501c20ef406883b50a0627244e0850f137d02c62a580d121b229c2056c4871f61023e3b08a8a800f0ebc0034059a5ce3a6448b4007877a0d54068800715f2058c53883b500b600140c283a30f1d00de1968d0e800f0d542d38059000e2c840b186c122f5001e02c81b709f2169c2dd87250ec200dc58f801702c645ec003878f0f561eb4071852711061e7c422875b08ba415435384a5098a12fc5c840378a9600dc05690d90a1e173201bc0590b4e00dc2be83b5016100de2e58061006e277a02cc1b70a9613e406885a70b7629a447588ed151a058c1cc87250ec22a2c00280cf076a1b1c02d808f1ee21fcc3fa882b0f6620cc2858b97039a48ec22e83f30d9a030453f8f610d460162067c0d1138e030e1a386d2815b172c06c40378e4a06dc2a584f90b4e16ec0af8f9702fa217c3dc87bb21321eb432e879d1e36030c05780ad033200dc21780cf0f161a74235861907fd01f62dc807c81db172c94740d1878e03441dd8067167d039e0b180b281a3172c1dd836b075648dc0004027804a0fb43bb401781a202fa005c00b002e009a070c5cb15f20366030800481ab0ea406240d187322782062c7ed0001018601a8060817f172c83240b387462ef2058ca110157143c02d40a987460002038c2b300e1029e8e6822a8067019c01940a593ae089a051c3250c65028600180a681331bc436c4091892a18a2047c72b0bc502160018f028107000c08e407d89b60f42013c02702d901e6173809080e3248c35a406d8dea3d7a035d0791485018e33480f880c30e6c00040598dea0d9a028c22500b501162a680448097235c0338938808b061437684f90b7e01144434049895e11f444a4045830a13e40dc854d08361dfc41a87bb095649f201fc3e307c22b2a017c0ab00b5001e0d8858d0fb2075a001c003077a01ec001c0030e1e001a001c0070b6600bc0018059007e011494889910092104c03540498b5a019c1c7804913e2012c93c8afe809316b4033806114f206c428f89ef24f22bea022c03f00b2001c637800303ea011432b86df080d0116003802f00b200fc0288067071e018c0248983134e01140d886ca80c7001c0178059007e014403380c9160629e45aa891b16bd014663781f500ce000c1c7805114ea2d4c32b81b117022bf42c6917f0f561b3475982651cda2c9201fc059005e001c2d984ed0e2a0e3c00191a900ce00fc4c84059800e00bc7a98063059201647a983910006019c1c78acf0f8e2d7c033806106fe2d52031c02f000e3d4c031806b80ce2c0c28189f280c70d840338b0313e60d74553405980062642017ca45000e00bc7708058806700cc4d883431365016602c89ba805f297c0178a4480bf056c40183da805f1c5400391a9098a00bc2b4805f137623647a98657142a296427c85a9145e020c51e872503720d0c02d8f7304ca1bdc0c686510d9a207c52a84e11492126c036807903522874431916880bf001c1d58c6f03260f1c0fa405d81ca49543c980cb24a5015e40d847880670d341ac8a28805f000c527400780060e3c003805f00ba00bc04981f310520d540de84f9006616cc1d48fa7080200142628035019a058c03183f520c620b441788190f6a3a2c02b923a80c72df45b88b450b7e117c0db8725242e161202bc1b7103a14cc5a440338006001c02e802f105206f402f838f21a60eec019402f80ba00bc02b806b134d015e001805f005e268c02e8007071e16cc1d490d307c63f944c6800512d2015c4ce405f800e000c2d9805d0752434c1f18fa7000a3eb47f284c5006a0d540de8f4f105a206402f80cd034216040db8b4308ed017e1af89fc80bb16cc003805f2522017201dc03b13e50186282806702be278a02fc02f0e29015e0db83f502be02bc018ce93039d001e52e800721a623bc5174007800e2912017c02f00d600c2019c9ff150249e45864031805e434c017803100660d54001810102e20f8c06e8005006a12d40b18c8a8067434c0018a51020216cc1f18fa7145e03745128355137a05c47f284b502c2292c03b83f5186a08ac64b4031805e434c0178003071e00c41d485b307c63e9c00283551fca131401a80cb0b5201844dd8f4f109220b42c081b71032279c23b4031805e000c1c78b8100c6000c517835f136d00be040802f006215ac1c78f5325a2015c5228033007e29e40d885130ff61ec43cc83ab000615ac2d98f2b00be13f496884c50b861cbc7588acf15662d5402d82eb031a2a9c8ed83a080bf067c9564033805e00ca02bc0311ea600bc001838f148a015c064805f0362144c3d7882b16063d3c37d405f94ca32dc025405797022bf42128a74807f138453c837d16b500ce0018b58806300c44f9803f006300bc04040038b62000c94887a90ad64354037805f0062019c0198057113208544cb4057806600c4033805f000615ac86a806f0f52015c5ae89350429015e019803100ae1bcc03881b1013200cc02b80030ad600c403390d500de1ea473d892d042901c602b80330062019c001856b21aa01bc2d88f2f0f52238410a405780ae) (ReplayFast.packedGroup 6 0x1fdc538406f81a200140db923b0f563acc3f78ff91ee20ef4546406ba3a648ba02bc6d3149e001401a874300060e3c5c1800701a20d1c53f89fd030a22cc28b403f807e194a024c2fb102500fe06388f0807b00fc01e84cb09a22e0a01fcb8d0fae135c5bf403980063bfa013ce071991008e03590811bb9007e083893d0023009c00883e3075200140018023003e08241f0803f122a0edc45e81c1007100fe0088005006a000c1d4892707c2082c103820d060e2cf46e390eb15a61d0c1a38495010e22d420688aa804f00441f183a9000a008c00f83b5004e230c0688007038213f41f080398416081c00f804917b22b2c0568ad2804f004400280350416081c10683e1004e0c1c59e8dc721d62b4c3a18495010e22ac2068fda804f0f8c1d4838f000a082c103801f118e034400388df0b6e06143c7803f0092056c4ee40118032081c106801107ca212c01386030be231bc7d686e480230014105820720f60a942ff8011004f031446c40118022007c013401980de015c4ef801914d2018458d8003000a07ac7d683b115f228bc0b880390736346202bc01914d201847a98b1a803301bc00c8b2100c22c6c51781b10112277c0be808d130a024c2d78057160e47e473d8b1109662c2a02bc09300c22c6c04f815b1dee45c431683f3145e3d74262855f0b5e1e6c00281b10112277c0468985018e05f4001842b0ab601dc0518b1121aa2c2c06e80a701061f0461c82e7056e015c08f40a381ca04648e2409f80c22c6c049855f145e00140d8808913be02344c280c7013e3cf40e28b0b073639ec86a8af924ce2c1c5888195163d027e0be806116361eac3d78eb31e36074c4e887bf01c62c447428b06812728bc00281b10112277c0468985018e2c5401c85ab01f10236517800500c22c6c41481f301262c5401c9087160e154458583f5019a2102044c06121a62c6a00cc019077a2c0a030c06f01122be400285cb00c228ba044c01916060ecc5908761163e499c0558a2e80df2c0c00cc067145d002e00c80890016069200ac1ed000a00d43c3400b80260054005404b8502496413c402580261d2c09f85b30ad24ac200dc3b505e9004e012895d00960234009855f0b5e01bc2e285e51e5e006c39483c90a91006e00d8940811b0234009404b802600942de89590ec216dc1df8960804f1b9c06b40218b6647e200dc0250961004e00d89490026008446d80671282001c4ac88d301ae03f200dc46d004e01bc1f680130042006c4ac89530b6647e44a183f511b6019c4a080050802434c06d80cd1146027c40488b8804f00942e585bd000e236a012c1130096009403784e52351009608983bb0026008406b80050bde045401280a305f6042a012c1150026008406b8005004e0fb42fe80250bde1a9487b80fd0b720d540b781f7022e0bec10f83af00de17141f683f109fe009401081c10a923ec439d86391159045e00280130bde3b1c2574115804217f4953410b843e042c07ac3e70b29028e00280130bde3b1c3e54027804e31bc089804b87da43dc07a88da804f009c10181e503c6012c06881a2804f045c0f88005022a01bc2e2918107da004c30080250bde43dc1f1835506263b1c013811d000e23040518000823b227c46b890d018e49a208bc11703f5042e0028877021610e208bc11501fa01bc8d484e107da43dc46d8067022e06c4471411780ce226c4848933126e075449740fd80de0fb41f880fc822b004c01080d68227236c0338940821b0fb4705855c821324f4083c06711b102461da84fd0aca06340488f950b8e170c231928e8123041c089810d06060242083c113021a024438085f5020e06342b283e5022a40a408481a6822b0f9490c81a68227024438085f5031a08d41a0811307ca486479c41138e02063411a8341021a02442fa81070aca16dc27e86d107820afc16691d1062a145c28a8f811f56056413b8fe30a76044c001800513a621bc39d830c822717d4380818d046a0d041e091d110060f3c947410d81220bfc2db856509fa118c948928f0e0241cc3238ee6812f0e8c1cb839d1475024611b8091000615940c687010bea041c1a0837323a2145c0d48f390e860f8c08985c90b2245140fd85650b6e025c09d810c82270244380818d0bea0d041b991d11e720f8c2b28803000613f42a386470915024638085f50be6041c0c6856509fa1b4411b834102263e5483a854702e6109c048838512fd02462fc85f70aca16dc27e907b054a024420685150e7605a479441138e02063411b8341000a2ee460e8c01070a3b3a083c18d0b6e041a088c4ef03de13c2087ca3d072e28ba086c49d1f55041e2b2810682170b0c16082ec821344e41a0410782d61422082c8670a49040e1ae8ab881ff16d420640f983623fc484440f78cc21ce2051c0a3064e0c6469440f5800e2562077c725064503862cb859320ea203a06cc5ab1e9e058c74a40d590963c1c48240cf8cc24972060c00307d102fe0478a88816327845a6407d8ec20d245904017863a3572003c0ab000e0d5406885cb077a02fc04781b101aa005c2a7895b174e172c05f81bb1406058c068808f0a96169c00b89e109f60fac3b6851d0f5a049402d8b91108a01f441e8b7880fb136c228818d0ade01f2047c08f151902ae1d7800706aa038405581b10162030400280e70f56)) (q (ReplayFast.packedGroup 6 0x29c1aa40b581860062045c15d0031006e869801b1375014e1af8018806b001400c8a5b0746000448f8035077a2e8a01ac91f07522d3452d801900a6016c077803480a70ed448f403587762a22014c029006a0a5c14a8bee806b306414e8be6802f0ea41f183e1016a0ed41f18005075200d400180b90016022c05f801702e2014c50d408b800a022c01a40b9876a0f84002803507520f8c05f80b9017602f205fc3ad0d8a00da05ec3e317a22f4c0028035002e357418f8d6b0e861cf43a290cd112902ee156832b065a0c6c44e8f071b3e1d0c6d040b99ab60cac18d8376816b001485d87e910261082029c005006a014c16440ad893e0022009c01301c102ae00980e8814f004c38b409f80260d9a04ac013200d024e0098fd88097004c95940458026203a016c013187d009e0098f2c802b004c737401185fe07cc060400b802a004418081ed07d20ed40088b6d00120c040058565139e15bc29681ed075216e4002802d21a60254025809f20060b7c1d68ee7249e0eec16882dd251605fc0a38481091e1684391873d004e253c59d402786aa00140138355227a02fc058805b000e16ac5d28b77008a2e3a005c013002207b4005809506022db402592890c26061c16e80d302fd00b6008809506022db402581ed200615c473b871f1ec2061c4a786df21720b4401640118126434c55b8011000e029a008d0d30126005400880a7077a1b4443880aa80a71b4436f92670f9e035438c80530dea0412055c013000a0e8c27e800100a64a1c36f809910ce43dc0248f490e3210541b340a781262872051c37506e6242a04fc52b0a7206aa049c2ff03da0fa40028035076a022e1a2805a806f00dc1958a6e802f022c19580168117345c18d8d0e806f00dc6914083810626bc5fb408386360cb46124057952e0cbc026caab101901262968868805b001483d83e3095d008e3e5874300460cb41978988804f1b3c3888e1e8013020c00283e300ae009c051804d075238dc004402795b2030c369800501060f8c02b802721de0022013c3a900ae0cdc75b809f06aa024c0458ad900060014013800702c6203406681b316da27ea013c057000a00b479080830116012404f8355004e0ef416b83e30006029c562913c814f10f40a081a512c5027e04580571e42146a013c09f151e009c2838a90813f0a6c15388fe81270f8c02b821b001a08742f58083000a4a9c004404980ae027c1d480488117015c3e982fb00260f8c02b90770aaa00343e9801f001e022c049873d0e8a0ea402189550006027c76082930d160eec16b81c10282198c4268bda813f0f8c0028009010501c604f80a7063a01c469940a79536331204fc5ed05360a9c18e8cd08127030c56c40838752004c1f18057010641dc2aa800d0fa6007c007808b0086255456c802d1d7a0bec8e38005011a0b5c21e814112cd020e1d4809315b2015c0168083076a3ada049c3a9005a015c56c804d0146037c2418e63000a024c953809e8147273c36884448127015c17d89ea811b024c18e808c8107020c197831d1c85027e049831f1c7633bc14c8e228127389c66f82991c2102362f68d388107355418f8d4680f32ea471382ab19bd015e56c80538752015c029803d005a03745668315057a1b243a485b7055e0bfc002888b065e37c202bc053007a08b42fd8acd2575014e01e8053076a2512029c02d00ae001201ec02d000a00f4029805781ea1f2a029c03d005a00148728dc706360c7c18e8df111160abc20b80b501721cf45268be517ea0a6c5f4403d807a3b04016800507c20f8c3a2873d00ae014c03c8acd016e0eec0e08bd10fb501e6002806f97520c744484053800a0f8402b8ec11396281c02985a1017a0eec945405780ae272c03780790572216a03cc31b1c4d01be1558a2280af289c4ea405397ce24745d8403d9d8200b400183e300ae16dc3a4868d0176014c161803c80af021c4e5802d000a015c035c0790ea5015e04389cf05261a2c1f18ec100060b0401ec2ff236a198c01e887280a721b4002402d800a0ea439f87470e8600d4016868721e239d4760847d0d4a251c4c08eb1142d00b61da83a9210a0c4401683e30e861d1c39f805707c2001401a808707c6022402980dd055e14fc79a88c480af474c427907080a700140438089040a1e02016c05300ae00b41f18005006a1d0c311800300d60c842a18103141501ae38c813f25fa3c9a029c0572176001401a87430752421418883e100a5015e1d4908500ae0ed41884057876a00b402b8005006a1d0c3a38083019a01ac0374083800626e41a38a3480d7428c8e9806b06aa058c406406f85f6014e00280871e260222016c3a900de014c31590710d4a3fcc006800f07761a143a187470e7e000c0e08947011a3b2c29b802d010502362e3853d01071c6c89e405380a60ea484283b50622001401a87430106285c23e408381060ea484283b50622001401a874307c20222041c053075242141da8311000a00d43a182af010d014e00983e30e861d1c39f801f01062314029808d01ba148c79a408d8e8e1d0c39f800501062314204868700d601bc1d49085076a0c4401a8a3d00b60c1c1f08b3c81132ccc59e408380de001401a83b512fa016a037c3b500b61d1c3a1800700d6015c1d49085076a0c440688005006a0e3c043815b00de) (ReplayFast.packedGroup 6 0x18c38c84db0e4100be4b8882514aa168c2a584f90b9616ec524883d09b2210c0bb8eb3110620c40d7858303b21d6c20c80e30d4e130425484f6804b001c5178013076a016c003897c8043004c0088061076a001c46c85cb227a02642b1880321ee499c5598e5f021a008401e4007800a02d400980110b960004009801100c2007c00480d1000e0ed402d85cb0752008404780b1064601f43928ba6804313f436f856310ce01247a4809900da027a009c07f002629145818025167e1c941cc81b70042172c2d380d114f20c8c2be928f00b627cc13284630d9a4c145af402580262c0c522807f0e5e00bc02d802501a229e40d881851cd21d843dc8b690f5a00e45af854b18e20ca42c640398b6e200c36f815b0e9a0e3c3fb402f802601fc01780131606291401c89f3004a034453c88f905922d7a01cc0131606291401d86cd00721b7c5af802502c62e5c068882f14f21ed40d887ed0b1900ee012826501d900e6947801b8b96006a017cb690ec20092009c07f00261d9401d401380fe1d940098034804b0044010c035003700ec009c01b00fe004c52281d10202000c0bd84c500422d6426e8b5b24aa1eac413802500721d2c3978489167e00148cb877d0b5600c2012c10103a205ec26e8b5b01ca39ec5aa84c50b660424001802500623eb436f8ad5007e07d4040802f00e61d3c02d8091002900963668a450b561534286816300310086080801b03a205ec26285b300fe004c52281b1000603242d680210d9a009401884f900821a4c3a78723103e2d6c2708b5520320062020c0c9098a03cc7d791fb16b500960e88a4503621b34012810102f616cc08480030dbe00fc017874f0d26010407991e8805f0114048802e8083074452281b10d9a00942d9846d1e6e04040bd81110dbe02042b580030b861cec20580190dbe13f43f680c908ca1c4402d8ce7031a108c7384025820201a40fa80fb0049008608081d102f6291400180390e961cbc3498b3f01e62d6c2708b55004201a40fa8631004b3eb40184021948a0324010808100721cbc59f80030e961cac2cb85c30ad60064017851907320634851862b23b642ca010c10900060092009c1d1021204040338763010231bc02781f5006200845278013003100868d484c50ad216cc03380031cf613745248a5501ca49543c99057143a033c012802d0e5a4aba009d1a9098a15a42d980670006008452483f50686016c0c68f7304ca18843668013122e1d3c41686931032205423c4021a352131403384e114aa0174002401b8042019c00d806906b20062010ca4514f201040108a37148a3d4c034805102be16ac0e380530f5d01460db8b3f07860142029ca45010220ac7a78018804300847a989f2804315a452280410b5613e403f85bf0aa2057c0298b551cf62d640108b5b0996117c03a866906c2016c376818100ee3c6c415877f00aa3f8405740778192000c3d788171e7a11ec0db8693167e16cc7f64075899629140af85ab02021acc03a80770f2e0ba486b40778aa220ac1a888470a19014e0af85690b5610ac0298b5b21aa2d6440380c912a213542338581102e11da029c07702be154427c84cf0836014c02d86f70e361b34235882d0ce63bcc7b140538b7e1bb40c08edb0f7d01060188041009f3d742d7800310061b7c87b80390e96013c396848908124102020c5af1e5e010201fc0031c161b8c8cb403b802200d401d871500fe00fc0298a7901d600c2029c4f90b7e00fc5228a7903d214cc7cd908716b62d54403841b072202047a98069015e0f34413811b00b500fe0338763142a0e44040403b80fe1c5401d803f00623b84034801911f20d64522403b810216cc3b19291007500fe0508004806329640338b5e80373d4c50a4011806a004400280030036022c01f80dd21a6029c0298ca703d600c400c815d192a05c47ae835d14c20de405c403180a6006c008808b21a6029c01880dd0006001401f8ca703d6434c00c815d06be02cc64a87ab02e23acc7d982c9017600847564053803602d400240318022001405a89a11142000c2d980310c4602f42af8053242601143a640bd800a00fc00180dd21a60d540af8171192900c62d9800500061d2c56b86cd131606dc029835502be00c423540538dbe014a053c01101160374002803f0036000c4b389fd017a0d542d980a7138e07ac1d88fe513da27dc207839b1241029e4fe80050362029c500802113ee294c4a840bd93fa259c7d681eb138e02f47598e6d0da502f60d885ad000a1eac5d98018814f1abc079837d01ca1e4c1588f4c8117006c00887a91cf6022c0538a1112ce27dc5078559017a157c86a843b1402271c0d883090da502f600d87a9014e022c37d8a0f002202f41dd89c6817b259c00280c70362036400c40b587460062053c08b1cf6006c00280a7016a006405dc17d02ba02cc1af87af03be2de205ac0050036029c04587a90032057405987af105602d42af843b01730d7c54540b5800a00641d180030df605c47a78d1903d62a2a053c08b0022014e02989aa8117006c00880a7135a3fbc0f58977036239ec4cd87df134a106c3d489670ab6022c0028019074602d429481c906aa15d4931841d00b502d64b387ab1d664222053c5b11f6a13147f781eb0fbe1ea400d8005000602d445b89c71402495400c87ab01ce))) (q (q (ReplayFast.packedGroup 5 0x1d43a2827904f643d4037401d8752005c00485b900ee01e403e801d00d60af436a874880d70064035807100c501f61d480090b723b0400b8079093e01dc00c8041076a0a4c7a380250bd617ec372851100c501e62dc80771d8202dc11680410bd617cc2fd82d11e8e09ec13c86e5114a4ba473840779d823c8434a849f016e38da03ac019010e00f4035401b80ae010c00d40738066167a01cc0391e0101c600e89cf1dca1fe201fc58f0b9d00ce01f857100661c6a037c8a509310176307805c809705542068ef080930064001878900960f0c024406d8756000c1e4928e80d307e4565402f805e0062016c02d148e0d24519406393aa01bc156831b00f10176218863700ba1962013c627004e1c22030c571019d017e033805f08b10176218885510b220043c2867b0196027202bc0550e52007c2b486f30e3e1edc8068c4b0d0202aa02ac00311cd014e0098000809f014c0278baf065e2efa029cbcd065e30ca027c2b317960cbc60f404d80ae2a5c026804f05320c74714404f80ae203418e8ce080870ef4003400d801a41c2016c35b009d003e1eb802c8017003c0298555008625543e9801920ee081c3a1805d00aa0234347800a80bb01843a2873d0e86014c4aa907700aa0064046805d07021684611831d179d01863a2874300a63c844aa801920ee3af41d5808d1d8202b202ecc21063a2f32007c0530aaa00344aa801900060e3c83b86cd0e860174046806900c6018400792a680c3013c0528b670096291c53d86d103624c145b0405d80063af414483a916c5014e02e80610aaa010c3e982d100a60a02030c6930aaa0034030406986ea0ed41d5406380320d2402d83cf000d01861ba800f052501763498955003241dc317807100ab0dcc75e404f80ce0d0c51c404b948e03445b3400f8e8a15540068041001e2554347909d0da22acc4a38381009e012a029c7450aaa1a4c3e982070dae0254347869500120a441d5405187923b02027c3bb0381012e0258003075607e41c08420809706fc1d54013812e004c1cd8393145901261ad8349164e0344519404586ea0eaa020c3830d1900fe3798006807b1d247a385b7055d00ee01d832d0636309a01dcbf9063e2fb201cc3c9000d00ce00f804b000d00be15a8082805b00d43b38080804b0dec4a2402180963d6a009ca2b00ce2bda008c033136a28b41a38a32801703dc0164007802600442e583b500b6001c52f802106aa009400583bb12e228540c2913d104a295401780010752005c51e80390372232a017c061001625c41dd8a15076a016c4128a55030a1bb4002810f0e5e00bc01c8345143900e604d86692586) (ReplayFast.packedGroup 4 0x140bd800a803b000c029401780060014006802915c6171c394833b092e0f2c009848f0b72076c2ec8008801b241c00283cf001a006400180a90059003600f8055010a1a84013400b83f6000c57640098002000e0038039000601ec002800b001a00641dc80170012474c75c804c80131ca401c800300f600140058f470011005e3948039000601ec002800b0012428c7a34003800a000c01c800d07560f8c564800307560f8c00c803700060eac01280090b72011c00e873f092a012c00b81530045007601280030072003400c803d003a2cea012c03900060eac1f1800d095d000e00183a9006601b2011c039001a006403a80890076020c24b4003875200e40068023000601a4012817107960b2402440258072008c05180188047008c00c8743004a08147788f1300760192012c74312320062011c00d007200641d4802302e20b241e080a4803b1cac8e8401782da03fc0ba400d800a0dd41d5800d05f6005a006c045003a1cfc3a387431e2e0094006847c804b007400c87470e863c5c01792e5076a009401d401d807e010400e83a9001600640398063076a1b1201fc041003a00cc00f801906ea3b0400b82c90b0e00fc38c817100121994330804f012501064f485eb209e0dd400e83b5004a0b4476080b7008200cc00b82c90012)) (q (ReplayFast.packedGroup 3 0x12000c0050086003c2dc8009002e001c00f8729201e03c400680150016312c324801307960f14000838700a2251c3d1400180861c1400091d31e4242ec0158955047601840fc800300360a8c645805f0021003e0038023001e15b4010400f801e0092010c01f0041008e01180258012009400c4023800e002401a800f008603c40338a4f006229240118018804b010c3f68a4480470164199894c8037328c6c18d6d00ba3142001c0030b39005e00181dc801b000c8dd400b80061d32000c007077a000c002800d06762b8c24783cf0016005c00180010792004a00bc01b086a0292005c003002e0034571833b091e) (ReplayFast.packedGroup 1 0x383cf0002001c02b800300b60d2400c400380860202000c04300024a3c1e48043003a))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok28986 : (runProg 6 (evenMask 217) (s28986,get4 s28986 0) p28986).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H1_R1_H4_R1_H1_R1_H1_R1.H4 := by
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
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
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
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z148 := (m.upC 3 0 [2, 7, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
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
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z205 := (m.upC 4 0 [6, 0, 12] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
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
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z388 := (m.upC 7 1 [6, 15, 39] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z692 := (m.lowC 13 0 [12, 15, 9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z695 := (m.lowC 13 0 [12, 15, 5, 29, 45] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z697 := (m.lowC 13 0 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z808 := (m.upC 15 1 [14, 11, 7] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z811 := (m.upC 15 1 [14, 7, 31] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z825 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z826 := (m.lowC 15 1 [14, 13, 11, 31, 47] (by decide))
  have Z827 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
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
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1318 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1319 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1320 := (m.upC 25 0 [27, 29, 57] (by decide))
  have Z1321 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1322 := (m.upC 25 0 [27, 17, 57] (by decide))
  have Z1323 := (m.upC 25 0 [27, 9, 57] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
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
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1659 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1748 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1752 := (m.lowC 33 0 [32, 35, 37, 41, 49] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1769 := (m.upC 33 1 [35, 37, 49] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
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
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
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
  have Z1943 := (m.sepC 37 (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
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
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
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
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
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
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2586 := (m.upC 50 0 [48, 54, 58] (by decide))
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
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2692 := (m.upC 52 0 [54, 48, 60] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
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
  have Z3056 := (m.upC 59 0 [58, 57, 27] (by decide))
  have Z3061 := (m.upC 59 0 [58, 51, 27] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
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
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3213 := (m.upC 62 0 [63, 60, 54] (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3343 := (m.bitC 2 2 (by decide))
  have Z3345 := (m.bitC 2 3 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3405 := (m.bitC 8 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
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
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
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
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3978 := (m.poolC true [7, 13] [16] 1 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4034 := (m.poolC true [7, 55] [16] 1 0 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4106 := (m.poolC true [11, 55] [16] 1 0 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4158 := (m.poolC true [13, 37] [16] 1 0 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4162 := (m.poolC true [13, 38] [16] 1 0 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4298 := (m.poolC true [19, 55] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4318 := (m.poolC true [21, 25] [16] 1 0 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4354 := (m.poolC true [21, 55] [16] 1 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4454 := (m.poolC true [25, 55] [16] 1 0 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4497 := (m.poolC true [26, 55] [16] 0 0 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4499 := (m.poolC true [26, 55] [32] 0 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4650 := (m.poolC true [38, 41] [16] 1 0 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4718 := (m.poolC true [55, 62] [16] 1 0 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5133 := (m.poolC true [13, 26, 47] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5183 := (m.poolC true [13, 47, 55] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5589 := (m.poolC true [25, 26, 35] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5834 := (m.poolC true [37, 55, 62] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5966 := (m.poolC false [3, 15] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7044 := (m.poolC false [6, 9, 29] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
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
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7366 := (m.poolC false [15, 29, 53] [] 0 0 (by decide))
  have Z7367 := (m.poolC false [15, 29, 54] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
  have Z7383 := (m.poolC false [15, 39, 51] [] 0 0 (by decide))
  have Z7388 := (m.poolC false [15, 51, 53] [] 0 0 (by decide))
  have Z7390 := (m.poolC false [15, 51, 57] [] 0 0 (by decide))
  have Z7393 := (m.poolC false [15, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  intro h16 h28 h56 h64 h78 h86 h87 h90 h92 h95 h120 h126
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u28 := posOk (f:=f) (i:=28) ((cell (p:=z) (x:=27) (s:=0) (by decide) (by decide)).mpr h28)
  have u56 := negOk (f:=f) (i:=56) (fun eq => h56 ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u31 := (R u95 Z1572 95)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u62 := (R u126 Z3158 126)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s28986 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3633,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R Z5038 u56 56) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1755,Z6404,Z1755,Z1755⟩,⟨(R u113 Z2518 113),Z7536,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z164,Z3875,Z164,Z164⟩,⟨(R Z1040 u92 92),Z5289,(R Z1040 u92 92),(R Z1040 u92 92)⟩,⟨Z1973,Z6870,Z1973,Z1973⟩,(R u113 Z2708 113)⟩,⟨⟨Z353,(R (R (R Z4356 u56 56) u86 86) u120 120),Z353,Z353⟩,⟨Z1244,(R Z5612 u90 90),Z1244,Z1244⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7098,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,(R u107 Z3045 107)⟩,⟨⟨(R u43 Z522 43),(R Z4812 u86 86),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1500,(R (R Z5824 u56 56) u120 120),Z1500,Z1500⟩,⟨(R u45 Z2310 45),(R Z7323 u16 16),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3351⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3683,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R (R Z934 u86 86) u90 90),(R Z5087 u78 78),(R (R Z934 u86 86) u90 90),(R (R Z934 u86 86) u90 90)⟩,⟨(R u107 Z1819 107),Z6518,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2550 113),Z7625,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z190,(R (R Z4034 u56 56) u120 120),Z190,Z190⟩,⟨Z1102,Z5375,Z1102,Z1102⟩,⟨Z1995,(R Z6918 u16 16),Z1995,Z1995⟩,(R u126 Z2768 126)⟩,⟨⟨Z380,Z4520,Z380,Z380⟩,⟨Z1312,(R (R (R Z5649 u56 56) u90 90) u120 120),Z1312,Z1312⟩,⟨(R u43 Z2216 43),(R Z7185 u16 16),(R u43 Z2216 43),(R u43 Z2216 43)⟩,(R (R Z3104 u92 92) u128 128)⟩,⟨⟨Z606,(R (R Z4879 u56 56) u120 120),Z606,Z606⟩,⟨Z1533,(R (R Z5863 u56 56) u120 120),Z1533,Z1533⟩,⟨(R u109 Z2328 109),(R Z7351 u16 16),(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3412⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3756,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z992,(R Z5150 u78 78),Z992,Z992⟩,⟨Z1873,(R Z6732 u16 16),Z1873,Z1873⟩,⟨(R u113 Z2604 113),Z7703,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z247,(R (R Z4140 u78 78) u90 90),Z247,Z247⟩,⟨(R u87 Z1177 87),(R (R Z5435 u86 86) u90 90),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2047,Z6950,Z2047,Z2047⟩,(R u49 Z2902 49)⟩,⟨⟨Z400,(R (R Z4576 u56 56) u120 120),Z400,Z400⟩,⟨(R Z1410 u92 92),Z5714,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2238 107),Z7234,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R u126 Z3201 126)⟩,⟨⟨(R Z665 u78 78),Z4926,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R u95 (R u87 Z1609 87) 95),(R Z6108 u16 16),(R u95 (R u87 Z1609 87) 95),(R u95 (R u87 Z1609 87) 95)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7402,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3467⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3813,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1008,(R (R Z5204 u56 56) u120 120),Z1008,Z1008⟩,⟨(R u45 Z1905 45),Z6784,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z2663⟩,⟨⟨(R (R Z299 u78 78) u86 86),Z4214,(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u87 Z1193 87),(R Z5498 u86 86),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2080,Z6990,Z2080,Z2080⟩,Z2986⟩,⟨⟨Z475,(R (R Z4720 u56 56) u120 120),Z475,Z475⟩,⟨(R u28 Z1430 28),Z5776,(R u28 Z1430 28),(R u28 Z1430 28)⟩,⟨(R u107 Z2270 107),(R Z7300 u16 16),(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u64 Z3270 64)⟩,⟨⟨Z808,(R Z4988 u90 90),Z808,Z808⟩,⟨(R u95 Z1653 95),(R Z6280 u16 16),(R u95 Z1653 95),(R u95 Z1653 95)⟩,⟨(R u49 Z2495 49),Z7440,(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3545⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3641,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R (R Z5047 u56 56) u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1771,Z6422,Z1771,Z1771⟩,⟨Z2522,Z7572,Z2522,Z2522⟩⟩,⟨⟨Z172,Z3885,Z172,Z172⟩,⟨(R Z1063 u23 23),(R (R Z5303 u56 56) u120 120),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1981,Z6892,Z1981,Z1981⟩,(R u113 Z2718 113)⟩,⟨⟨Z359,(R Z4432 u90 90),Z359,Z359⟩,⟨Z1275,(R Z5622 u90 90),Z1275,Z1275⟩,⟨Z2176,Z7140,Z2176,Z2176⟩,(R u28 Z3061 28)⟩,⟨⟨(R u107 Z545 107),(R (R Z4845 u56 56) u120 120),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u95 Z1507 95),(R (R Z5839 u56 56) u120 120),(R u95 Z1507 95),(R u95 Z1507 95)⟩,⟨(R u109 Z2314 109),(R Z7328 u16 16),(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3372⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,⟨(R Z959 u23 23),(R (R Z5115 u78 78) u90 90),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1833,Z6580,Z1833,Z1833⟩,⟨(R u113 Z2554 113),Z7641,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u1 Z195 1),(R Z4072 u90 90),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1106,(R (R Z5386 u56 56) u120 120),Z1106,Z1106⟩,⟨Z2008,(R Z6925 u16 16),Z2008,Z2008⟩,Z2801⟩,⟨⟨Z385,Z4536,Z385,Z385⟩,⟨(R u28 Z1320 28),(R (R Z5668 u56 56) u120 120),(R u28 Z1320 28),(R u28 Z1320 28)⟩,⟨(R u43 Z2225 43),Z7191,(R u43 Z2225 43),(R u43 Z2225 43)⟩,(R u126 (R u109 Z3134 109) 126)⟩,⟨⟨(R Z615 u92 92),(R (R Z4894 u56 56) u120 120),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u126 Z1549 126),(R Z5966 u16 16),(R u126 Z1549 126),(R u126 Z1549 126)⟩,⟨(R u45 Z2334 45),(R Z7366 u16 16),(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3434⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3763,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z996,(R (R (R Z5161 u56 56) u78 78) u120 120),Z996,Z996⟩,⟨Z1879,Z6755,Z1879,Z1879⟩,⟨(R u113 Z2614 113),Z7778,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z262,(R Z4148 u78 78),Z262,Z262⟩,⟨(R u87 Z1181 87),(R (R (R Z5450 u56 56) u86 86) u120 120),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2051,Z6964,Z2051,Z2051⟩,(R u113 Z2937 113)⟩,⟨⟨Z405,(R (R Z4636 u56 56) u120 120),Z405,Z405⟩,⟨(R u28 Z1417 28),Z5735,(R u28 Z1417 28),(R u28 Z1417 28)⟩,⟨Z2242,Z7246,Z2242,Z2242⟩,(R (R u126 Z3205 126) u128 128)⟩,⟨⟨(R Z694 u16 16),Z4936,(R Z694 u16 16),(R Z694 u16 16)⟩,⟨(R u95 (R u87 Z1613 87) 95),Z6182,(R u95 (R u87 Z1613 87) 95),(R u95 (R u87 Z1613 87) 95)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7414,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3493⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3825,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1019,(R (R (R Z5243 u56 56) u90 90) u120 120),Z1019,Z1019⟩,⟨(R u109 Z1930 109),Z6809,(R u109 Z1930 109),(R u109 Z1930 109)⟩,Z2674⟩,⟨⟨(R Z323 u23 23),Z4236,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1212,(R Z5589 u90 90),Z1212,Z1212⟩,⟨Z2088,Z7005,Z2088,Z2088⟩,(R u43 Z3005 43)⟩,⟨⟨Z489,Z4748,Z489,Z489⟩,⟨(R u28 Z1439 28),(R (R Z5783 u56 56) u120 120),(R u28 Z1439 28),(R u28 Z1439 28)⟩,⟨(R u107 Z2274 107),(R Z7304 u16 16),(R u107 Z2274 107),(R u107 Z2274 107)⟩,Z3317⟩,⟨⟨Z812,Z5004,Z812,Z812⟩,⟨(R (R Z1677 u92 92) u128 128),Z6304,(R (R Z1677 u92 92) u128 128),(R (R Z1677 u92 92) u128 128)⟩,⟨(R u113 Z2506 113),Z7456,(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3555⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3656,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,(R (R Z5053 u56 56) u120 120),Z904,Z904⟩,⟨Z1779,Z6438,Z1779,Z1779⟩,⟨(R u49 Z2526 49),Z7584,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z181,(R Z3980 u78 78),Z181,Z181⟩,⟨(R u87 Z1083 87),(R Z5346 u90 90),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1986,Z6905,Z1986,Z1986⟩,Z2731⟩,⟨⟨Z366,(R (R (R Z4456 u56 56) u90 90) u120 120),Z366,Z366⟩,⟨(R Z1302 u90 90),(R (R (R Z5634 u56 56) u90 90) u120 120),(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2201,(R Z7174 u16 16),Z2201,Z2201⟩,(R u64 (R u28 Z3070 28) 64)⟩,⟨⟨Z559,Z4860,Z559,Z559⟩,⟨Z1520,(R (R Z5847 u56 56) u120 120),Z1520,Z1520⟩,⟨(R u109 Z2319 109),(R Z7336 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3716,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u87 Z968 87),(R (R Z5124 u78 78) u90 90),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1853,Z6592,Z1853,Z1853⟩,⟨(R u113 Z2558 113),Z7656,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u1 Z206 1),Z4098,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1110,(R (R Z5404 u56 56) u120 120),Z1110,Z1110⟩,⟨Z2018,Z6933,Z2018,Z2018⟩,(R u87 Z2828 87)⟩,⟨⟨Z392,Z4558,Z392,Z392⟩,⟨Z1325,(R (R Z5689 u56 56) u120 120),Z1325,Z1325⟩,⟨(R u107 Z2229 107),Z7206,(R u107 Z2229 107),(R u107 Z2229 107)⟩,(R u109 Z3143 109)⟩,⟨⟨(R u45 Z622 45),(R (R Z4908 u78 78) u90 90),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u95 Z1601 95),Z6042,(R u95 Z1601 95),(R u95 Z1601 95)⟩,⟨(R u109 Z2357 109),(R Z7378 u16 16),(R u109 Z2357 109),(R u109 Z2357 109)⟩,Z3455⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3773,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u28 Z1000 28),(R Z5169 u78 78),(R u28 Z1000 28),(R u28 Z1000 28)⟩,⟨Z1884,(R Z6766 u16 16),Z1884,Z1884⟩,⟨Z2628,Z7784,Z2628,Z2628⟩⟩,⟨⟨Z272,(R Z4162 u78 78),Z272,Z272⟩,⟨(R u95 (R u87 Z1185 87) 95),(R (R (R Z5477 u56 56) u86 86) u120 120),(R u95 (R u87 Z1185 87) 95),(R u95 (R u87 Z1185 87) 95)⟩,⟨Z2058,Z6971,Z2058,Z2058⟩,(R Z2968 u62 62)⟩,⟨⟨(R u65 Z434 65),(R (R Z4678 u56 56) u120 120),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u28 Z1421 28),(R (R Z5749 u56 56) u120 120),(R u28 Z1421 28),(R u28 Z1421 28)⟩,⟨(R u43 Z2246 43),Z7262,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u126 Z3209 126)⟩,⟨⟨Z724,(R Z4960 u86 86),Z724,Z724⟩,⟨(R u95 Z1617 95),(R Z6234 u16 16),(R u95 Z1617 95),(R u95 Z1617 95)⟩,⟨Z2479,Z7421,Z2479,Z2479⟩,Z3500⟩⟩,⟨⟨⟨Z148,Z3845,Z148,Z148⟩,⟨Z1027,(R (R Z5264 u56 56) u120 120),Z1027,Z1027⟩,⟨Z1956,Z6833,Z1956,Z1956⟩,(R Z2679 u120 120)⟩,⟨⟨Z333,Z4266,Z333,Z333⟩,⟨(R Z1222 u23 23),(R (R (R Z5594 u56 56) u90 90) u120 120),(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨(R Z2098 u120 120),Z7044,(R Z2098 u120 120),(R Z2098 u120 120)⟩,(R u107 Z3028 107)⟩,⟨⟨(R (R Z508 u78 78) u90 90),(R (R (R Z4764 u56 56) u78 78) u120 120),(R (R Z508 u78 78) u90 90),(R (R Z508 u78 78) u90 90)⟩,⟨(R Z1490 u31 31),Z5799,(R Z1490 u31 31),(R Z1490 u31 31)⟩,⟨(R u107 Z2278 107),(R Z7309 u16 16),(R u107 Z2278 107),(R u107 Z2278 107)⟩,Z3321⟩,⟨⟨Z822,Z5015,Z822,Z822⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6316,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2510 113),Z7484,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3675,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R Z5078 u78 78),Z908,Z908⟩,⟨Z1784,Z6458,Z1784,Z1784⟩,⟨(R u49 Z2530 49),Z7600,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z186,Z4010,Z186,Z186⟩,⟨Z1098,Z5358,Z1098,Z1098⟩,⟨Z1990,Z6911,Z1990,Z1990⟩,(R Z2757 u56 56)⟩,⟨⟨(R Z375 u16 16),(R (R Z4498 u56 56) u120 120),(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u28 Z1308 28),(R Z5642 u90 90),(R u28 Z1308 28),(R u28 Z1308 28)⟩,⟨Z2205,(R Z7179 u16 16),Z2205,Z2205⟩,(R (R Z3100 u92 92) u128 128)⟩,⟨⟨(R Z587 u16 16),Z4867,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1525,Z5856,Z1525,Z1525⟩,⟨(R u109 Z2324 109),(R Z7341 u16 16),(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3395⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3735,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z986,(R Z5135 u78 78),Z986,Z986⟩,⟨Z1862,Z6716,Z1862,Z1862⟩,⟨(R u49 Z2586 49),Z7680,(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨(R u65 Z227 65),(R (R Z4108 u56 56) u120 120),(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1114,Z5409,Z1114,Z1114⟩,⟨Z2041,Z6940,Z2041,Z2041⟩,(R u87 Z2832 87)⟩,⟨⟨Z396,Z4572,Z396,Z396⟩,⟨(R u28 Z1362 28),Z5701,(R u28 Z1362 28),(R u28 Z1362 28)⟩,⟨(R u107 Z2234 107),Z7223,(R u107 Z2234 107),(R u107 Z2234 107)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u45 Z634 45),(R Z4916 u78 78),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u95 Z1605 95),Z6056,(R u95 Z1605 95),(R u95 Z1605 95)⟩,⟨(R u126 (R u109 Z2363 109) 126),(R Z7388 u16 16),(R u126 (R u109 Z2363 109) 126),(R u126 (R u109 Z2363 109) 126)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3799,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u28 Z1004 28),(R (R (R Z5179 u56 56) u78 78) u120 120),(R u28 Z1004 28),(R u28 Z1004 28)⟩,⟨Z1888,(R Z6773 u16 16),Z1888,Z1888⟩,⟨Z2652,Z7791,Z2652,Z2652⟩⟩,⟨⟨(R Z295 u78 78),(R (R (R Z4174 u56 56) u78 78) u120 120),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u95 (R u87 Z1189 87) 95),(R (R (R Z5490 u56 56) u86 86) u120 120),(R u95 (R u87 Z1189 87) 95),(R u95 (R u87 Z1189 87) 95)⟩,⟨Z2067,Z6978,Z2067,Z2067⟩,Z2975⟩,⟨⟨(R u65 Z449 65),(R (R Z4696 u56 56) u120 120),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u28 Z1425 28),(R (R Z5764 u56 56) u120 120),(R u28 Z1425 28),(R u28 Z1425 28)⟩,⟨(R u43 Z2250 43),(R Z7294 u16 16),(R u43 Z2250 43),(R u43 Z2250 43)⟩,Z3222⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z4981 u90 90),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨(R u28 Z1636 28),(R Z6248 u16 16),(R u28 Z1636 28),(R u28 Z1636 28)⟩,⟨(R Z2485 u128 128),Z7429,(R Z2485 u128 128),(R Z2485 u128 128)⟩,Z3517⟩⟩,⟨⟨⟨Z160,Z3861,Z160,Z160⟩,⟨(R Z1036 u92 92),(R (R Z5273 u56 56) u120 120),(R Z1036 u92 92),(R Z1036 u92 92)⟩,⟨Z1966,Z6852,Z1966,Z1966⟩,(R u49 Z2688 49)⟩,⟨⟨Z341,(R (R Z4320 u86 86) u90 90),Z341,Z341⟩,⟨(R Z1227 u56 56),(R (R (R Z5604 u56 56) u90 90) u120 120),(R Z1227 u56 56),(R Z1227 u56 56)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z7056 u16 16),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,(R u107 Z3037 107)⟩,⟨⟨Z512,(R (R Z4795 u56 56) u120 120),Z512,Z512⟩,⟨(R u95 Z1496 95),(R (R Z5811 u56 56) u120 120),(R u95 Z1496 95),(R u95 Z1496 95)⟩,⟨(R u45 Z2301 45),(R Z7316 u16 16),(R u45 Z2301 45),(R u45 Z2301 45)⟩,Z3327⟩,⟨⟨(R Z826 u78 78),Z5026,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨Z1748,Z6344,Z1748,Z1748⟩,⟨(R u113 Z2514 113),Z7532,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3602⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3635,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z849 1) 49),Z5042,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1756,Z6406,Z1756,Z1756⟩,⟨(R u113 Z2519 113),Z7567,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨Z165,Z3880,Z165,Z165⟩,⟨(R Z1041 u92 92),(R (R Z5294 u56 56) u120 120),(R Z1041 u92 92),(R Z1041 u92 92)⟩,⟨Z1975,Z6871,Z1975,Z1975⟩,(R u113 Z2712 113)⟩,⟨⟨Z354,(R Z4366 u86 86),Z354,Z354⟩,⟨(R (R Z1253 u86 86) u120 120),(R (R (R Z5613 u56 56) u90 90) u120 120),(R (R Z1253 u86 86) u120 120),(R (R Z1253 u86 86) u120 120)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7109,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3047⟩,⟨⟨(R u43 Z530 43),(R Z4828 u90 90),(R u43 Z530 43),(R u43 Z530 43)⟩,⟨Z1501,(R (R Z5828 u56 56) u120 120),Z1501,Z1501⟩,⟨(R u45 Z2311 45),(R Z7325 u16 16),(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3353⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3684,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z936,(R (R (R (R Z5098 u56 56) u78 78) u86 86) u120 120),Z936,Z936⟩,⟨(R u107 Z1827 107),Z6520,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2551 113),Z7628,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z191,(R (R Z4036 u56 56) u120 120),Z191,Z191⟩,⟨Z1103,Z5376,Z1103,Z1103⟩,⟨Z1996,(R Z6919 u16 16),Z1996,Z1996⟩,(R u126 Z2777 126)⟩,⟨⟨Z381,Z4524,Z381,Z381⟩,⟨Z1316,(R (R Z5659 u56 56) u120 120),Z1316,Z1316⟩,⟨(R u43 Z2218 43),(R Z7186 u16 16),(R u43 Z2218 43),(R u43 Z2218 43)⟩,Z3105⟩,⟨⟨Z609,Z4880,Z609,Z609⟩,⟨Z1536,(R (R Z5865 u56 56) u120 120),Z1536,Z1536⟩,⟨(R u45 Z2330 45),(R Z7363 u16 16),(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3417⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3758,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z993,(R Z5151 u78 78),Z993,Z993⟩,⟨Z1875,Z6739,Z1875,Z1875⟩,⟨(R u113 Z2605 113),Z7728,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z249,(R Z4142 u78 78),Z249,Z249⟩,⟨(R u87 Z1178 87),(R (R Z5437 u86 86) u90 90),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2048,Z6959,Z2048,Z2048⟩,(R u113 Z2921 113)⟩,⟨⟨Z402,(R (R Z4608 u56 56) u120 120),Z402,Z402⟩,⟨(R u28 Z1414 28),(R (R Z5721 u56 56) u120 120),(R u28 Z1414 28),(R u28 Z1414 28)⟩,⟨(R u107 Z2239 107),Z7236,(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R u126 Z3202 126)⟩,⟨⟨Z688,Z4927,Z688,Z688⟩,⟨(R u95 Z1610 95),Z6118,(R u95 Z1610 95),(R u95 Z1610 95)⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7406,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3817,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u28 Z1009 28),(R (R (R Z5218 u56 56) u86 86) u120 120),(R u28 Z1009 28),(R u28 Z1009 28)⟩,⟨(R u109 Z1918 109),Z6787,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z2664⟩,⟨⟨Z300,Z4216,Z300,Z300⟩,⟨(R u95 (R u87 Z1194 87) 95),(R (R (R Z5499 u56 56) u86 86) u120 120),(R u95 (R u87 Z1194 87) 95),(R u95 (R u87 Z1194 87) 95)⟩,⟨Z2082,Z7002,Z2082,Z2082⟩,(R u126 Z2989 126)⟩,⟨⟨Z478,(R Z4733 u78 78),Z478,Z478⟩,⟨(R u28 Z1432 28),Z5778,(R u28 Z1432 28),(R u28 Z1432 28)⟩,⟨(R u107 Z2271 107),(R Z7301 u16 16),(R u107 Z2271 107),(R u107 Z2271 107)⟩,(R u64 Z3271 64)⟩,⟨⟨Z809,(R (R Z4998 u56 56) u120 120),Z809,Z809⟩,⟨(R u95 Z1654 95),Z6298,(R u95 Z1654 95),(R u95 Z1654 95)⟩,⟨(R u49 Z2496 49),Z7442,(R u49 Z2496 49),(R u49 Z2496 49)⟩,Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3652,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z5048,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1772,Z6426,Z1772,Z1772⟩,⟨(R u49 Z2523 49),Z7573,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z175,Z3886,Z175,Z175⟩,⟨(R Z1064 u23 23),(R (R Z5307 u56 56) u120 120),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1982,(R Z6901 u16 16),Z1982,Z1982⟩,(R u113 Z2720 113)⟩,⟨⟨Z360,(R Z4448 u90 90),Z360,Z360⟩,⟨Z1278,(R (R (R Z5628 u56 56) u90 90) u120 120),Z1278,Z1278⟩,⟨Z2177,Z7141,Z2177,Z2177⟩,(R u64 Z3063 64)⟩,⟨⟨(R u107 Z547 107),(R (R Z4855 u56 56) u120 120),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1510,Z5842,Z1510,Z1510⟩,⟨(R u109 Z2315 109),(R Z7330 u16 16),(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3710,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z960,(R (R Z5116 u78 78) u90 90),Z960,Z960⟩,⟨Z1837,Z6582,Z1837,Z1837⟩,⟨(R u113 Z2555 113),Z7653,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u1 Z200 1),Z4076,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1107,Z5387,Z1107,Z1107⟩,⟨Z2012,(R Z6927 u16 16),Z2012,Z2012⟩,(R (R Z2809 u23 23) u56 56)⟩,⟨⟨Z388,(R (R Z4540 u56 56) u120 120),Z388,Z388⟩,⟨(R u28 Z1321 28),Z5669,(R u28 Z1321 28),(R u28 Z1321 28)⟩,⟨(R u107 Z2226 107),Z7193,(R u107 Z2226 107),(R u107 Z2226 107)⟩,(R u126 (R u109 Z3137 109) 126)⟩,⟨⟨(R Z616 u92 92),(R (R Z4898 u56 56) u120 120),(R Z616 u92 92),(R Z616 u92 92)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u90 90),Z5978,(R (R (R Z1566 u78 78) u86 86) u90 90),(R (R (R Z1566 u78 78) u86 86) u90 90)⟩,⟨(R u45 Z2336 45),(R Z7367 u16 16),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3451⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3764,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u28 Z997 28),(R Z5162 u78 78),(R u28 Z997 28),(R u28 Z997 28)⟩,⟨Z1880,Z6758,Z1880,Z1880⟩,⟨(R u113 Z2616 113),Z7779,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z263,(R Z4152 u78 78),Z263,Z263⟩,⟨(R u95 (R u87 Z1182 87) 95),(R Z5453 u86 86),(R u95 (R u87 Z1182 87) 95),(R u95 (R u87 Z1182 87) 95)⟩,⟨Z2053,Z6965,Z2053,Z2053⟩,Z2942⟩,⟨⟨Z406,Z4650,Z406,Z406⟩,⟨(R u28 Z1418 28),(R (R Z5739 u56 56) u120 120),(R u28 Z1418 28),(R u28 Z1418 28)⟩,⟨(R u43 Z2243 43),Z7258,(R u43 Z2243 43),(R u43 Z2243 43)⟩,(R (R u126 Z3206 126) u128 128)⟩,⟨⟨(R Z695 u16 16),(R Z4939 u90 90),(R Z695 u16 16),(R Z695 u16 16)⟩,⟨(R u95 Z1614 95),Z6186,(R u95 Z1614 95),(R u95 Z1614 95)⟩,⟨Z2435,Z7417,Z2435,Z2435⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3830,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1021,(R Z5244 u90 90),Z1021,Z1021⟩,⟨(R u109 Z1931 109),Z6812,(R u109 Z1931 109),(R u109 Z1931 109)⟩,(R Z2675 u120 120)⟩,⟨⟨Z328,(R (R Z4238 u56 56) u120 120),Z328,Z328⟩,⟨Z1213,(R Z5590 u90 90),Z1213,Z1213⟩,⟨Z2090,Z7006,Z2090,Z2090⟩,(R u43 Z3009 43)⟩,⟨⟨Z500,(R Z4751 u78 78),Z500,Z500⟩,⟨Z1466,(R (R Z5785 u56 56) u120 120),Z1466,Z1466⟩,⟨(R u107 Z2275 107),(R Z7305 u16 16),(R u107 Z2275 107),(R u107 Z2275 107)⟩,Z3318⟩,⟨⟨Z813,Z5006,Z813,Z813⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6306,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2507 113),Z7457,(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3583⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3671,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R Z5067 u78 78),Z905,Z905⟩,⟨Z1780,Z6442,Z1780,Z1780⟩,⟨(R u49 Z2527 49),Z7586,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨Z183,Z3984,Z183,Z183⟩,⟨(R Z1093 u86 86),(R Z5347 u90 90),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1987,Z6906,Z1987,Z1987⟩,Z2734⟩,⟨⟨Z369,Z4476,Z369,Z369⟩,⟨(R Z1304 u90 90),(R Z5638 u90 90),(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2202,(R Z7175 u16 16),Z2202,Z2202⟩,Z3080⟩,⟨⟨Z565,Z4861,Z565,Z565⟩,⟨Z1521,(R (R Z5849 u56 56) u120 120),Z1521,Z1521⟩,⟨(R u109 Z2320 109),(R Z7337 u16 16),(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3392⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3719,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u87 Z969 87),(R Z5128 u78 78),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1856,Z6694,Z1856,Z1856⟩,⟨Z2575,Z7657,Z2575,Z2575⟩⟩,⟨⟨(R u65 Z221 65),Z4100,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1111,Z5405,Z1111,Z1111⟩,⟨Z2020,Z6934,Z2020,Z2020⟩,(R u87 Z2829 87)⟩,⟨⟨Z393,Z4560,Z393,Z393⟩,⟨Z1326,(R (R Z5694 u56 56) u120 120),Z1326,Z1326⟩,⟨(R u107 Z2230 107),Z7215,(R u107 Z2230 107),(R u107 Z2230 107)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u45 Z625 45),(R Z4909 u78 78),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u95 Z1602 95),Z6044,(R u95 Z1602 95),(R u95 Z1602 95)⟩,⟨(R u126 (R u109 Z2358 109) 126),(R Z7379 u16 16),(R u126 (R u109 Z2358 109) 126),(R u126 (R u109 Z2358 109) 126)⟩,Z3456⟩⟩,⟨⟨⟨Z87,Z3793,Z87,Z87⟩,⟨Z1001,(R Z5172 u78 78),Z1001,Z1001⟩,⟨Z1885,(R Z6767 u16 16),Z1885,Z1885⟩,⟨Z2648,Z7787,Z2648,Z2648⟩⟩,⟨⟨Z277,(R Z4166 u78 78),Z277,Z277⟩,⟨(R u87 Z1186 87),(R Z5480 u86 86),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z2060,Z6973,Z2060,Z2060⟩,Z2970⟩,⟨⟨(R u65 Z437 65),(R (R Z4680 u56 56) u120 120),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u28 Z1422 28),Z5753,(R u28 Z1422 28),(R u28 Z1422 28)⟩,⟨(R u43 Z2247 43),Z7263,(R u43 Z2247 43),(R u43 Z2247 43)⟩,(R (R u126 Z3210 126) u128 128)⟩,⟨⟨(R Z746 u16 16),(R Z4961 u86 86),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u95 (R u87 Z1618 87) 95),(R Z6236 u16 16),(R u95 (R u87 Z1618 87) 95),(R u95 (R u87 Z1618 87) 95)⟩,⟨(R Z2482 u128 128),Z7423,(R Z2482 u128 128),(R Z2482 u128 128)⟩,Z3501⟩⟩,⟨⟨⟨Z152,Z3847,Z152,Z152⟩,⟨Z1028,Z5265,Z1028,Z1028⟩,⟨Z1959,Z6849,Z1959,Z1959⟩,(R Z2680 u120 120)⟩,⟨⟨(R u87 Z334 87),(R (R Z4298 u56 56) u120 120),(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R (R Z1223 u23 23) u56 56),(R Z5595 u90 90),(R (R Z1223 u23 23) u56 56),(R (R Z1223 u23 23) u56 56)⟩,⟨(R Z2099 u120 120),(R Z7053 u16 16),(R Z2099 u120 120),(R Z2099 u120 120)⟩,(R u107 Z3031 107)⟩,⟨⟨(R Z509 u90 90),(R Z4765 u78 78),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u95 Z1493 95),(R (R Z5803 u56 56) u120 120),(R u95 Z1493 95),(R u95 Z1493 95)⟩,⟨Z2294,(R Z7311 u16 16),Z2294,Z2294⟩,Z3322⟩,⟨⟨Z823,(R (R Z5017 u56 56) u120 120),Z823,Z823⟩,⟨Z1731,Z6334,Z1731,Z1731⟩,⟨(R u113 Z2511 113),Z7492,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3679,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R (R Z930 u86 86) u90 90),(R Z5083 u78 78),(R (R Z930 u86 86) u90 90),(R (R Z930 u86 86) u90 90)⟩,⟨(R u43 Z1789 43),Z6460,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u49 Z2531 49),Z7601,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z187,Z4012,Z187,Z187⟩,⟨Z1099,(R (R Z5359 u56 56) u120 120),Z1099,Z1099⟩,⟨Z1991,Z6913,Z1991,Z1991⟩,(R (R Z2758 u56 56) u62 62)⟩,⟨⟨(R Z377 u16 16),(R (R Z4499 u56 56) u120 120),(R Z377 u16 16),(R Z377 u16 16)⟩,⟨(R u28 Z1309 28),(R (R (R Z5643 u56 56) u90 90) u120 120),(R u28 Z1309 28),(R u28 Z1309 28)⟩,⟨Z2206,(R Z7181 u16 16),Z2206,Z2206⟩,(R (R Z3101 u92 92) u128 128)⟩,⟨⟨Z593,(R (R Z4872 u56 56) u120 120),Z593,Z593⟩,⟨Z1527,(R (R Z5857 u56 56) u120 120),Z1527,Z1527⟩,⟨(R u109 Z2325 109),(R Z7347 u16 16),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3399⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3737,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z989,(R Z5138 u78 78),Z989,Z989⟩,⟨Z1863,Z6722,Z1863,Z1863⟩,⟨(R u49 Z2588 49),Z7683,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u65 Z232 65),(R Z4124 u78 78),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1115,(R (R Z5412 u56 56) u120 120),Z1115,Z1115⟩,⟨Z2043,Z6941,Z2043,Z2043⟩,(R u87 Z2833 87)⟩,⟨⟨Z397,(R (R Z4573 u56 56) u120 120),Z397,Z397⟩,⟨(R u95 Z1397 95),(R (R Z5702 u56 56) u120 120),(R u95 Z1397 95),(R u95 Z1397 95)⟩,⟨(R u107 Z2235 107),Z7225,(R u107 Z2235 107),(R u107 Z2235 107)⟩,(R u126 Z3189 126)⟩,⟨⟨(R u109 Z657 109),(R (R (R Z4917 u56 56) u78 78) u120 120),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u95 (R u87 Z1606 87) 95),Z6066,(R u95 (R u87 Z1606 87) 95),(R u95 (R u87 Z1606 87) 95)⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z7390 u16 16),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3463⟩⟩,⟨⟨⟨Z113,Z3800,Z113,Z113⟩,⟨Z1005,(R (R (R Z5183 u56 56) u78 78) u120 120),Z1005,Z1005⟩,⟨Z1889,(R Z6774 u16 16),Z1889,Z1889⟩,⟨(R Z2653 u56 56),Z7844,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨(R Z296 u86 86),(R (R (R Z4176 u56 56) u78 78) u120 120),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u87 Z1190 87),(R Z5493 u86 86),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2076,Z6980,Z2076,Z2076⟩,(R u126 Z2978 126)⟩,⟨⟨Z459,(R (R Z4710 u56 56) u120 120),Z459,Z459⟩,⟨(R u28 Z1426 28),(R (R Z5770 u56 56) u120 120),(R u28 Z1426 28),(R u28 Z1426 28)⟩,⟨(R u43 Z2251 43),(R Z7295 u16 16),(R u43 Z2251 43),(R u43 Z2251 43)⟩,(R Z3237 u31 31)⟩,⟨⟨(R u95 Z753 95),(R Z4982 u90 90),(R u95 Z753 95),(R u95 Z753 95)⟩,⟨(R u64 (R u28 Z1638 28) 64),(R Z6270 u16 16),(R u64 (R u28 Z1638 28) 64),(R u64 (R u28 Z1638 28) 64)⟩,⟨(R Z2486 u128 128),Z7430,(R Z2486 u128 128),(R Z2486 u128 128)⟩,Z3519⟩⟩,⟨⟨⟨Z161,Z3866,Z161,Z161⟩,⟨(R Z1037 u92 92),Z5274,(R Z1037 u92 92),(R Z1037 u92 92)⟩,⟨Z1967,Z6853,Z1967,Z1967⟩,(R u49 Z2692 49)⟩,⟨⟨Z344,(R Z4322 u86 86),Z344,Z344⟩,⟨(R u87 Z1232 87),(R Z5608 u90 90),(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨(R u45 (R u43 Z2115 43) 45),(R Z7059 u16 16),(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,(R u107 Z3041 107)⟩,⟨⟨(R u43 Z516 43),Z4796,(R u43 Z516 43),(R u43 Z516 43)⟩,⟨Z1497,(R (R Z5813 u56 56) u120 120),Z1497,Z1497⟩,⟨(R u45 Z2306 45),(R Z7318 u16 16),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3328⟩,⟨⟨(R Z827 u78 78),Z5031,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨Z1749,Z6350,Z1749,Z1749⟩,⟨(R u113 Z2515 113),Z7533,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3613⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3637,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z5043 u56 56) u120 120),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1768,Z6414,Z1768,Z1768⟩,⟨(R u113 Z2520 113),Z7569,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨Z166,Z3881,Z166,Z166⟩,⟨Z1042,Z5298,Z1042,Z1042⟩,⟨Z1976,Z6872,Z1976,Z1976⟩,(R u113 Z2713 113)⟩,⟨⟨Z356,(R Z4368 u86 86),Z356,Z356⟩,⟨Z1254,(R Z5614 u90 90),Z1254,Z1254⟩,⟨Z2155,Z7119,Z2155,Z2155⟩,Z3052⟩,⟨⟨(R u43 Z531 43),(R (R (R Z4834 u56 56) u90 90) u120 120),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u95 Z1503 95),(R (R Z5832 u56 56) u120 120),(R u95 Z1503 95),(R u95 Z1503 95)⟩,⟨(R u45 Z2312 45),(R Z7326 u16 16),(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3357⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3688,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z957 u23 23),(R (R Z5099 u78 78) u86 86),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨(R u107 Z1828 107),Z6526,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2552 113),Z7634,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z192,(R Z4052 u78 78),Z192,Z192⟩,⟨Z1104,Z5377,Z1104,Z1104⟩,⟨Z1999,(R Z6920 u16 16),Z1999,Z1999⟩,(R (R Z2783 u86 86) u120 120)⟩,⟨⟨Z382,Z4532,Z382,Z382⟩,⟨(R u28 Z1318 28),Z5664,(R u28 Z1318 28),(R u28 Z1318 28)⟩,⟨(R u43 Z2223 43),Z7189,(R u43 Z2223 43),(R u43 Z2223 43)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z612 u92 92),(R (R Z4885 u56 56) u120 120),(R Z612 u92 92),(R Z612 u92 92)⟩,⟨(R Z1541 u62 62),Z5867,(R Z1541 u62 62),(R Z1541 u62 62)⟩,⟨(R u45 Z2331 45),(R Z7364 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3432⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3759,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u28 Z994 28),(R (R (R Z5153 u56 56) u78 78) u120 120),(R u28 Z994 28),(R u28 Z994 28)⟩,⟨Z1876,Z6742,Z1876,Z1876⟩,⟨(R u113 Z2612 113),Z7776,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z258,(R Z4144 u78 78),Z258,Z258⟩,⟨(R u95 (R u87 Z1179 87) 95),(R (R (R (R Z5439 u56 56) u86 86) u90 90) u120 120),(R u95 (R u87 Z1179 87) 95),(R u95 (R u87 Z1179 87) 95)⟩,⟨Z2049,Z6960,Z2049,Z2049⟩,(R u113 Z2928 113)⟩,⟨⟨Z403,Z4626,Z403,Z403⟩,⟨(R u28 Z1415 28),Z5722,(R u28 Z1415 28),(R u28 Z1415 28)⟩,⟨(R u107 Z2240 107),Z7239,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R u126 Z3203 126)⟩,⟨⟨(R Z692 u16 16),Z4931,(R Z692 u16 16),(R Z692 u16 16)⟩,⟨(R u95 Z1611 95),Z6136,(R u95 Z1611 95),(R u95 Z1611 95)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7411,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3818,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1016,(R Z5237 u90 90),Z1016,Z1016⟩,⟨(R u109 Z1924 109),Z6797,(R u109 Z1924 109),(R u109 Z1924 109)⟩,Z2669⟩,⟨⟨Z309,Z4224,Z309,Z309⟩,⟨(R u87 Z1197 87),(R (R (R Z5503 u56 56) u86 86) u120 120),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2084,Z7003,Z2084,Z2084⟩,(R Z2996 u90 90)⟩,⟨⟨Z483,(R Z4736 u86 86),Z483,Z483⟩,⟨(R u28 Z1433 28),(R (R Z5779 u56 56) u120 120),(R u28 Z1433 28),(R u28 Z1433 28)⟩,⟨(R u107 Z2272 107),(R Z7302 u16 16),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u64 Z3274 64)⟩,⟨⟨Z810,Z4999,Z810,Z810⟩,⟨(R u95 Z1659 95),Z6300,(R u95 Z1659 95),(R u95 Z1659 95)⟩,⟨(R u49 Z2503 49),Z7454,(R u49 Z2503 49),(R u49 Z2503 49)⟩,Z3547⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3653,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z5050,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1774,Z6430,Z1774,Z1774⟩,⟨(R u49 Z2524 49),Z7574,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z176,Z3976,Z176,Z176⟩,⟨(R Z1065 u23 23),(R (R Z5309 u56 56) u120 120),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1984,Z6902,Z1984,Z1984⟩,(R u113 Z2725 113)⟩,⟨⟨Z363,(R Z4452 u90 90),Z363,Z363⟩,⟨Z1279,(R Z5629 u90 90),Z1279,Z1279⟩,⟨Z2178,Z7142,Z2178,Z2178⟩,(R u64 (R u28 Z3065 28) 64)⟩,⟨⟨(R u107 Z548 107),Z4856,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1517,(R (R Z5843 u56 56) u120 120),Z1517,Z1517⟩,⟨(R u109 Z2316 109),(R Z7332 u16 16),(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3712,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨(R Z962 u23 23),(R (R Z5117 u78 78) u90 90),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1849,Z6584,Z1849,Z1849⟩,⟨(R u113 Z2556 113),Z7654,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u1 Z201 1),Z4080,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1108,(R (R Z5393 u56 56) u120 120),Z1108,Z1108⟩,⟨Z2015,(R Z6928 u16 16),Z2015,Z2015⟩,(R (R Z2810 u23 23) u56 56)⟩,⟨⟨Z390,Z4554,Z390,Z390⟩,⟨(R u28 Z1322 28),(R (R Z5676 u56 56) u120 120),(R u28 Z1322 28),(R u28 Z1322 28)⟩,⟨(R u107 Z2227 107),Z7198,(R u107 Z2227 107),(R u107 Z2227 107)⟩,(R u126 (R u109 Z3139 109) 126)⟩,⟨⟨(R Z617 u92 92),(R (R Z4900 u56 56) u120 120),(R Z617 u92 92),(R Z617 u92 92)⟩,⟨(R u95 Z1599 95),Z6006,(R u95 Z1599 95),(R u95 Z1599 95)⟩,⟨(R u45 Z2338 45),(R Z7368 u16 16),(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3765,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u28 Z998 28),(R Z5166 u78 78),(R u28 Z998 28),(R u28 Z998 28)⟩,⟨Z1882,(R Z6764 u16 16),Z1882,Z1882⟩,⟨(R u113 Z2617 113),Z7782,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z267,(R Z4158 u78 78),Z267,Z267⟩,⟨(R u95 (R u87 Z1183 87) 95),(R (R (R Z5460 u56 56) u86 86) u120 120),(R u95 (R u87 Z1183 87) 95),(R u95 (R u87 Z1183 87) 95)⟩,⟨Z2054,Z6967,Z2054,Z2054⟩,Z2946⟩,⟨⟨(R u1 Z414 1),(R (R Z4660 u56 56) u120 120),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u28 Z1419 28),(R (R Z5743 u56 56) u120 120),(R u28 Z1419 28),(R u28 Z1419 28)⟩,⟨(R u43 Z2244 43),Z7260,(R u43 Z2244 43),(R u43 Z2244 43)⟩,(R (R u126 Z3207 126) u128 128)⟩,⟨⟨Z696,(R (R Z4948 u56 56) u120 120),Z696,Z696⟩,⟨(R u95 (R u87 Z1615 87) 95),Z6218,(R u95 (R u87 Z1615 87) 95),(R u95 (R u87 Z1615 87) 95)⟩,⟨(R Z2457 u16 16),Z7418,(R Z2457 u16 16),(R Z2457 u16 16)⟩,Z3496⟩⟩,⟨⟨⟨Z141,Z3842,Z141,Z141⟩,⟨Z1022,Z5252,Z1022,Z1022⟩,⟨Z1943,Z6820,Z1943,Z1943⟩,(R Z2676 u120 120)⟩,⟨⟨(R u87 Z329 87),(R (R Z4240 u56 56) u120 120),(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1215,(R Z5592 u90 90),Z1215,Z1215⟩,⟨Z2093,Z7007,Z2093,Z2093⟩,(R u43 Z3018 43)⟩,⟨⟨(R (R Z506 u78 78) u90 90),(R Z4758 u78 78),(R (R Z506 u78 78) u90 90),(R (R Z506 u78 78) u90 90)⟩,⟨Z1473,(R (R Z5792 u56 56) u120 120),Z1473,Z1473⟩,⟨(R u107 Z2276 107),(R Z7307 u16 16),(R u107 Z2276 107),(R u107 Z2276 107)⟩,Z3319⟩,⟨⟨Z820,(R (R Z5008 u56 56) u120 120),Z820,Z820⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6308,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2508 113),Z7458,(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3585⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3672,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,(R (R (R Z5069 u56 56) u78 78) u120 120),Z906,Z906⟩,⟨Z1781,Z6452,Z1781,Z1781⟩,⟨(R u49 Z2528 49),Z7598,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨Z184,(R Z4000 u90 90),Z184,Z184⟩,⟨Z1096,(R (R (R Z5348 u56 56) u90 90) u120 120),Z1096,Z1096⟩,⟨Z1988,Z6908,Z1988,Z1988⟩,(R (R Z2755 u56 56) u62 62)⟩,⟨⟨Z372,Z4494,Z372,Z372⟩,⟨(R Z1305 u90 90),(R (R (R Z5639 u56 56) u90 90) u120 120),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2203,(R Z7176 u16 16),Z2203,Z2203⟩,Z3092⟩,⟨⟨(R u28 Z573 28),(R (R Z4864 u56 56) u120 120),(R u28 Z573 28),(R u28 Z573 28)⟩,⟨Z1522,(R (R Z5853 u56 56) u120 120),Z1522,Z1522⟩,⟨(R u109 Z2322 109),(R Z7338 u16 16),(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3393⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3724,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z971,(R Z5133 u78 78),Z971,Z971⟩,⟨Z1858,Z6714,Z1858,Z1858⟩,⟨(R u49 Z2576 49),Z7658,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u65 Z225 65),Z4102,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1112,Z5407,Z1112,Z1112⟩,⟨Z2021,Z6935,Z2021,Z2021⟩,Z2830⟩,⟨⟨Z394,Z4562,Z394,Z394⟩,⟨Z1327,Z5697,Z1327,Z1327⟩,⟨(R u107 Z2232 107),Z7216,(R u107 Z2232 107),(R u107 Z2232 107)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u45 Z627 45),(R Z4911 u78 78),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u95 (R u87 Z1603 87) 95),Z6050,(R u95 (R u87 Z1603 87) 95),(R u95 (R u87 Z1603 87) 95)⟩,⟨(R u109 Z2360 109),(R Z7381 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3794,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1002,(R (R (R Z5174 u56 56) u78 78) u120 120),Z1002,Z1002⟩,⟨Z1886,(R Z6770 u16 16),Z1886,Z1886⟩,⟨(R Z2650 u56 56),Z7788,(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z286,(R Z4168 u78 78),Z286,Z286⟩,⟨(R u87 Z1187 87),(R (R (R Z5484 u56 56) u86 86) u120 120),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z2062,Z6975,Z2062,Z2062⟩,(R Z2972 u62 62)⟩,⟨⟨(R u65 Z440 65),Z4692,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u28 Z1423 28),(R (R Z5757 u56 56) u120 120),(R u28 Z1423 28),(R u28 Z1423 28)⟩,⟨(R u43 Z2248 43),Z7288,(R u43 Z2248 43),(R u43 Z2248 43)⟩,Z3211⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R (R Z4962 u56 56) u86 86) u120 120),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨(R u95 Z1621 95),(R Z6242 u16 16),(R u95 Z1621 95),(R u95 Z1621 95)⟩,⟨Z2483,Z7425,Z2483,Z2483⟩,Z3505⟩⟩,⟨⟨⟨Z158,Z3852,Z158,Z158⟩,⟨Z1031,Z5269,Z1031,Z1031⟩,⟨Z1962,Z6850,Z1962,Z1962⟩,Z2681⟩,⟨⟨Z335,(R (R Z4300 u56 56) u120 120),Z335,Z335⟩,⟨(R (R Z1224 u23 23) u56 56),(R Z5597 u90 90),(R (R Z1224 u23 23) u56 56),(R (R Z1224 u23 23) u56 56)⟩,⟨(R Z2100 u120 120),(R Z7054 u16 16),(R Z2100 u120 120),(R Z2100 u120 120)⟩,(R u107 Z3033 107)⟩,⟨⟨(R (R Z510 u78 78) u90 90),Z4774,(R (R Z510 u78 78) u90 90),(R (R Z510 u78 78) u90 90)⟩,⟨(R u95 Z1494 95),(R (R Z5807 u56 56) u120 120),(R u95 Z1494 95),(R u95 Z1494 95)⟩,⟨(R u45 Z2298 45),(R Z7313 u16 16),(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3324⟩,⟨⟨(R Z824 u78 78),Z5018,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1742,Z6336,Z1742,Z1742⟩,⟨(R u113 Z2512 113),Z7503,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3595⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3680,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R (R Z931 u86 86) u90 90),(R (R (R Z5084 u56 56) u78 78) u120 120),(R (R Z931 u86 86) u90 90),(R (R Z931 u86 86) u90 90)⟩,⟨(R u107 Z1815 107),Z6480,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u49 Z2532 49),Z7602,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z188,Z4020,Z188,Z188⟩,⟨Z1100,(R (R Z5369 u56 56) u120 120),Z1100,Z1100⟩,⟨Z1993,Z6915,Z1993,Z1993⟩,(R Z2759 u62 62)⟩,⟨⟨(R Z378 u16 16),(R (R Z4500 u56 56) u120 120),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨(R u28 Z1310 28),(R Z5646 u90 90),(R u28 Z1310 28),(R u28 Z1310 28)⟩,⟨(R u43 Z2212 43),(R Z7183 u16 16),(R u43 Z2212 43),(R u43 Z2212 43)⟩,(R Z3102 u92 92)⟩,⟨⟨Z596,Z4873,Z596,Z596⟩,⟨Z1530,(R (R Z5859 u56 56) u120 120),Z1530,Z1530⟩,⟨(R u109 Z2326 109),(R Z7348 u16 16),(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3403⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3739,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z990,(R (R (R Z5144 u56 56) u78 78) u120 120),Z990,Z990⟩,⟨Z1866,Z6724,Z1866,Z1866⟩,⟨(R u113 Z2602 113),Z7699,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u65 Z237 65),(R (R Z4130 u78 78) u86 86),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u87 Z1175 87),(R (R Z5414 u56 56) u120 120),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z2044,Z6942,Z2044,Z2044⟩,(R Z2834 u120 120)⟩,⟨⟨Z398,(R (R Z4574 u56 56) u120 120),Z398,Z398⟩,⟨Z1400,(R (R Z5704 u56 56) u120 120),Z1400,Z1400⟩,⟨(R u107 Z2236 107),Z7227,(R u107 Z2236 107),(R u107 Z2236 107)⟩,(R u126 Z3191 126)⟩,⟨⟨(R u109 Z659 109),(R Z4918 u78 78),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R u95 (R u87 Z1607 87) 95),Z6068,(R u95 (R u87 Z1607 87) 95),(R u95 (R u87 Z1607 87) 95)⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z7393 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3464⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3810,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u28 Z1006 28),(R (R (R Z5187 u56 56) u78 78) u120 120),(R u28 Z1006 28),(R u28 Z1006 28)⟩,⟨Z1890,(R Z6775 u16 16),Z1890,Z1890⟩,(R Z2654 u56 56)⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R Z4188 u78 78),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u95 (R u87 Z1191 87) 95),(R Z5494 u86 86),(R u95 (R u87 Z1191 87) 95),(R u95 (R u87 Z1191 87) 95)⟩,⟨Z2077,Z6983,Z2077,Z2077⟩,(R u126 Z2983 126)⟩,⟨⟨Z471,(R (R Z4712 u56 56) u120 120),Z471,Z471⟩,⟨(R u28 Z1427 28),Z5771,(R u28 Z1427 28),(R u28 Z1427 28)⟩,⟨(R u43 Z2252 43),(R Z7296 u16 16),(R u43 Z2252 43),(R u43 Z2252 43)⟩,(R u95 Z3255 95)⟩,⟨⟨(R u95 Z758 95),(R Z4985 u90 90),(R u95 Z758 95),(R u95 Z758 95)⟩,⟨(R u64 Z1640 64),(R Z6272 u16 16),(R u64 Z1640 64),(R u64 Z1640 64)⟩,⟨(R u49 Z2490 49),Z7432,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3521⟩⟩,⟨⟨⟨Z162,Z3867,Z162,Z162⟩,⟨Z1038,(R (R Z5281 u56 56) u120 120),Z1038,Z1038⟩,⟨Z1969,Z6863,Z1969,Z1969⟩,(R u49 Z2693 49)⟩,⟨⟨(R u87 Z346 87),(R Z4324 u86 86),(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1233 87),(R Z5609 u90 90),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7073,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,(R u107 Z3042 107)⟩,⟨⟨(R u43 Z519 43),(R (R Z4800 u86 86) u90 90),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1498,Z5815,Z1498,Z1498⟩,⟨(R u45 Z2308 45),(R Z7320 u16 16),(R u45 Z2308 45),(R u45 Z2308 45)⟩,Z3343⟩,⟨⟨(R Z829 u78 78),(R (R Z5032 u56 56) u120 120),(R Z829 u78 78),(R Z829 u78 78)⟩,⟨Z1752,Z6368,Z1752,Z1752⟩,⟨(R u113 Z2516 113),Z7534,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3620⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3639,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z5044,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1769,Z6416,Z1769,Z1769⟩,⟨(R u113 Z2521 113),Z7571,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z167,Z3883,Z167,Z167⟩,⟨Z1050,(R (R Z5299 u56 56) u120 120),Z1050,Z1050⟩,⟨Z1979,(R Z6885 u16 16),Z1979,Z1979⟩,(R u113 Z2714 113)⟩,⟨⟨Z357,(R Z4422 u90 90),Z357,Z357⟩,⟨Z1255,(R (R (R Z5621 u56 56) u90 90) u120 120),Z1255,Z1255⟩,⟨Z2175,Z7139,Z2175,Z2175⟩,(R u28 Z3056 28)⟩,⟨⟨(R u107 Z542 107),Z4839,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u95 Z1506 95),(R (R Z5834 u56 56) u120 120),(R u95 Z1506 95),(R u95 Z1506 95)⟩,⟨(R u109 Z2313 109),(R Z7327 u16 16),(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3359⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3707,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z958 u23 23),(R (R Z5101 u78 78) u86 86),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨(R u107 Z1830 107),Z6528,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2553 113),Z7639,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z193,Z4056,Z193,Z193⟩,⟨Z1105,(R (R Z5378 u56 56) u120 120),Z1105,Z1105⟩,⟨Z2006,(R Z6923 u16 16),Z2006,Z2006⟩,Z2787⟩,⟨⟨Z383,Z4534,Z383,Z383⟩,⟨(R u28 Z1319 28),Z5667,(R u28 Z1319 28),(R u28 Z1319 28)⟩,⟨(R u43 Z2224 43),Z7190,(R u43 Z2224 43),(R u43 Z2224 43)⟩,(R Z3127 u62 62)⟩,⟨⟨(R Z614 u92 92),(R (R Z4890 u56 56) u120 120),(R Z614 u92 92),(R Z614 u92 92)⟩,⟨(R Z1545 u62 62),(R (R Z5870 u56 56) u120 120),(R Z1545 u62 62),(R Z1545 u62 62)⟩,⟨(R u45 Z2333 45),(R Z7365 u16 16),(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3433⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3760,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z995,(R Z5154 u78 78),Z995,Z995⟩,⟨Z1877,(R Z6748 u16 16),Z1877,Z1877⟩,⟨(R u113 Z2613 113),Z7777,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z261,(R Z4146 u78 78),Z261,Z261⟩,⟨(R u87 Z1180 87),(R (R Z5442 u86 86) u90 90),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2050,Z6962,Z2050,Z2050⟩,(R u113 Z2934 113)⟩,⟨⟨Z404,Z4628,Z404,Z404⟩,⟨(R u28 Z1416 28),Z5732,(R u28 Z1416 28),(R u28 Z1416 28)⟩,⟨(R u107 Z2241 107),Z7244,(R u107 Z2241 107),(R u107 Z2241 107)⟩,(R u126 Z3204 126)⟩,⟨⟨(R Z693 u16 16),(R (R Z4933 u56 56) u120 120),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R u95 (R u87 Z1612 87) 95),(R Z6170 u16 16),(R u95 (R u87 Z1612 87) 95),(R u95 (R u87 Z1612 87) 95)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7412,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3823,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1018,(R Z5241 u90 90),Z1018,Z1018⟩,⟨(R u109 Z1925 109),Z6800,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z2670⟩,⟨⟨(R Z321 u23 23),Z4232,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1201,(R (R (R Z5505 u56 56) u86 86) u120 120),Z1201,Z1201⟩,⟨Z2086,Z7004,Z2086,Z2086⟩,Z2999⟩,⟨⟨Z484,(R (R Z4747 u56 56) u120 120),Z484,Z484⟩,⟨(R u28 Z1437 28),Z5780,(R u28 Z1437 28),(R u28 Z1437 28)⟩,⟨(R u107 Z2273 107),(R Z7303 u16 16),(R u107 Z2273 107),(R u107 Z2273 107)⟩,(R u64 Z3283 64)⟩,⟨⟨Z811,Z5003,Z811,Z811⟩,⟨Z1665,Z6302,Z1665,Z1665⟩,⟨(R u49 Z2505 49),Z7455,(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3553⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3654,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R (R Z5051 u56 56) u120 120),Z883,Z883⟩,⟨Z1778,Z6434,Z1778,Z1778⟩,⟨(R u49 Z2525 49),Z7576,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z178,(R Z3978 u78 78),Z178,Z178⟩,⟨(R Z1068 u23 23),(R (R (R Z5323 u56 56) u86 86) u120 120),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1985,Z6904,Z1985,Z1985⟩,(R u113 Z2726 113)⟩,⟨⟨Z365,(R (R (R Z4454 u56 56) u90 90) u120 120),Z365,Z365⟩,⟨(R Z1301 u90 90),(R Z5632 u90 90),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2200,(R Z7173 u16 16),Z2200,Z2200⟩,(R u28 Z3067 28)⟩,⟨⟨(R u107 Z557 107),Z4859,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1519,Z5844,Z1519,Z1519⟩,⟨(R u109 Z2317 109),(R Z7334 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3715,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R u87 Z967 87),(R (R (R (R Z5123 u56 56) u78 78) u90 90) u120 120),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1850,Z6588,Z1850,Z1850⟩,⟨(R u113 Z2557 113),Z7655,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u1 Z205 1),Z4092,(R u1 Z205 1),(R u1 Z205 1)⟩,⟨Z1109,(R (R Z5399 u56 56) u120 120),Z1109,Z1109⟩,⟨Z2017,(R Z6930 u16 16),Z2017,Z2017⟩,Z2827⟩,⟨⟨Z391,Z4556,Z391,Z391⟩,⟨(R u28 Z1323 28),(R (R Z5683 u56 56) u120 120),(R u28 Z1323 28),(R u28 Z1323 28)⟩,⟨(R u107 Z2228 107),Z7200,(R u107 Z2228 107),(R u107 Z2228 107)⟩,(R u126 (R u109 Z3141 109) 126)⟩,⟨⟨Z618,(R (R Z4906 u78 78) u86 86),Z618,Z618⟩,⟨(R u95 (R u87 Z1600 87) 95),Z6034,(R u95 (R u87 Z1600 87) 95),(R u95 (R u87 Z1600 87) 95)⟩,⟨(R u109 Z2356 109),(R Z7377 u16 16),(R u109 Z2356 109),(R u109 Z2356 109)⟩,Z3454⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3767,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R (R (R Z5168 u56 56) u78 78) u120 120),Z999,Z999⟩,⟨Z1883,(R Z6765 u16 16),Z1883,Z1883⟩,⟨Z2626,Z7783,Z2626,Z2626⟩⟩,⟨⟨Z270,(R Z4160 u78 78),Z270,Z270⟩,⟨(R u87 Z1184 87),(R (R (R Z5469 u56 56) u86 86) u120 120),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z2056,Z6969,Z2056,Z2056⟩,Z2962⟩,⟨⟨Z429,Z4676,Z429,Z429⟩,⟨(R u28 Z1420 28),(R (R Z5747 u56 56) u120 120),(R u28 Z1420 28),(R u28 Z1420 28)⟩,⟨(R u43 Z2245 43),Z7261,(R u43 Z2245 43),(R u43 Z2245 43)⟩,(R (R u126 Z3208 126) u128 128)⟩,⟨⟨(R Z697 u16 16),(R (R Z4953 u86 86) u90 90),(R Z697 u16 16),(R Z697 u16 16)⟩,⟨(R u95 (R u87 Z1616 87) 95),Z6220,(R u95 (R u87 Z1616 87) 95),(R u95 (R u87 Z1616 87) 95)⟩,⟨Z2476,Z7419,Z2476,Z2476⟩,Z3498⟩⟩,⟨⟨⟨Z146,Z3843,Z146,Z146⟩,⟨Z1025,(R (R Z5254 u56 56) u120 120),Z1025,Z1025⟩,⟨Z1955,Z6823,Z1955,Z1955⟩,(R Z2677 u120 120)⟩,⟨⟨(R u87 Z332 87),Z4252,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1218,(R Z5593 u90 90),Z1218,Z1218⟩,⟨(R Z2096 u120 120),Z7032,(R Z2096 u120 120),(R Z2096 u120 120)⟩,Z3021⟩,⟨⟨(R Z507 u78 78),(R Z4759 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1489 u31 31),(R (R Z5798 u56 56) u120 120),(R Z1489 u31 31),(R Z1489 u31 31)⟩,⟨(R u107 Z2277 107),(R Z7308 u16 16),(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3320⟩,⟨⟨Z821,Z5012,Z821,Z821⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6314,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2509 113),Z7459,(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3674,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R (R Z5075 u78 78) u90 90),Z907,Z907⟩,⟨Z1782,Z6457,Z1782,Z1782⟩,⟨(R u49 Z2529 49),Z7599,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z185,Z4008,Z185,Z185⟩,⟨Z1097,(R Z5349 u90 90),Z1097,Z1097⟩,⟨Z1989,Z6910,Z1989,Z1989⟩,(R (R Z2756 u56 56) u62 62)⟩,⟨⟨(R Z374 u16 16),(R (R Z4497 u56 56) u120 120),(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1306,(R Z5640 u90 90),Z1306,Z1306⟩,⟨Z2204,(R Z7177 u16 16),Z2204,Z2204⟩,(R Z3099 u128 128)⟩,⟨⟨(R u28 Z579 28),Z4865,(R u28 Z579 28),(R u28 Z579 28)⟩,⟨Z1524,Z5854,Z1524,Z1524⟩,⟨(R u109 Z2323 109),(R Z7339 u16 16),(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3394⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3733,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R u87 Z980 87),(R (R (R Z5134 u56 56) u78 78) u120 120),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1859,(R Z6715 u16 16),Z1859,Z1859⟩,⟨(R u49 Z2579 49),Z7669,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u65 Z226 65),(R (R Z4106 u56 56) u120 120),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1113,(R (R Z5408 u56 56) u120 120),Z1113,Z1113⟩,⟨Z2032,Z6937,Z2032,Z2032⟩,(R u87 Z2831 87)⟩,⟨⟨Z395,Z4568,Z395,Z395⟩,⟨Z1360,(R (R Z5698 u56 56) u120 120),Z1360,Z1360⟩,⟨(R u107 Z2233 107),Z7218,(R u107 Z2233 107),(R u107 Z2233 107)⟩,(R u109 Z3150 109)⟩,⟨⟨(R u45 Z628 45),(R Z4913 u78 78),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R u95 Z1604 95),Z6052,(R u95 Z1604 95),(R u95 Z1604 95)⟩,⟨(R u126 (R u109 Z2361 109) 126),(R Z7383 u16 16),(R u126 (R u109 Z2361 109) 126),(R u126 (R u109 Z2361 109) 126)⟩,Z3460⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3795,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u28 Z1003 28),(R Z5175 u78 78),(R u28 Z1003 28),(R u28 Z1003 28)⟩,⟨Z1887,(R Z6772 u16 16),Z1887,Z1887⟩,⟨(R Z2651 u56 56),Z7789,(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R Z4172 u78 78),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u95 (R u87 Z1188 87) 95),(R Z5487 u86 86),(R u95 (R u87 Z1188 87) 95),(R u95 (R u87 Z1188 87) 95)⟩,⟨Z2064,Z6977,Z2064,Z2064⟩,(R u126 Z2973 126)⟩,⟨⟨(R u65 Z446 65),(R (R Z4694 u56 56) u120 120),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u28 Z1424 28),Z5758,(R u28 Z1424 28),(R u28 Z1424 28)⟩,⟨(R u43 Z2249 43),(R Z7293 u16 16),(R u43 Z2249 43),(R u43 Z2249 43)⟩,(R u64 Z3213 64)⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z4979 u90 90),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1625,(R Z6244 u16 16),Z1625,Z1625⟩,⟨(R Z2484 u128 128),Z7428,(R Z2484 u128 128),(R Z2484 u128 128)⟩,Z3506⟩⟩,⟨⟨⟨Z159,Z3854,Z159,Z159⟩,⟨Z1034,Z5271,Z1034,Z1034⟩,⟨Z1965,Z6851,Z1965,Z1965⟩,(R u49 Z2682 49)⟩,⟨⟨(R u87 Z336 87),(R (R Z4318 u86 86) u90 90),(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R (R Z1226 u23 23) u56 56),(R Z5598 u90 90),(R (R Z1226 u23 23) u56 56),(R (R Z1226 u23 23) u56 56)⟩,⟨(R Z2101 u120 120),(R Z7055 u16 16),(R Z2101 u120 120),(R Z2101 u120 120)⟩,(R u107 Z3035 107)⟩,⟨⟨(R (R Z511 u78 78) u90 90),(R (R Z4780 u56 56) u120 120),(R (R Z511 u78 78) u90 90),(R (R Z511 u78 78) u90 90)⟩,⟨(R u95 Z1495 95),Z5808,(R u95 Z1495 95),(R u95 Z1495 95)⟩,⟨(R u45 Z2299 45),(R Z7315 u16 16),(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3325⟩,⟨⟨(R Z825 u78 78),(R (R Z5025 u56 56) u120 120),(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1746,Z6342,Z1746,Z1746⟩,⟨(R u113 Z2513 113),Z7507,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3601⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3682,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨(R Z932 u86 86),(R Z5085 u78 78),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨(R u107 Z1818 107),Z6486,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2549 113),Z7614,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z189,Z4032,Z189,Z189⟩,⟨Z1101,Z5374,Z1101,Z1101⟩,⟨Z1994,(R Z6917 u16 16),Z1994,Z1994⟩,(R (R Z2760 u56 56) u62 62)⟩,⟨⟨(R Z379 u16 16),Z4516,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨(R u28 Z1311 28),(R (R (R Z5647 u56 56) u90 90) u120 120),(R u28 Z1311 28),(R u28 Z1311 28)⟩,⟨(R u43 Z2214 43),(R Z7184 u16 16),(R u43 Z2214 43),(R u43 Z2214 43)⟩,(R (R Z3103 u92 92) u128 128)⟩,⟨⟨Z602,Z4878,Z602,Z602⟩,⟨Z1531,Z5861,Z1531,Z1531⟩,⟨(R u109 Z2327 109),(R Z7349 u16 16),(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3405⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3741,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R u28 Z991 28),(R Z5148 u78 78),(R u28 Z991 28),(R u28 Z991 28)⟩,⟨Z1869,Z6725,Z1869,Z1869⟩,⟨(R u113 Z2603 113),Z7700,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u65 Z239 65),(R (R Z4132 u78 78) u86 86),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u95 (R u87 Z1176 87) 95),(R (R Z5433 u86 86) u90 90),(R u95 (R u87 Z1176 87) 95),(R u95 (R u87 Z1176 87) 95)⟩,⟨Z2046,Z6944,Z2046,Z2046⟩,(R u49 Z2898 49)⟩,⟨⟨Z399,(R (R Z4575 u56 56) u120 120),Z399,Z399⟩,⟨(R u95 Z1403 95),(R (R Z5713 u56 56) u120 120),(R u95 Z1403 95),(R u95 Z1403 95)⟩,⟨(R u107 Z2237 107),Z7229,(R u107 Z2237 107),(R u107 Z2237 107)⟩,(R u126 Z3193 126)⟩,⟨⟨(R u109 Z660 109),Z4925,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R u95 Z1608 95),Z6094,(R u95 Z1608 95),(R u95 Z1608 95)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7399,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3811,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u28 Z1007 28),(R (R (R Z5189 u56 56) u78 78) u120 120),(R u28 Z1007 28),(R u28 Z1007 28)⟩,⟨(R u45 Z1892 45),(R Z6777 u16 16),(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z2662⟩,⟨⟨(R (R Z298 u78 78) u86 86),Z4210,(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u95 (R u87 Z1192 87) 95),(R (R (R Z5495 u56 56) u86 86) u120 120),(R u95 (R u87 Z1192 87) 95),(R u95 (R u87 Z1192 87) 95)⟩,⟨Z2079,Z6988,Z2079,Z2079⟩,(R u126 Z2984 126)⟩,⟨⟨Z472,(R (R Z4718 u56 56) u120 120),Z472,Z472⟩,⟨(R u28 Z1429 28),(R (R Z5775 u56 56) u120 120),(R u28 Z1429 28),(R u28 Z1429 28)⟩,⟨(R u107 Z2269 107),(R Z7298 u16 16),(R u107 Z2269 107),(R u107 Z2269 107)⟩,(R Z3258 u128 128)⟩,⟨⟨Z772,(R (R (R Z4987 u56 56) u90 90) u120 120),Z772,Z772⟩,⟨(R u64 (R u28 Z1643 28) 64),(R Z6278 u16 16),(R u64 (R u28 Z1643 28) 64),(R u64 (R u28 Z1643 28) 64)⟩,⟨(R u49 Z2491 49),Z7435,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3525⟩⟩,⟨⟨⟨Z163,Z3868,Z163,Z163⟩,⟨(R Z1039 u92 92),(R (R Z5288 u56 56) u120 120),(R Z1039 u92 92),(R Z1039 u92 92)⟩,⟨Z1972,Z6869,Z1972,Z1972⟩,(R u49 Z2694 49)⟩,⟨⟨Z348,(R (R (R Z4354 u56 56) u86 86) u120 120),Z348,Z348⟩,⟨(R u87 Z1235 87),(R Z5611 u90 90),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7086,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,(R u107 Z3044 107)⟩,⟨⟨(R u43 Z521 43),(R (R (R Z4809 u56 56) u86 86) u120 120),(R u43 Z521 43),(R u43 Z521 43)⟩,⟨Z1499,(R (R Z5819 u56 56) u120 120),Z1499,Z1499⟩,⟨(R u45 Z2309 45),(R Z7321 u16 16),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3345⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5033,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1754,Z6402,Z1754,Z1754⟩,⟨(R u113 Z2517 113),Z7535,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3632⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p28986 ok28986)
