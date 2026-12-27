import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1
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
private def s21679 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 7379382255796850196496) (lf 57349) (lf 57349)) (node (lf 26940786663433) (lf 9298113871936450363438) (lf 26940786663433) (lf 26940786663433)) (lf 6912811079) (lf 8657952873)) (node (node (lf 6198790635083801870468) (lf 9297933715856727310360) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 131403519221903) (lf 116561923440716) (lf 131403519221903) (lf 131403519221903)) (lf 1712209) (lf 115457138711704186097745982)) (node (node (lf 1140957193) (lf 918836583665713180) (lf 1140957193) (lf 1140957193)) (node (lf 1499191) (lf 7010555458514021908492) (lf 1499191) (lf 1499191)) (lf 761931) (lf 3506487)) (node (node (lf 3959676955) (lf 9371900844932887904296) (lf 3959676955) (lf 3959676955)) (node (lf 69823350956079) (lf 8707718983484380266544) (lf 69823350956079) (lf 69823350956079)) (lf 16443580645) (lf 3219847))) (node (node (node (lf 7158066364012550996100) (lf 9297870661063897497616) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 11342749833) (lf 112162266251316) (lf 11342749833) (lf 11342749833)) (lf 114912455614601) (lf 64329148440629)) (node (node (lf 13624500363) (lf 7527136356769936703512) (lf 13624500363) (lf 13624500363)) (node (lf 3288719401) (lf 950352989393338382) (lf 3288719401) (lf 3288719401)) (lf 696403) (lf 141304359002305)) (node (node (lf 792713258540826760) (lf 7527046288075924013086) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12953510057) (lf 6494019607249497178132) (lf 12953510057) (lf 12953510057)) (lf 1663131) (lf 3375433)) (node (node (lf 104464276209806) (lf 102266124582956) (lf 104464276209806) (lf 104464276209806)) (node (lf 106115691307167) (lf 9003056057440805912656) (lf 106115691307167) (lf 106115691307167)) (lf 16040911015) (lf 107212047613968))) (node (node (node (lf 11074183301) (lf 9297942718657935556624) (lf 11074183301) (lf 11074183301)) (node (lf 1417261) (lf 7822347328837284118582) (lf 1417261) (lf 1417261)) (lf 44535388872717) (lf 8523800631)) (node (node (lf 918813498284261508) (lf 9371900836136794882072) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 106114751766673) (lf 1153052355081388115) (lf 106114751766673) (lf 106114751766673)) (lf 9003002017000365523092) (lf 3473689)) (node (node (lf 99516071190675) (lf 102265185058846) (lf 99516071190675) (lf 99516071190675)) (node (lf 11585104751532957909018) (lf 9002947938064399990804) (lf 11585104751532957909018) (lf 11585104751532957909018)) (lf 778319) (lf 3539279)) (node (node (lf 417827) (lf 138550008840236) (lf 417827) (lf 417827)) (lf 4362592305) (lf 16040943787) (lf 1597468))) (node (node (node (lf 40134926082057) (lf 139647641436176) (lf 40134926082057) (lf 40134926082057)) (node (lf 15906218149) (lf 7822320312737077985344) (lf 15906218149) (lf 15906218149)) (lf 1695823) (lf 2072701)) (node (node (lf 113811198713999) (lf 954857684640038940) (lf 113811198713999) (lf 113811198713999)) (node (lf 29140480991253) (lf 8781695088973470040072) (lf 29140480991253) (lf 29140480991253)) (lf 1728663) (lf 3309861)) (node (node (lf 10268893331) (lf 94569274638376) (lf 10268893331) (lf 10268893331)) (node (lf 16980025517) (lf 8781695104366632828964) (lf 16980025517) (lf 16980025517)) (lf 1925351) (lf 3490139)) (node (node (lf 8412526037914533249156) (lf 102266258800686) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1663171) (lf 8523735119) (lf 13087801408)))) (node (node (node (node (lf 1106053) (lf 711647907975233552) (lf 1106053) (lf 1106053)) (node (lf 57727649128485) (lf 9372080992216517935150) (lf 57727649128485) (lf 57727649128485)) (lf 8486430125394151096454) (lf 7315726385)) (node (node (lf 7379454317793767399556) (lf 7822203197156533583896) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 131404458746023) (lf 9371900865823608832078) (lf 131404458746023) (lf 131404458746023)) (lf 44535523123217) (lf 141304358887615)) (node (node (lf 5435957261) (lf 954868679756480540) (lf 5435957261) (lf 5435957261)) (node (lf 11437512784544503578662) (lf 9002803818478277361676) (lf 11437512784544503578662) (lf 11437512784544503578662)) (lf 1007691) (lf 3440955)) (node (node (lf 12550627475) (lf 6715425585324827770924) (lf 12550627475) (lf 12550627475)) (node (lf 69823216705591) (lf 8781587024572645507120) (lf 69823216705591) (lf 69823216705591)) (lf 15906676933) (lf 3441021))) (node (node (node (lf 1409392645) (lf 92368640737296) (lf 1409392645) (lf 1409392645)) (node (lf 15637815465) (lf 116560312827956) (lf 15637815465) (lf 15637815465)) (lf 8560262142083443769540) (lf 112434676543674628493180980)) (node (node (lf 42333143965709) (lf 9298023787849274884120) (lf 42333143965709) (lf 42333143965709)) (node (lf 3288703017) (lf 950352991003951142) (lf 3288703017) (lf 3288703017)) (lf 1728707) (lf 3252619)) (node (node (lf 3422724115) (lf 9371720695450234617886) (lf 3422724115) (lf 3422724115)) (node (lf 12953493657) (lf 9002803822876323872788) (lf 12953493657) (lf 12953493657)) (lf 6241820749) (lf 3490121)) (node (node (lf 2080612369) (lf 7527172396562072010796) (lf 2080612369) (lf 2080612369)) (node (lf 140200551866551) (lf 9445795942803289505896) (lf 140200551866551) (lf 140200551866551)) (lf 7047274569) (lf 13087408144))) (node (node (node (lf 2617319431) (lf 9371756716550672252944) (lf 2617319431) (lf 2617319431)) (node (lf 24741897609229) (lf 139650191573046) (lf 24741897609229) (lf 24741897609229)) (lf 100344827885064449117683724) (lf 17114783975)) (node (node (lf 1171471) (lf 864777994168942620) (lf 1171471) (lf 1171471)) (node (lf 864788446912512144) (lf 8559955857719852957704) (lf 864788446912512144) (lf 864788446912512144)) (lf 729111) (lf 3391773)) (node (node (lf 117110136316053) (lf 7600923336363444011038) (lf 117110136316053) (lf 117110136316053)) (node (lf 12819325099) (lf 9445804903823055896596) (lf 12819325099) (lf 12819325099)) (lf 17248755921) (lf 3473749)) (node (node (lf 1466531) (lf 6862999539014284247086) (lf 1466531) (lf 1466531)) (lf 12953575601) (lf 8389501005) (lf 13087522846))) (node (node (node (lf 79791760605869320014209028) (lf 864774695634042904) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 34637904994347) (lf 113262583201856) (lf 34637904994347) (lf 34637904994347)) (lf 100949364644900102929465358) (lf 14020102025499227553884)) (node (node (lf 113810124955783) (lf 837765192095219740) (lf 113810124955783) (lf 113810124955783)) (node (lf 1387172460461703204) (lf 8559955859918876213260) (lf 1387172460461703204) (lf 1387172460461703204)) (lf 1108004269683425430) (lf 3244331)) (node (node (lf 10671546515) (lf 100066832859176) (lf 10671546515) (lf 10671546515)) (node (lf 138551351525548) (lf 8707655927592038826022) (lf 138551351525548) (lf 138551351525548)) (lf 1925315) (lf 3228003)) (node (node (lf 88859811084653856798556166) (lf 105564793733166) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 46734143692805) (lf 69826438094895) (lf 13825761358)))) (node (node (node (node (lf 1597573) (lf 864770297587531792) (lf 1597573) (lf 1597573)) (node (lf 11879653543) (lf 9297978767246163886132) (lf 11879653543) (lf 11879653543)) (lf 57729796874309) (lf 13577380159482921549904)) (node (node (lf 2885804043) (lf 98966247473176) (lf 2885804043) (lf 2885804043)) (node (lf 8781505959783715651726) (lf 139652204838996) (lf 8781505959783715651726) (lf 8781505959783715651726)) (lf 5436416017) (lf 1153061708850118846)) (node (node (lf 114908697059469) (lf 13690830876) (lf 114908697059469) (lf 114908697059469)) (node (lf 12282388647) (lf 8781713105571002810380) (lf 12282388647) (lf 12282388647)) (lf 1810643) (lf 3408193)) (node (node (lf 1946329101) (lf 6863008545114027376684) (lf 1946329101) (lf 1946329101)) (node (lf 69823216672815) (lf 8781587032269226901566) (lf 69823216672815) (lf 69823216672815)) (lf 15369543845) (lf 3359103))) (node (node (node (lf 4630814725) (lf 7527046280379342618640) (lf 4630814725) (lf 4630814725)) (node (lf 32438747504683) (lf 139650057355316) (lf 32438747504683) (lf 32438747504683)) (lf 8560262142083443769480) (lf 1135041812513980628)) (node (node (lf 80999653353768227677749252) (lf 9298059816646293913624) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 3288670225) (lf 950367284923760682) (lf 3288670225) (lf 3288670225)) (lf 64327135043605) (lf 3547567)) (node (node (lf 46732801122323) (lf 9297969747952281223198) (lf 46732801122323) (lf 46732801122323)) (node (lf 105565331554456) (lf 9445534687845413175316) (lf 105565331554456) (lf 105565331554456)) (lf 6241755165) (lf 3457357)) (node (node (lf 4362330129) (lf 112161729380396) (lf 4362330129) (lf 4362330129)) (lf 105015642808479) (lf 1049465172316979368) (lf 819744752580083736))) (node (node (node (lf 13355786375) (lf 7527136352371890192400) (lf 13355786375) (lf 13355786375)) (node (lf 59926672416805) (lf 112162668904506) (lf 59926672416805) (lf 59926672416805)) (lf 130306155323589) (lf 8523849851)) (node (node (lf 43432789794823) (lf 954849988058529820) (lf 43432789794823) (lf 43432789794823)) (node (lf 92487031301390908245950482) (lf 8781388844198808289288) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (lf 974871) (lf 3522845)) (node (node (lf 7822230218758660702340) (lf 109961766567966) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 12953542829) (lf 8781397866791225835556) (lf 12953542829) (lf 12953542829)) (lf 17181671632) (lf 3408215)) (node (node (lf 88255274414894044227608610) (lf 7084369475098456277038) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (lf 1581233) (lf 1135037413930598604) (lf 11544059948))) (node (node (node (lf 84122371432581) (lf 6346391613663047041048) (lf 84122371432581) (lf 84122371432581)) (node (lf 34637770711055) (lf 112163608428616) (lf 34637770711055) (lf 34637770711055)) (lf 113813078204559) (lf 17249050869)) (node (node (lf 7600842263877932630150) (lf 11677319196) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 16443154611) (lf 6493992581253686394892) (lf 16443154611) (lf 16443154611)) (lf 5973286937) (lf 3522863)) (node (node (lf 1677893641) (lf 105564391079976) (lf 1677893641) (lf 1677893641)) (node (lf 35738356244535) (lf 9445588740936546369574) (lf 35738356244535) (lf 35738356244535)) (lf 1876069) (lf 3408241)) (node (node (lf 6715398561535624495238) (lf 112161863598126) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 117111747289221) (lf 1144045712696983758) (lf 1144030862041055299)))) (node (node (node (node (lf 1204363) (lf 6346391609265000529936) (lf 1204363) (lf 1204363)) (node (lf 15637749927) (lf 7822284277342989189172) (lf 15637749927) (lf 15637749927)) (lf 99135754527527676485877828) (lf 7852679219)) (node (node (lf 10403029131) (lf 7084387477402337886232) (lf 10403029131) (lf 10403029131)) (node (lf 35737416622125) (lf 950352989259120652) (lf 35737416622125) (lf 35737416622125)) (lf 14027448465) (lf 70927023841345)) (node (node (lf 97316510998665) (lf 16912449564) (lf 97316510998665) (lf 97316510998665)) (node (lf 135802505322663) (lf 6272631656766815633428) (lf 135802505322663) (lf 135802505322663)) (lf 1728715) (lf 3522881)) (node (node (lf 86441664369572064459407374) (lf 9297978762848117375020) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 140200686117051) (lf 8707800059272789360708) (lf 140200686117051) (lf 140200686117051)) (lf 7449927719) (lf 3473791))) (node (node (node (lf 13221568645) (lf 9371720687753653223440) (lf 13221568645) (lf 13221568645)) (node (lf 6862972516324592599178) (lf 9371783759039157452854) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 99740291179273090748661770) (lf 9298262528114529304756)) (node (node (lf 95117487743109) (lf 113259898847256) (lf 95117487743109) (lf 95117487743109)) (node (lf 97318524526737) (lf 1071972721200316458) (lf 97318524526737) (lf 97318524526737)) (lf 102762974726246480931749908) (lf 3293461)) (node (node (lf 46732801187861) (lf 100066161770526) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638576115755) (lf 7674728321559367811092) (lf 34638576115755) (lf 34638576115755)) (lf 2072797) (lf 3408207)) (node (node (lf 4362280977) (lf 9298086849239174463532) (lf 4362280977) (lf 4362280977)) (lf 9371810785588751548590) (lf 7449960523) (lf 10201096216))) (node (node (node (lf 13356032135) (lf 113259361976336) (lf 13356032135) (lf 13356032135)) (node (lf 11879686309) (lf 9298113878533520130106) (lf 11879686309) (lf 11879686309)) (lf 8707854109071898132676) (lf 17114833147)) (node (node (lf 87420906365063) (lf 819749693805658140) (lf 87420906365063) (lf 87420906365063)) (node (lf 8929061901273753084066) (lf 7010555456314998652936) (lf 8929061901273753084066) (lf 8929061901273753084066)) (lf 2023641) (lf 3490079)) (node (node (lf 3691192343) (lf 116558836432926) (lf 3691192343) (lf 3691192343)) (node (lf 16980074669) (lf 7010555471708161441828) (lf 16980074669) (lf 16980074669)) (lf 1925349) (lf 3539287)) (node (node (lf 99517413531813) (lf 7379535394676855488558) (lf 99517413531813) (lf 99517413531813)) (lf 565315) (lf 1135037413527748780) (lf 13087719478))) (node (node (node (lf 92919001391241) (lf 9297870665461944008728) (lf 92919001391241) (lf 92919001391241)) (node (lf 105015240155303) (lf 9371900862525073948744) (lf 105015240155303) (lf 105015240155303)) (lf 936862535504150670) (lf 9445872513900345131228)) (node (node (lf 26939175854093) (lf 1144013269854748700) (lf 26939175854093) (lf 26939175854093)) (node (lf 12148056213) (lf 6494019602851450667020) (lf 12148056213) (lf 12148056213)) (lf 1777865) (lf 3506485)) (node (node (lf 972861642219094152) (lf 112161460944936) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 35738356211759) (lf 7010555475006696325162) (lf 35738356211759) (lf 35738356211759)) (lf 7852564549) (lf 3506545)) (node (node (lf 1384489) (lf 113261375242286) (lf 1384489) (lf 1384489)) (lf 8412670170696942895236) (lf 1144045712428351662) (lf 17047249022))))) (node (node (node (node (node (lf 90119) (lf 7526956208386795044880) (lf 90119) (lf 90119)) (node (lf 57727649128487) (lf 9371900848231422787630) (lf 57727649128487) (lf 57727649128487)) (lf 13893181639) (lf 7449944113)) (node (node (lf 7379382255801213173892) (lf 6715398552731947221016) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 131403384971431) (lf 138552156323916) (lf 131403384971431) (lf 131403384971431)) (lf 44535523156041) (lf 115457138711701987074490430)) (node (node (lf 26939175837705) (lf 12482723868) (lf 26939175837705) (lf 26939175837705)) (node (lf 30239992635415) (lf 7674638245168773726220) (lf 30239992635415) (lf 30239992635415)) (lf 1007709) (lf 3522871)) (node (node (lf 10671579283) (lf 138549740404776) (lf 10671579283) (lf 10671579283)) (node (lf 69823350956063) (lf 8707746005082144538672) (lf 69823350956063) (lf 69823350956063)) (lf 15638241477) (lf 3375485))) (node (node (node (lf 872488965) (lf 6862945479326081286160) (lf 872488965) (lf 872488965)) (node (lf 15637749925) (lf 9298077846437966217268) (lf 15637749925) (lf 15637749925)) (lf 114912455598217) (lf 68727329300565)) (node (node (lf 7453250302387237781643) (lf 7600923333064909127704) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 35737416622097) (lf 950352989795991572) (lf 35737416622097) (lf 35737416622097)) (lf 942163) (lf 17249067201)) (node (node (lf 936828446616682632) (lf 7600833264370896437278) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12953510041) (lf 8707628896098669903892) (lf 12953510041) (lf 12953510041)) (lf 2056347) (lf 3408201)) (node (node (lf 104464276177038) (lf 9297996777246626889772) (lf 104464276177038) (lf 104464276177038)) (node (lf 140200686117039) (lf 8781713142954398154832) (lf 140200686117039) (lf 140200686117039)) (lf 16577781927) (lf 756694357259911184))) (node (node (node (lf 13221666949) (lf 7527082309176361648144) (lf 13221666949) (lf 13221666949)) (node (lf 26941055131685) (lf 113261912113206) (lf 26941055131685) (lf 26941055131685)) (lf 59928551661581) (lf 7986798647)) (node (node (lf 918828891648401546) (lf 138548666662936) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 106114751733905) (lf 1153055653616320595) (lf 106114751733905) (lf 106114751733905)) (lf 778329) (lf 3490073)) (node (node (lf 117108257235091) (lf 9371783745845017919518) (lf 117108257235091) (lf 117108257235091)) (node (lf 11585104751532957843482) (lf 8707908119275567382548) (lf 11585104751532957843482) (lf 11585104751532957843482)) (lf 1040479) (lf 3375445)) (node (node (lf 1351843) (lf 139649520484396) (lf 1351843) (lf 1351843)) (lf 70922862583857) (lf 15772246187) (lf 783715955963707422))) (node (node (node (lf 79790579942186610048679940) (lf 711652306021744664) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 130303739076749) (lf 109964048269376) (lf 130303739076749) (lf 130303739076749)) (lf 44535523139599) (lf 70926889558125)) (node (node (lf 96217938911371) (lf 11543085084) (lf 96217938911371) (lf 96217938911371)) (node (lf 64324987412517) (lf 8707502790911056789516) (lf 64324987412517) (lf 64324987412517)) (lf 2023623) (lf 3162407)) (node (node (lf 10671562903) (lf 95668786282536) (lf 10671562903) (lf 10671562903)) (node (lf 105565599989932) (lf 8560054953404329705510) (lf 105565599989932) (lf 105565599989932)) (lf 1990887) (lf 3539291)) (node (node (lf 8412526040113556504708) (lf 9297996778346138517550) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1613893) (lf 8523735087) (lf 13423108168)))) (node (node (node (node (lf 1138821) (lf 774698303697944592) (lf 1138821) (lf 1138821)) (node (lf 57727112224777) (lf 6863008549512073887796) (lf 57727112224777) (lf 57727112224777)) (lf 1646665) (lf 8657936433)) (node (node (lf 1138699) (lf 95667712540696) (lf 1138699) (lf 1138699)) (node (lf 131403384938639) (lf 138552290541646) (lf 131403384938639) (lf 131403384938639)) (lf 5436465169) (lf 1153061709118619886)) (node (node (lf 3288473609) (lf 12885426204) (lf 3288473609) (lf 3288473609)) (node (lf 11437512784544503578646) (lf 8707718963693170966540) (lf 11437512784544503578646) (lf 11437512784544503578646)) (lf 614427) (lf 3506491)) (node (node (lf 12550627467) (lf 7527082324569524437036) (lf 12550627467) (lf 12550627467)) (node (lf 34638576082975) (lf 8707908134668730171440) (lf 34638576082975) (lf 34638576082975)) (lf 15906676901) (lf 3473789))) (node (node (node (lf 2483134469) (lf 9371702673355143708688) (lf 2483134469) (lf 2483134469)) (node (lf 15637749897) (lf 9298113875234985246772) (lf 15637749897) (lf 15637749897)) (lf 7969930299079227113608) (lf 139104664461525)) (node (node (lf 42334217707533) (lf 9371810764144247308312) (lf 42334217707533) (lf 42334217707533)) (node (lf 4362477613) (lf 950356289807319082) (lf 4362477613) (lf 4362477613)) (lf 1990867) (lf 3293443)) (node (node (lf 12013707411) (lf 95668115193886) (lf 12013707411) (lf 12013707411)) (node (lf 12148088985) (lf 9445525680646158417940) (lf 12148088985) (lf 12148088985)) (lf 8389369941) (lf 3293515)) (node (node (lf 4362330141) (lf 7822320301741961707564) (lf 4362330141) (lf 4362330141)) (node (lf 105015911243935) (lf 9445831973799331790956) (lf 105015911243935) (lf 105015911243935)) (lf 7047028777) (lf 107212584484888))) (node (node (node (lf 2617368583) (lf 100065222246416) (lf 2617368583) (lf 2617368583)) (node (lf 59926403964965) (lf 105565599039546) (lf 59926403964965) (lf 59926403964965)) (lf 100344827939109294114947084) (lf 17114783927)) (node (node (lf 43432789811215) (lf 900806791724777500) (lf 43432789811215) (lf 43432789811215)) (node (lf 864788446778294416) (lf 6125057697579801018376) (lf 864788446778294416) (lf 864788446778294416)) (lf 680007) (lf 3440925)) (node (node (lf 810731505810817156) (lf 105563719991326) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 12550758555) (lf 9445831925420820168724) (lf 12550758555) (lf 12550758555)) (lf 140752254075088) (lf 3490133)) (node (node (lf 1351717) (lf 7527082325669036064814) (lf 1351717) (lf 1351717)) (lf 12953575601) (lf 8389500973) (lf 810740302842593320))) (node (node (node (lf 84122371432583) (lf 918817891967795224) (lf 84122371432583) (lf 84122371432583)) (node (lf 26941189316623) (lf 116561118134336) (lf 26941189316623) (lf 26941189316623)) (lf 100949364644900102929432590) (lf 14020088513050675347548)) (node (node (lf 113811198828687) (lf 864786790262095900) (lf 113811198828687) (lf 113811198828687)) (node (lf 1387172460461703188) (lf 9002677717688710758412) (lf 1387172460461703188) (lf 1387172460461703188)) (lf 1777753) (lf 3309867)) (node (node (lf 10671546503) (lf 102265856147496) (lf 10671546503) (lf 10671546503)) (node (lf 138550948823212) (lf 8781442903887011250214) (lf 138550948823212) (lf 138550948823212)) (lf 1925283) (lf 3309923)) (node (node (lf 88859811120682653817520134) (lf 109962840309806) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 97926681079912863791333380) (lf 140203773485231) (lf 13826023502)))) (node (node (node (node (lf 1138823) (lf 9663905808) (lf 1138823) (lf 1138823)) (node (lf 97318121824393) (lf 7600896326860307644468) (lf 97318121824393) (lf 97318121824393)) (lf 44535120437257) (lf 13577380159482921353264)) (node (node (lf 5033287691) (lf 7084369463003828371480) (lf 5033287691) (lf 5033287691)) (node (lf 8781505959783715618958) (lf 9372081013107238862932) (lf 8781505959783715618958) (lf 8781505959783715618958)) (lf 14027448525) (lf 1148555360443678910)) (node (node (lf 97316511015049) (lf 1135019264605519900) (lf 97316511015049) (lf 97316511015049)) (node (lf 12819292327) (lf 9003074034455920082956) (lf 12819292327) (lf 12819292327)) (lf 1810635) (lf 3440961)) (node (node (lf 10478164980977407000588) (lf 7527091331768779194412) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 69823216672799) (lf 9002947961154144174142) (lf 69823216672799) (lf 69823216672799)) (lf 1892455) (lf 3383707))) (node (node (node (lf 9463472261) (lf 7600833256674315042832) (lf 9463472261) (lf 9463472261)) (node (lf 90068884478223274941366282) (lf 7084387493895012302902) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 8560262142083443753096) (lf 1135041812513980596)) (node (node (lf 81000834017446539126980612) (lf 112160387203096) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 4362477585) (lf 950373881993625642) (lf 4362477585) (lf 4362477585)) (lf 102762974726248130400632900) (lf 3293449)) (node (node (lf 29139004497941) (lf 9371756724247253647390) (lf 29139004497941) (lf 29139004497941)) (node (lf 100067639099544) (lf 8781505944386189901844) (lf 100067639099544) (lf 100067639099544)) (lf 8389369885) (lf 3490125)) (node (node (lf 1946361873) (lf 9298077842039919706156) (lf 1946361873) (lf 1946361873)) (lf 140200551833775) (lf 128108541313192) (lf 954852741401444376))) (node (node (node (lf 11208351879) (lf 105562780467216) (lf 11208351879) (lf 11208351879)) (node (lf 59926672416781) (lf 7822347331036307374138) (lf 59926672416781) (lf 59926672416781)) (lf 114912724033677) (lf 8389615675)) (node (node (lf 43433863667727) (lf 10603446300) (lf 43433863667727) (lf 43433863667727)) (node (lf 92487031319405306755432466) (lf 6494001586253917896712) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (lf 103367511432038938879508502) (lf 3359007)) (node (node (lf 954862087049461892) (lf 112160789856286) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 16980123835) (lf 6494019616045590200356) (lf 16980123835) (lf 16980123835)) (lf 17181638864) (lf 3424599)) (node (node (lf 88255274378863047984037892) (lf 7527091332868290822190) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 2105537) (lf 1135037413930598572) (lf 13087703092))) (node (node (node (lf 92918464454789) (lf 7526983234382605828120) (lf 92918464454789) (lf 92918464454789)) (node (lf 61026049777679) (lf 7822347338732888768584) (lf 61026049777679) (lf 61026049777679)) (lf 131405532717199) (lf 17249050861)) (node (node (lf 7600842271574581174410) (lf 1135002771930857500) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 1482917) (lf 7010501415318493364236) (lf 1482917) (lf 1482917)) (lf 1777877) (lf 3162419)) (node (node (lf 10330573011789929414664) (lf 7822320299542938452008) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738356244527) (lf 8781695105466144456742) (lf 35738356244527) (lf 35738356244527)) (lf 7852597349) (lf 3441009)) (node (node (lf 8486322024707362447522) (lf 9298077843139431333934) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 8412670172896167502018) (lf 1144045712696983726) (lf 16912769148)))) (node (node (node (node (lf 1597579) (lf 6641539514444890226704) (lf 1597579) (lf 1597579)) (node (lf 128104447402121) (lf 105565196386356) (lf 128104447402121) (lf 128104447402121)) (lf 99135164195684672269221896) (lf 16443662515)) (node (node (lf 11476787339) (lf 7822257240352062128152) (lf 11476787339) (lf 11476787339)) (node (lf 26941189365777) (lf 950356287794053132) (lf 26941189365777) (lf 26941189365777)) (lf 14027432137) (lf 8658083905)) (node (node (lf 114908697043081) (lf 17046683676) (lf 114908697043081) (lf 114908697043081)) (node (lf 9076653868811560468630) (lf 6493992585651732906004) (lf 9076653868811560468630) (lf 9076653868811560468630)) (lf 2056403) (lf 3547567)) (node (node (lf 105014032031887) (lf 9371765739143089799212) (lf 105014032031887) (lf 105014032031887)) (node (lf 106115691372719) (lf 8707908145663846449220) (lf 106115691372719) (lf 106115691372719)) (lf 16040927463) (lf 3506559))) (node (node (node (lf 10000375941) (lf 6715398548333900709904) (lf 10000375941) (lf 10000375941)) (node (lf 8633913991695816810658) (lf 105565330604086) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 8634004080183119200394) (lf 1135041811574325428)) (node (node (lf 112709673787525) (lf 9298086838244058185752) (lf 112709673787525) (lf 112709673787525)) (node (lf 97318524493969) (lf 1098994318964588586) (lf 97318524493969) (lf 97318524493969)) (lf 9003002018649834406084) (lf 3375385)) (node (node (lf 46732801122309) (lf 9371765731446508404766) (lf 46732801122309) (lf 46732801122309)) (node (lf 67623924949035) (lf 9002893894868871446548) (lf 67623924949035) (lf 67623924949035)) (lf 14832804045) (lf 3440975)) (node (node (lf 303139) (lf 9371873825534146887724) (lf 303139) (lf 303139)) (lf 9371810785588483047582) (lf 16040960235) (lf 13087473688))) (node (node (node (lf 7305658333200028598407) (lf 9371873810140984098832) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 15906250925) (lf 9371900854828492554298) (lf 15906250925) (lf 15906250925)) (lf 8117504253868195217548) (lf 16980598971)) (node (node (lf 96216999387271) (lf 837764092583575580) (lf 96216999387271) (lf 96216999387271)) (node (lf 8929043885775664726162) (lf 8560081958509419560968) (lf 8929043885775664726162) (lf 8929043885775664726162)) (lf 1777815) (lf 3178789)) (node (node (lf 3691175955) (lf 9371900839435329765406) (lf 3691175955) (lf 3691175955)) (node (lf 12953493677) (lf 8560081973902582349860) (lf 12953493677) (lf 12953493677)) (lf 1990885) (lf 3359067)) (node (node (lf 6641602578041397330052) (lf 7527109347266800336942) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 614467) (lf 1957999) (lf 12483584058))) (node (node (node (lf 110511187435657) (lf 92369177608216) (lf 110511187435657) (lf 110511187435657)) (node (lf 97318524477583) (lf 138551887888456) (lf 97318524477583) (lf 97318524477583)) (lf 1071971074416656526) (lf 2089087)) (node (node (lf 1140973577) (lf 927841584031383580) (lf 1140973577) (lf 1140973577)) (node (lf 16443154597) (lf 7010528436916257636364) (lf 16443154597) (lf 16443154597)) (lf 1777817) (lf 3359031)) (node (node (lf 1269787) (lf 7822347321140702724136) (lf 1269787) (lf 1269787)) (node (lf 35738356211743) (lf 8707655929791062081578) (lf 35738356211743) (lf 35738356211743)) (lf 7852564517) (lf 3277173)) (node (node (lf 26940786663461) (lf 9298086850338686091310) (lf 26940786663461) (lf 26940786663461)) (lf 8412670172895966150788) (lf 7449976937) (lf 684626310076760080))))) (node (node (node (node (node (lf 155655) (lf 83572547584016) (lf 155655) (lf 155655)) (node (lf 57727112241161) (lf 138550143057966) (lf 57727112241161) (lf 57727112241161)) (lf 13490512007) (lf 8657936489)) (node (node (lf 7379454313395251101828) (lf 6862972505321892069400) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 105015105904783) (lf 139651667968076) (lf 105015105904783) (lf 105015105904783)) (lf 5436465229) (lf 115457101795695841518534718)) (node (node (lf 44531361882121) (lf 900825483422728220) (lf 44531361882121) (lf 44531361882121)) (node (lf 65424633258023) (lf 8707655913298387664908) (lf 65424633258023) (lf 65424633258023)) (lf 680011) (lf 3359035)) (node (node (lf 10671579275) (lf 139649252048936) (lf 10671579275) (lf 10671579275)) (node (lf 34638576148527) (lf 9445615768031868780592) (lf 34638576148527) (lf 34638576148527)) (lf 15638241445) (lf 3391869))) (node (node (node (lf 2483101701) (lf 7084306408210998558736) (lf 2483101701) (lf 2483101701)) (node (lf 128104447385737) (lf 113261777895476) (lf 128104447385737) (lf 128104447385737)) (lf 128106595131529) (lf 68727329169461)) (node (node (lf 1155085) (lf 7822284261949826400280) (lf 1155085) (lf 1155085)) (node (lf 4362477615) (lf 1071938082557288468) (lf 4362477615) (lf 4362477615)) (lf 679955) (lf 17249050817)) (node (node (lf 936845489248256136) (lf 94568603549726) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12282306713) (lf 9002776801278559600660) (lf 12282306713) (lf 12282306713)) (lf 1126020867216195738) (lf 3424585)) (node (node (lf 855771350710796430) (lf 9371783753541599313964) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 140200686117023) (lf 9003074071839315427408) (lf 140200686117023) (lf 140200686117023)) (lf 15503777959) (lf 878294295977984016))) (node (node (node (lf 13221798021) (lf 98965710602256) (lf 13221798021) (lf 13221798021)) (node (lf 26941055131661) (lf 116560447045686) (lf 26941055131661) (lf 26941055131661)) (lf 100344827939109294114947140) (lf 17114783987)) (node (node (lf 918828891447050372) (lf 139648178307096) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 864788446912544936) (lf 5460866824533992112136) (lf 864788446912544936) (lf 864788446912544936)) (lf 729159) (lf 3522841)) (node (node (lf 99516071190661) (lf 7379562407478526738462) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124557991190806554) (lf 9003056024455457079316) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (lf 778271) (lf 3391829)) (node (node (lf 1368227) (lf 9372080991117006307372) (lf 1368227) (lf 1368227)) (lf 1441222253865320496) (lf 1941613) (lf 810737553727979550))) (node (node (node (lf 79791760605864921497911300) (lf 774702701744455704) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 8707655931444491223180) (lf 112163071557696) (lf 8707655931444491223180) (lf 8707655931444491223180)) (lf 100949364644900102929465414) (lf 14020102025499227619436)) (node (node (lf 113810124955787) (lf 1135001672419213340) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987412501) (lf 6493920523659648335884) (lf 64324987412501) (lf 64324987412501)) (lf 1630359) (lf 3211559)) (node (node (lf 10268893319) (lf 98967321215016) (lf 10268893319) (lf 10268893319)) (node (lf 1135012671697354924) (lf 7010555472807673069606) (lf 1135012671697354924) (lf 1135012671697354924)) (lf 1892547) (lf 3318163)) (node (node (lf 1368103) (lf 9371783754641110941742) (lf 1368103) (lf 1368103)) (lf 46734412161093) (lf 7449731119) (lf 13423370312)))) (node (node (node (node (lf 1204357) (lf 783705503086903312) (lf 1204357) (lf 1204357)) (node (lf 57727649128457) (lf 7600878312461798129716) (lf 57727649128457) (lf 57727649128457)) (lf 40136939708425) (lf 8657903665)) (node (node (lf 1006739467) (lf 9297942723055982067736) (lf 1006739467) (lf 1006739467)) (node (lf 131404458745999) (lf 139651802185806) (lf 131404458745999) (lf 131404458745999)) (lf 5436448841) (lf 1153061709118619838)) (node (node (lf 44533509398537) (lf 13422362652) (lf 44533509398537) (lf 44533509398537)) (node (lf 11437512784544503480342) (lf 8707800028486463782924) (lf 11437512784544503480342) (lf 11437512784544503480342)) (lf 1007643) (lf 3522875)) (node (node (lf 1946378253) (lf 98967589650476) (lf 1946378253) (lf 1946378253)) (node (lf 69823216705583) (lf 9003074054247129382960) (lf 69823216705583) (lf 69823216705583)) (lf 16443547845) (lf 3506557))) (node (node (node (lf 2483200005) (lf 6715389541134645952528) (lf 2483200005) (lf 2483200005)) (node (lf 8560081976655523119240) (lf 9371900851529957670964) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 8560226109437932765320) (lf 139104664330421)) (node (node (lf 42333143932933) (lf 7822320290746845429784) (lf 42333143932933) (lf 42333143932933)) (node (lf 3288702993) (lf 950357389318963242) (lf 3288702993) (lf 3288702993)) (lf 1728659) (lf 3318163)) (node (node (lf 7748434236364146507923) (lf 7084360459103108497438) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12953395353) (lf 7010564470111323176980) (lf 12953395353) (lf 12953395353)) (lf 6241820701) (lf 3375437)) (node (node (lf 2080579601) (lf 109962706092076) (lf 2080579601) (lf 2080579601)) (lf 140200551866543) (lf 128108541542600) (lf 783715955561054232))) (node (node (node (lf 9597689991) (lf 7527109330774125920272) (lf 9597689991) (lf 9597689991)) (node (lf 59926403964941) (lf 7822320309438543102010) (lf 59926403964941) (lf 59926403964941)) (lf 100344827939107644646129676) (lf 1144050111280365750)) (node (node (lf 43433863553039) (lf 918821190502694940) (lf 43433863553039) (lf 43433863553039)) (node (lf 1466419) (lf 6493992579054663139336) (lf 1466419) (lf 1466419)) (lf 974931) (lf 3473693)) (node (node (lf 954846693886673028) (lf 9298023791147809767454) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 9224227823600260169882) (lf 6494001601647080685604) (lf 9224227823600260169882) (lf 9224227823600260169882)) (lf 14765719760) (lf 3539285)) (node (node (lf 29140078370853) (lf 98967723868206) (lf 29140078370853) (lf 29140078370853)) (lf 17248559295) (lf 7315497005) (lf 11275624488))) (node (node (node (lf 92918464454791) (lf 954846689523630104) (lf 92918464454791) (lf 92918464454791)) (node (lf 61026184060967) (lf 138551351017536) (lf 61026184060967) (lf 61026184060967)) (lf 114912858300559) (lf 14020102025498824900700)) (node (node (lf 6420178585566483398790) (lf 918829986595848220) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 1387172460461588500) (lf 9445399575458545303564) (lf 1387172460461588500) (lf 1387172460461588500)) (lf 5973385289) (lf 3522861)) (node (node (lf 12282224791) (lf 9371783751342576058408) (lf 12282224791) (lf 12282224791)) (node (lf 138551351476396) (lf 8560145025396877279270) (lf 138551351476396) (lf 138551351476396)) (lf 1990851) (lf 3285391)) (node (node (lf 96218610196615) (lf 9298059828740921819182) (lf 96218610196615) (lf 96218610196615)) (lf 97926681115941660810297348) (lf 140203773452463) (lf 14228676692)))) (node (node (node (node (lf 1204359) (lf 1134986279256293392) (lf 1204359) (lf 1204359)) (node (lf 128104984289447) (lf 102266661453876) (lf 128104984289447) (lf 128104984289447)) (lf 57729259970569) (lf 13577380159482652917808)) (node (node (lf 5033517067) (lf 7822239225953552613400) (lf 5033517067) (lf 5033517067)) (node (lf 1450033) (lf 139654889193596) (lf 1450033) (lf 1450033)) (lf 14027448521) (lf 2105473)) (node (node (lf 114908697059465) (lf 13825064988) (lf 114908697059465) (lf 114908697059465)) (node (lf 16577454263) (lf 9445795892225754628108) (lf 16577454263) (lf 16577454263)) (lf 2056413) (lf 3473729)) (node (node (lf 1302559) (lf 7822239236948668891180) (lf 1302559) (lf 1302559)) (node (lf 106115691405495) (lf 8707908142365311565886) (lf 106115691405495) (lf 106115691405495)) (lf 7449944167) (lf 3408255))) (node (node (node (lf 10000343173) (lf 94567664025616) (lf 10000343173) (lf 10000343173)) (node (lf 102816082665643) (lf 7822257256844736544822) (lf 102816082665643) (lf 102816082665643)) (lf 1663051) (lf 1135041812513849524)) (node (node (lf 81000834017453136398098436) (lf 9298077831044803428376) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 97318524526761) (lf 1044951123436044330) (lf 97318524526761) (lf 97318524526761)) (lf 102762089264516544363790356) (lf 3293453)) (node (node (lf 46731190542357) (lf 6863008537417445982238) (lf 46731190542357) (lf 46731190542357)) (node (lf 105565331456152) (lf 9002866873271107174420) (lf 105565331456152) (lf 105565331456152)) (lf 1810645) (lf 3539277)) (node (node (lf 4362313753) (lf 9371864818334892130348) (lf 4362313753) (lf 4362313753)) (lf 140200551833759) (lf 128108407095464) (lf 10200834072))) (node (node (node (lf 13355835527) (lf 109960827043856) (lf 13355835527) (lf 13355835527)) (node (lf 59926403915789) (lf 113262180548666) (lf 59926403915789) (lf 59926403915789)) (lf 130306155323533) (lf 8523833403)) (node (node (lf 87420906365067) (lf 918826688060915740) (lf 87420906365067) (lf 87420906365067)) (node (lf 102816485367955) (lf 8560036922513145774088) (lf 102816485367955) (lf 102816485367955)) (lf 1777875) (lf 3408159)) (node (node (lf 954862087250813060) (lf 9298077834343338311710) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 12550840493) (lf 7010528450110397169700) (lf 12550840493) (lf 12550840493)) (lf 106994141370981130044981282) (lf 3473751)) (node (node (lf 88255274414891845003001860) (lf 100067235512366) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 17248559281) (lf 1067481769849749676) (lf 954863187500105782))) (node (node (node (lf 110510650499205) (lf 7822131139562495524888) (lf 110510650499205) (lf 110510650499205)) (node (lf 91277957943850287122169894) (lf 113263120072776) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (lf 131405532684431) (lf 17249050845)) (node (node (lf 7600842271574581174406) (lf 1144009971319816220) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 1482901) (lf 8707601870102859120652) (lf 1482901) (lf 1482901)) (lf 14564368585) (lf 3375413)) (node (node (lf 10268893333) (lf 109962437656616) (lf 10268893333) (lf 10268893333)) (node (lf 35738356244511) (lf 9445777892120896274470) (lf 35738356244511) (lf 35738356244511)) (lf 7047258149) (lf 3457393)) (node (node (lf 8486285992611741450374) (lf 9371864819434403758126) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 7822338331541218279556) (lf 1076488969238724782) (lf 16913031292)))) (node (node (node (node (lf 1335443) (lf 7526983229984559317008) (lf 1335443) (lf 1335443)) (node (lf 11879653541) (lf 109963242962996) (lf 11879653541) (lf 11879653541)) (lf 99135754527527676485877768) (lf 9224480056519836713138)) (node (node (lf 13624270987) (lf 102264782405656) (lf 13624270987) (lf 13624270987)) (node (lf 3288719405) (lf 1062965519932293132) (lf 3288719405) (lf 3288719405)) (lf 14027432081) (lf 8658067521)) (node (node (lf 114910844559501) (lf 7084306415907579953182) (lf 114910844559501) (lf 114910844559501)) (node (lf 12953510069) (lf 8707601874500905631764) (lf 12953510069) (lf 12953510069)) (lf 1728667) (lf 3178821)) (node (node (lf 87421510402190) (lf 7527109346167288709164) (lf 87421510402190) (lf 87421510402190)) (node (lf 106115691372703) (lf 8781713136357328388164) (lf 106115691372703) (lf 106115691372703)) (lf 15638257831) (lf 3539327))) (node (node (node (lf 11074117765) (lf 6862972500923845558288) (lf 11074117765) (lf 11074117765)) (node (lf 8633859947400709554314) (lf 109963377180726) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 1679437) (lf 2023543)) (node (node (lf 112711552868493) (lf 116558433779736) (lf 112711552868493) (lf 112711552868493)) (node (lf 106114751783057) (lf 1153037514493132842) (lf 106114751783057) (lf 106114751783057)) (lf 8117540287063797563540) (lf 3408153)) (node (node (lf 83418980840616371454885892) (lf 7084387480700872769566) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 11584834533905444192282) (lf 9445615752638705991700) (lf 11584834533905444192282) (lf 11584834533905444192282)) (lf 16980353237) (lf 3457359)) (node (node (lf 319523) (lf 116559775957036) (lf 319523) (lf 319523)) (lf 9371806279240076607646) (lf 16846282987) (lf 107213658325020))) (node (node (node (lf 1122313) (lf 116557896908816) (lf 1122313) (lf 1122313)) (node (lf 130304007577741) (lf 138550948364346) (lf 130304007577741) (lf 130304007577741)) (lf 8707854109071898132620) (lf 17114816755)) (node (node (lf 96217938927759) (lf 918828887084204060) (lf 96217938927759) (lf 96217938927759)) (node (lf 8929061900174174208146) (lf 8707718961494147710984) (lf 8929061900174174208146) (lf 8929061900174174208146)) (lf 1728711) (lf 3195173)) (node (node (lf 3691241495) (lf 138549069316126) (lf 3691241495) (lf 3691241495)) (node (lf 16980123829) (lf 8707655926492527198244) (lf 16980123829) (lf 16980123829)) (lf 1876163) (lf 3391835)) (node (node (lf 8412526040113757855906) (lf 7600896323561772761134) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 1614019) (lf 7449960527) (lf 13087752250))) (node (node (node (lf 110512261177481) (lf 6862963498122637312024) (lf 110512261177481) (lf 110512261177481)) (node (lf 131403519221927) (lf 139651399532616) (lf 131403519221927) (lf 131403519221927)) (lf 1071971074416623758) (lf 115457138711704186634747998)) (node (node (lf 26939175854089) (lf 12214255644) (lf 26939175854089) (lf 26939175854089)) (node (lf 16443154581) (lf 8707628891700623392780) (lf 16443154581) (lf 16443154581)) (lf 14564270233) (lf 3408183)) (node (node (lf 2080612379) (lf 113260972589096) (lf 2080612379) (lf 2080612379)) (node (lf 69823350956087) (lf 8707718980185845383210) (lf 69823350956087) (lf 69823350956087)) (lf 6778560549) (lf 3449251)) (node (node (lf 22542605918217) (lf 9371873826633658515502) (lf 22542605918217) (lf 22542605918217)) (lf 1630279) (lf 7449976913) (lf 6346364587667236257808))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 9297843639466133225488) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 26940786647049) (lf 139649654702126) (lf 26940786647049) (lf 26940786647049)) (lf 13893165191) (lf 7315726417)) (node (node (lf 7379454317793767399558) (lf 7600842268271616311320) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 131403384971407) (lf 116562057658446) (lf 131403384971407) (lf 131403384971407)) (lf 5436465225) (lf 141304358985967)) (node (node (lf 3288473613) (lf 927847081589604380) (lf 3288473613) (lf 3288473613)) (node (lf 11437260579116744491030) (lf 8781442889593360089100) (lf 11437260579116744491030) (lf 11437260579116744491030)) (lf 1007699) (lf 3391803)) (node (node (lf 12550660251) (lf 95669054717996) (lf 12550660251) (lf 12550660251)) (node (lf 34638576148511) (lf 8707800048277673082928) (lf 34638576148511) (lf 34638576148511)) (lf 16443613413) (lf 3416479))) (node (node (node (lf 4630585349) (lf 7379454313390888255504) (lf 4630585349) (lf 4630585349)) (node (lf 11879653513) (lf 9298086853637220974644) (lf 11879653513) (lf 11879653513)) (lf 128107132035209) (lf 64328208916533)) (node (node (lf 24740957921293) (lf 105563317338136) (lf 24740957921293) (lf 24740957921293)) (node (lf 3288719377) (lf 950352990869733412) (lf 3288719377) (lf 3288719377)) (lf 1745107) (lf 141304291885248)) (node (node (lf 936845489248239752) (lf 9297933719155262193694) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12953493673) (lf 8707655917696434176020) (lf 12953493673) (lf 12953493673)) (lf 1810525) (lf 3457353)) (node (node (lf 2080612377) (lf 105564659515436) (lf 2080612377) (lf 2080612377)) (node (lf 105015911309471) (lf 9003074085033454960744) (lf 105015911309471) (lf 105015911309471)) (lf 1908841) (lf 10939924496))) (node (node (node (lf 1006706695) (lf 9297969740255699828752) (lf 1006706695) (lf 1006706695)) (node (lf 59926672416811) (lf 138550679928886) (lf 59926672416811) (lf 59926672416811)) (lf 100344237589254090412032012) (lf 16577880247)) (node (node (lf 918828891648401540) (lf 774706000279355420) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 864788446912544912) (lf 8707493781512778776584) (lf 864788446912544912) (lf 864788446912544912)) (lf 974937) (lf 3375389)) (node (node (lf 117108257235077) (lf 7527136360068471586846) (lf 117108257235077) (lf 117108257235077)) (node (lf 12819325107) (lf 9003074038853966594068) (lf 12819325107) (lf 12819325107)) (lf 17248788689) (lf 3424597)) (node (node (lf 1400995) (lf 6715425586424339398702) (lf 1400995) (lf 1400995)) (lf 1581247) (lf 7315693645) (lf 10940039198))) (node (node (node (lf 79791760605869320014209030) (lf 783709901133414424) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 1433647) (lf 9298077853035035983936) (lf 1433647) (lf 1433647)) (lf 100948774286038799349235726) (lf 14020102025499227619420)) (node (node (lf 96217938911367) (lf 1144008871808172060) (lf 96217938911367) (lf 96217938911367)) (node (lf 64324987297813) (lf 7231790286609372577804) (lf 64324987297813) (lf 64324987297813)) (lf 2023575) (lf 3227943)) (node (node (lf 12282175639) (lf 9371756729744811786280) (lf 12282175639) (lf 12282175639)) (node (lf 138551351525556) (lf 8560081975002093977638) (lf 138551351525556) (lf 138551351525556)) (lf 1990891) (lf 3514795)) (node (node (lf 30239724216359) (lf 7600923345159537033262) (lf 30239724216359) (lf 30239724216359)) (lf 55530505183301) (lf 69826438291535) (lf 13691805772)))) (node (node (node (node (lf 1335429) (lf 837748699420655632) (lf 1335429) (lf 1335429)) (node (lf 11342766245) (lf 100067638165556) (lf 11342766245) (lf 11342766245)) (lf 44535120453641) (lf 7047094321)) (node (node (lf 5033271307) (lf 7084360455804573614104) (lf 5033271307) (lf 5033271307)) (node (lf 7010555477762724118670) (lf 138552693194836) (lf 7010555477762724118670) (lf 7010555477762724118670)) (lf 5436448785) (lf 1153061709118554302)) (node (node (lf 79724190736521) (lf 954875276826345500) (lf 79724190736521) (lf 79724190736521)) (node (lf 12819292339) (lf 8707908114877520871436) (lf 12819292339) (lf 12819292339)) (lf 104576584825608356753915930) (lf 3375425)) (node (node (lf 15944730714125) (lf 9297969755648862617644) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823216705567) (lf 9445795912016963928112) (lf 69823216705567) (lf 69823216705567)) (lf 16443547813) (lf 3539325))) (node (node (node (lf 4630683653) (lf 6862963493724590800912) (lf 4630683653) (lf 4630683653)) (node (lf 1400875) (lf 138550545711156) (lf 1400875) (lf 1400875)) (lf 8560262138234951729288) (lf 134705544077493)) (node (node (lf 42334217805837) (lf 109961363914776) (lf 42334217805837) (lf 42334217805837)) (node (lf 4362477609) (lf 950363986388828202) (lf 4362477609) (lf 4362477609)) (lf 1744981) (lf 3514795)) (node (node (lf 1220629) (lf 98966650126366) (lf 1220629) (lf 1220629)) (node (lf 105565331554472) (lf 9002812830075578630164) (lf 105565331554472) (lf 105565331554472)) (lf 8389369933) (lf 3391821)) (node (node (lf 4362330137) (lf 7600977387255553949740) (lf 4362330137) (lf 4362330137)) (lf 140200551866527) (lf 128108541542568) (lf 810737553325326360))) (node (node (node (lf 11208302727) (lf 102264245534736) (lf 11208302727) (lf 11208302727)) (node (lf 26941055082509) (lf 109963645616186) (lf 26941055082509) (lf 26941055082509)) (lf 100344827939109294114897932) (lf 2056315)) (node (node (lf 43432789794827) (lf 927828389891653660) (lf 43432789794827) (lf 43432789794827)) (node (lf 32439284441139) (lf 8560027915313891016712) (lf 32439284441139) (lf 32439284441139)) (lf 974919) (lf 3490077)) (node (node (lf 954862087250813074) (lf 9371810767442782191646) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 12953542837) (lf 8560036937906308562980) (lf 12953542837) (lf 12953542837)) (lf 17181671640) (lf 3359063)) (node (node (lf 88253503491431971867082756) (lf 6863008546213539004462) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 141300197744817) (lf 68726792233005) (lf 13087604776))) (node (node (node (lf 92919001325703) (lf 10200776728) (lf 92919001325703) (lf 92919001325703)) (node (lf 25841409253391) (lf 139650862661696) (lf 25841409253391) (lf 25841409253391)) (lf 131405666967695) (lf 17249050875)) (node (node (lf 7600770206283894702214) (lf 927837185984806940) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1482931) (lf 6272631652368769122316) (lf 1482931) (lf 1482931)) (lf 5973385241) (lf 3359023)) (node (node (lf 1253401) (lf 7379562412976084877352) (lf 1253401) (lf 1253401)) (node (lf 1564735) (lf 8781505954281794551846) (lf 1564735) (lf 1564735)) (lf 8929278100447367282850) (lf 3375473)) (node (node (lf 100616656707719) (lf 9371846805035894243374) (lf 100616656707719) (lf 100616656707719)) (lf 97926681115943859833552900) (lf 140203773255855) (lf 1144030862041055267)))) (node (node (node (node (lf 1597575) (lf 6198817656675055681552) (lf 1597575) (lf 1597575)) (node (lf 11342766217) (lf 9297996781644673400884) (lf 11342766217) (lf 11342766217)) (lf 57729796874249) (lf 13577380158383141290032)) (node (node (lf 9597722763) (lf 100065759117336) (lf 9597722763) (lf 9597722763)) (node (lf 26941189365801) (lf 950352988990685192) (lf 26941189365801) (lf 26941189365801)) (lf 114912858284177) (lf 8658083965)) (node (node (lf 114910844559503) (lf 14227767324) (lf 114910844559503) (lf 114910844559503)) (node (lf 105015642742935) (lf 9002677718788222386190) (lf 105015642742935) (lf 105015642742935)) (lf 1810587) (lf 3506497)) (node (node (lf 4228112399) (lf 100067101294636) (lf 4228112399) (lf 4228112399)) (node (lf 106115691405471) (lf 9445804926912800079934) (lf 106115691405471) (lf 106115691405471)) (lf 7047274535) (lf 3441023))) (node (node (node (lf 11074084997) (lf 9297933711458680799248) (lf 11074084997) (lf 11074084997)) (node (lf 102815948431499) (lf 102266795671606) (lf 102815948431499) (lf 102815948431499)) (lf 5302231115) (lf 1103514964915290292)) (node (node (lf 95117487743115) (lf 7822347312344609701912) (lf 95117487743115) (lf 95117487743115)) (node (lf 106114751783085) (lf 1062965521945559082) (lf 106114751783085) (lf 106114751783085)) (lf 102762974726248130400632852) (lf 3277077)) (node (node (lf 46732801155093) (lf 7084369466302363254814) (lf 46732801155093) (lf 46732801155093)) (node (lf 1531963) (lf 9445588731040941719572) (lf 1531963) (lf 1531963)) (lf 1810637) (lf 3359055)) (node (node (lf 4362313745) (lf 113261241024556) (lf 4362313745) (lf 4362313745)) (lf 140200551768223) (lf 7315742795) (lf 10939990040))) (node (node (node (lf 11208417415) (lf 112159850332176) (lf 11208417415) (lf 11208417415)) (node (lf 11068532859376786292748) (lf 116560715481146) (lf 11068532859376786292748) (lf 11068532859376786292748)) (lf 130305886822541) (lf 8255266875)) (node (node (lf 96216999387275) (lf 11274616860) (lf 96216999387275) (lf 96216999387275)) (node (lf 133603213615283) (lf 8781397851398063046664) (lf 133603213615283) (lf 133603213615283)) (lf 1777863) (lf 3473695)) (node (node (lf 2080579607) (lf 113260301500446) (lf 2080579607) (lf 2080579607)) (node (lf 16980074677) (lf 8707628904894762926116) (lf 16980074677) (lf 16980074677)) (lf 1892581) (lf 3490135)) (node (node (lf 88255274414894044026257412) (lf 9297978763947629002798) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (lf 17248559281) (lf 1135037413930401964) (lf 12215148598))) (node (node (node (lf 110511187370117) (lf 86871619387416) (lf 110511187370117) (lf 110511187370117)) (node (lf 91277957943850287122137102) (lf 116561655005256) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (lf 1071971074416656582) (lf 16980549869)) (node (node (lf 1187857) (lf 12080021532) (lf 1187857) (lf 1187857)) (node (lf 2007221) (lf 6494001588452941152268) (lf 2007221) (lf 2007221)) (lf 14564368537) (lf 3424565)) (node (node (lf 10268876937) (lf 7822338313941447966760) (lf 10268876937) (lf 10268876937)) (node (lf 69823350956091) (lf 9445804913718660546598) (lf 69823350956091) (lf 69823350956091)) (lf 7315693605) (lf 3482023)) (node (node (lf 8486322021408760414342) (lf 7822347324439237607470) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 8412634141899923931268) (lf 1144045712696787118) (lf 17046986878)))) (node (node (node (node (lf 1597587) (lf 86871082516496) (lf 1597587) (lf 1597587)) (node (lf 97318121808009) (lf 7822338320538517733428) (lf 97318121808009) (lf 97318121808009)) (lf 99135754527527676485861384) (lf 2007157)) (node (node (lf 11476885643) (lf 7379562404179991855128) (lf 11476885643) (lf 11476885643)) (node (lf 35737416622121) (lf 1071933684510777356) (lf 35737416622121) (lf 35737416622121)) (lf 14027399313) (lf 17249067261)) (node (node (lf 114910844559497) (lf 92369580261406) (lf 114910844559497) (lf 114910844559497)) (node (lf 12282405017) (lf 9445471637450629873684) (lf 12282405017) (lf 12282405017)) (lf 2056395) (lf 3293509)) (node (node (lf 104464276209814) (lf 7600896322462261133356) (lf 104464276209814) (lf 104464276209814)) (node (lf 140200686117047) (lf 9445795923012080205892) (lf 140200686117047) (lf 140200686117047)) (lf 16040911047) (lf 878285499884830736))) (node (node (node (lf 13221601413) (lf 95667175669776) (lf 13221601413) (lf 13221601413)) (node (lf 8633913990596238000266) (lf 112162400469046) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 42336231399437) (lf 7986896951)) (node (node (lf 774698310208405636) (lf 9298113859841822457880) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 97318390276241) (lf 1153051255569743955) (lf 97318390276241) (lf 97318390276241)) (lf 9003002018649834406036) (lf 3424537)) (node (node (lf 83418980840616371656237060) (lf 7822257243650597011486) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 11585104751532957909034) (lf 8781587009179482718228) (lf 11585104751532957909034) (lf 11585104751532957909034)) (lf 16980353229) (lf 3490127)) (node (node (lf 352291) (lf 9298113870836938735660) (lf 352291) (lf 352291)) (lf 1581121) (lf 16040943819) (lf 1335324))) (node (node (node (lf 40133852274697) (lf 138548129792016) (lf 40133852274697) (lf 40133852274697)) (node (lf 11611185293) (lf 139650460008506) (lf 11611185293) (lf 11611185293)) (lf 8707854107422429315212) (lf 17114816699)) (node (node (lf 113810124972175) (lf 927836086473162780) (lf 113810124972175) (lf 113810124972175)) (node (lf 1482805) (lf 9002947931467330224136) (lf 1482805) (lf 1482805)) (lf 2023635) (lf 3260709)) (node (node (lf 3691175943) (lf 139648580960286) (lf 3691175943) (lf 3691175943)) (node (lf 16980123821) (lf 8707718976887310499876) (lf 16980123821) (lf 16980123821)) (lf 1876131) (lf 3473755)) (node (node (lf 8412490009117514285188) (lf 7822257252446690033710) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 1630403) (lf 7449927759) (lf 12886237248))) (node (node (node (lf 110512261243017) (lf 94568200896536) (lf 110512261243017) (lf 110512261243017)) (node (lf 131404458762415) (lf 113263388508236) (lf 131404458762415) (lf 131404458762415)) (lf 1071970524325265550) (lf 115457138711704186634616894)) (node (node (lf 3288473615) (lf 864793387331960860) (lf 3288473615) (lf 3288473615)) (node (lf 134702322458773) (lf 8781415867995595816972) (lf 134702322458773) (lf 134702322458773)) (lf 778333) (lf 3424567)) (node (node (lf 3959660571) (lf 116559507521576) (lf 3959660571) (lf 3959660571)) (node (lf 35738356146207) (lf 7674701315354766327856) (lf 35738356146207) (lf 35738356146207)) (lf 15906709733) (lf 3187075)) (node (node (lf 57727112241189) (lf 116559910174766) (lf 57727112241189) (lf 57727112241189)) (lf 5302198343) (lf 7449976881) (lf 6641512492847125954576))))))
set_option maxRecDepth 524288 in
private def p21679 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1e4c37744398eca10e2359c7650d651ade3b686b68aab1dac2aa450f8ec6143a3aec75f0a1d1d6e3b0850e8eb31d6c28747558eba143a269c75509a51d5e3ac84d28ea71d4c26947518eae134a395c75109a510e6395843898ff165c0f5c1bd03d531f60b1819e8d07150c34143ef805e0fba5e7c1c5179d0a0e2d0828283c7070c0f141e1838607821f9c3dd07e50fe61ee83f8813f071c04f412d895a04b20eec1c303b9076e0e181da83ef07140fb4239838e08e20fac1c503e907ce0e281f283e307140f844c1894e130225ec4a7097910ee1f0843a87eb0f741fa43f787ba0fda204c3df081108ee0e3823a847f071c11f423d838e08f216ec1c905b90b6e0e482da85b3072416c412b839204aa638c4f918e131161cf8c448c3b191430e4215838a0852050c1c7014117e627c85f898f705840bc4c7989f2153a5fec0dd030e0eac0d04bef876a3102324c64917dd1d2e32c8c628e4b18945fe46ab8d561c9225ac4ed094214cc2e483e518f212d43a587670f1a19a263cc533032219a42278c778f1a1cce3b3873297fb12842998bfc98eb31643c64bf997f21cba5fec66702722ff2639c7450831035606a80d9004131c629b849b0a9931464d38c5509f6314260ec1c31839314661089a718aa13ec6284c6b97da0f12628c9a7036e31444b08539183e153434a8c6b138531be1d881a298d719541bb8c6b0f231e443c9870f18db0abc1e24c6b8a861a0441a85e1093226da628cc51134131a63be87248da31c6c3684bf38caa150c1c486410cfd1c1e5f9870698cf19541c48c2498cb1a7c62e44bf89ee12fa631c3b517c53186052844a98bf128425a4c5d8a72315a628cc510356269a3b9c3ff08391aae3be8772800f001c3b286aa897f18b425f4c5b89fa01ec0938125012e031401f803b08561c9e27281788d831c9c3604c5198a2249262cc7670e95315e27d854e95af01540784ad195c22b440ff8ad68e6f1e4c39b4c51934e314462ac1b510fd31464d381870a7213ec0b1854d033a3144629c1b7106931461d38163022a05e417a832e989b0e4462644c98992131c18647758eee1dd2627c3af17cd2b6656c8b6503fa2d6225fc4a70a7a12fa378c71b0de131360f3830c9897129c25f4c4997fe1c42623c6cf0ece1e32622c64b0d431a846164be587522f92621c46f01e512ee06484ba9883145c604406b80e201ac0104c3f83020c2c61ec34118771bf461cc7870e0d30de25083e5096530d63288c008df71e4c37d4c3387fe1d3e3c9874f09a530c627c854a8e331c6c38c4c2f8f321cf63bb873c985b19643464c2b8d1a30a6273819e984f1a9460f4c25859e0d2a611c3af1765308634f8c1f8a72153a25fc149097d30762c281dc98370e5c5d94bd9894e2f6260cc537093a153260bc30b0dff1df437f46bf8efa1afa3c2c7870f0a19a25f6cbed0f21305638783c498270e94608c68d0a46067a30ec4ab0cba18722d8c57f0b61303e32f83af0d25303625384be8bdb10d422f44bb814a0482044c4a70975021e0438009011117ae2f585ed0add302e1ce8c0982da067a603c18501aa0672381c71b0e0530163c987909807150c320837d0cfd30062a18641072619fa5ffc7870f092ff63c48bf7096d1d1e3a386670efa1e225fdc2cf05d51d163a28bf98f0e1c8a5fbc77d0e8d0e9e1d3816d17652fae2a186510d322fac33f8bf58f0a2fce3c3879497e31d143c386bc97df166c34546d98ece1b62364c7870d912fb63c9870e97d71a645f4c6510ccd2f9e0b18bb28b4b06140cf41d38062074a2d1c5a50b4613a25f2c65f17c7192c3464059838a169402c4be180760312361c7670d852f7e11a836c818f1b1436d40c38186002c0634bdd8b1a18ca10ac27b0b3a08545e74bdb835221a2137c8d7036620a2048c09104de08ca5ecc535097d186e004814a85e30724178861b05b51c7e3b2871e97af1b8c36d4bcd82de0cc21e5c3cb05910fb61ec84b107d903e604680f901611dfe27a84e88de715fc2d7405980b207da0c5c18b031200822cfc6e90b3e2f3222bc03d03861bca1fdc3dd08ae0fea1f7c3d90af212c41f746f385e6078a362c77f0de51ac635886c497ab0f741fd4bd380b213a23bdc76d0ef52f460e1803d04be076a5e7c05303e91b9e2c781c305f60772371c77f0dc51aa60e180450b2207822cfc6a90dcd11d61ef805508ea167c20446b987ba01142c883f68d6b0f74022859107f11ab635686b88b871d9435a41df838601142c881de8143170c050823e8ed31aa43b485548bb314d4279854c8baf175c2ac85d8979b06fc025826f03d11b4e3c986d29797162433c40f58a42116a079c0f3002603d25e4c84510ba189442f4bc7908a224402f8a1c978b01242cb81e8978725842d589ac8b6b16d44a847278eee1c9a5e0c4f9093e15322dac5ab123d16ce2da85570b652efe25384f309d12b3e10181fb159d0a0e14185c10be910ce0c28020885b10cc26b842c8b7f16fc2de8524977b1e1c3a246cb8e8e1df4365473f886e111a357c6af0e7d2eee201849508f12ee632f868e8bf3126c29b854a8bef17e42b085f6869705fc1a0409f8696027c11f4bb782d2060c0d24bb58b0216b25d9c187033d2ec60ac813702e513fe0bc8079065d130e25084c309fe12da5d7c56b0ab201040f1412b82560b6a5d6c1bb03a5) (ReplayFast.packedGroup 6 0x69c4ae8c1b072e136c59b85530366217c24f8d1914f50fa633d8321064e0cb4684808f02be0fa41b78d0d0722061c50281a101ba18860d98bc887d3291c3128a0e82bf14e461384d909b618fc0af8c79147a29242a88481026a13bc0d381b31272212c6798499093a27542fb8a43147e178c1f4415f8a72309c26c863f06a631e42a881350a5a05640af8a150d7e28c432a83890f2e19043428cfb0b7312642f08a2482bf14e461384d90c7e154424084db18f204d4277815f14fa069c4af81b310c233cc24c849d140e17dc5468a850bca0fa61ff8caf1691057e61384db0a720d4c0af83e906de0e241c881a313c203740d9884e87d319040ac8c790aa204d427784a10126293c0d9884f09321c0c52a40938c82024a0afc64102b234540d3894101270b3c61d408f917a2244437808f012618941a988c281270d4c43783d3112222f409c82d111860f1c1a88b3510fe056c462865f18521a3443b84d90352065c2a78553100a2c5c29b8111012622ca0adc6971695024e0578aea811f224409c8897113a023c34a86a30d4a305c46286251a05023e44e82cf02fe04e429684a10f6a1ee404986250c42189c4618539184e31e426c84eb115e18fc46285430c82319c32a83890e1a1c24385875b0f3a1d3437f86cf0d0a317c184830b032616642dc83e902b6057c04780068127227416781390a5a0bac37a86f90e0a316463384b7118a13ac6148c270125349e24c85509a4b04e458b81971669348e0d48802968314e41688b409a431a8c6144d11951217945014cf3874203740d14ca98bc617844fb4c299852153c609c4d909b6304a619c4f9093e10c2614c5170a2a0e9461483a50d19216e2a1854110b52cee1e3868c8efb2cec3be8b4497f71504619464389f2127c2a9463f878e1a822bbc49d0aa10ba632985c90cd104ee07581a0826333cc0cc4093894234443dc87b5113a21dc46182cf03020e1c2a2852b0c4a194c1a087090e161c1437b86ff0db21d6c3c18bfb05d20c1c18581990cd604ec098863f0c86024c02585771951347e3128b34992714a41f28c929a3b1d6c3c64d01896e34041754d1b8b9e19a235fca1d112213bc35f8bf702e6317c5e383e5093a288268cc481093a12645418a8b07fe32ba68bc4db0a9d34561c483931281158e2b186369a27010c5ea4caf8a5210dc639860519291c0e2a1848107fe1d5c26986b10e061cf4657830b00be0b3c427849d0bc22ec45284d1182ba056443b4d0f8a5212da131c58b04c6078a686ca9507262572685c3e518bd31d663a8be89a130cb4193814e9a0f1e243354d0587a6153a60bca2f182e230a681cbfb17e6301437a4d0198b21be260bca47152a29745f9838902b20b3c3208c170f2d33fe5238a95118633f60ac82cf0712190461dcc6718760c2a67dc1b3108933e6328838f190a2fd433f41558d9e1c2a0a7c155001a053a67bc4ed1929334e669892099eb19443924cf38dae11aa678c3e10a4933be3128c8299db139c0d24ceb871a327a674c5bb0add339e1d1868c99cb0a2c2fa4ce3827231ca072c18501ca0672670c5e10ca2301465a868101920dbc0d14cdf881213a2649c4b31926113a3b2c76508953376399879a99b7194c3ac4cd987c6117a66bc581176a158c3194cd58b1a0fca669c0a90b922c52668c341199f1c343c74ccd812e02fa665c65f0d253326284844a998f10dc3ac4cc589b2139c0bc4cc3807e0fd2660c58d07f1039e1ff8bb081c7038c0738020997f037c0924cbd88d603f430a4cbb8c82323265cc59117a932de2d38616996b301439b86510bc219f4267846a8bab16ec2ea474b8d3e1d2a659c3b5033d32c639e87990d0532be0ac8172995b150c0ac86410ea21e6c33e4cab88ca30bc33e441d98d21072654c5b7000d329e29581370c4a12da652c64b076a1a4a041c04d0105328e1d78ca18cbe1a3236bc73d0dad327e2f18680993b142433e476d89e61db23a2c019029516fe3a284b288e716fc239843a99370ffc2334c9980720fd264bcc2f08c932561f28c5f088a324e3988748992311ac617868098e714a41f28c7318bd323e23286110ef31abc3bc44bb88ce12ec2254bf988322fe42224c8d8ca219fa645c52108fd32260ce8187077118ee2e486128147028c01046358b1a0fda2aac5e508d50b4631d855b0c69001e0038554818f031c1684bdb8d3e2f6a643c5fb08c932162998c838ca6199a640c5c1047d3136022859103c52f6e3258c2c978b19643454bb1886e1192567c5090cd11e4e02183f68f0f178c1c886828f031784232477d8b060fca3bbc035007212f23b6c5350a951dae24285c90ecf111423287658e6e1cb23b1c64118991d860d68bda8ebf13bc5d841d38afa074a048c1bd01211c6e1008ace87d708145e242d183820b42169c1c105a507a60de81e8846706fc11943d987b20faa0e8c1bb03a1075e0dd81d688cf150423344b7894212da259c4a1096512e625084b88cff150c33f41998a8a0662340c5430d0119f62a1867c8d0b150c342446b8a8211aa232c54108c911a62a0846883ab06ec0ea41cf8376073a376c71b0dd91c3638d870c8eb71d9c3ad47518ece1d42367c7670d9d1ca63b387288dbb1e0436e47318eee1cc23a9c77d0ea51bde3be86f68eab1e1c3aa472f8f0e1cba3acc7930eb11c163c987048ddf)) (q (ReplayFast.packedGroup 6 0x1e940d487bc969f004400b808f0109053648085690aba174429b83dd0ada05342798089183218cc0a4879e829b004400f814d162e2b863d48adb83521f0256ac4ed0fd917ce1f28b9a88ef03842f98476920314e43528c570f551ee618e86368f571eec0d387c08f432b845b981fd16c11e7e3cf87ab035a1e823cfc1a703521e7a38dc9010f721c6c5a7820715a91aae32586aa8f73240456d8b5b03fa2d9a355c16709d119b624387730d56185a332c3ff0a6213c41f2813518be31cc3a187370f7118ee247863a8b7b14d425e433f8d32300a19ec33f0a1a0cf22b7c59b0b7a15ba1fdc2ad07f5170633285030cd90fee2e58612847b026c2e0823c87d700fc2c483fa837b06f41f542d38c320b4a10dc21b190d325e35986e09353110c4d44c958b3a07da519c38f1465324e177831a81f3064407c4c878b3a013c0fb4c3b8b4207ca614c05303e1305e02781f49797013c0f84b4d97ae2d3249ac38306fa0ddc49a4bc7832202c25a0c04916812da62d081f483d701240f54b4d809609cc5a0c59903d12ce641481a911ad13462d08bce861304e468f4307861213441834b3783522492143c5bb0b4211bc672423d850e08f21f4c3a107d12c5e27d8c1895a717a434040c18066043c0604425884a160c01c83f8959b13b46494acb8caa33aa552c5e10e161904658407189ee01c40a38178920324041048203041a2b2a480c901041607fc5694901954a2b32426c82f11b602a44ce480f901e02bc053884c901f203c05589008667023c19946a1864e0cca315c98d059e268229ec53d0c562f2c04440a18d421364613409f8142170404f852495d72da41258b4c8477170411d4aa5840a2d324c7c8f712060b3c47e421f843e076a3dac58b03b91e0601d81528efb14c405781928ebf14d4279854e8eaf00fc060c09701811d460208045097916e62dc85cb0b92262a2dcca230b9a263a193c3270b7223da386c50908c916e61938321141e0cb419385b9036622422dcc70d011e13cc29a85d9064e16e2386c08f09e6309c1938a2e8b73153c35186951462211432086510b722f0460c84990cfa28745108a250e071e6439e870a8e0310dc2f0844b19ba19f2361c5870c651aee0448c0d0086052a358c03b007e12f2219c5e907fe10dc64b868481ab05a406a416b8e7a134a06ac0d501b705a40d181a102d610ca06bc0d701b60082036c07300da0082131c03d04c518fe04b80f08a0f1cbc0c8873e8987061c0d0440f8ace18da0b4c18302d2067a206c39703410c2e633870717e5057e01980c082b710dc234408f87a6023a049c1a7125d023e1908327065a34240478093122e23dc47e84a109de05640ad8625123214e461383530aa231e426c8903121a18fc167891b0a8619041c4830b0e021b0c3a8875f07fe017c48a84991025056e48b88f7026e13bc0ad88130aee190c488890d0a52343c3a1874d0e6e1ac43af815f081a120424c8c730f722452206c5510a0e14e4168870c82bf190c48683ff081e1c0c48a415b82b2245c47b813709de12840af890d00be05cc35d86bd0d621cdc5de84c3096e343c2938501122215442408493122a0ffc3ab84670c82032c0ad415f922e23dc09b84f9184e0b4448c8b4b0d2e06b40adc91b1852234a049c321064e0cb4684808f0126057c09a81a7081a056c27c8c2705a22d2c0d9881f10be348434b886082b713bc09a852d096e1d3435881a70e861c143be815902e606cc5e3881f1a422184633884f1836136c61382d102b6217a3bec1b3109510361908327065a3424047815f01260b0c206470d87ca105c3be440d8c8615dc27781350a5a12dc0d387430e6e103451e8939147e12346908a490e161c0c521470b891a10dc1ff8780881b190c2bb84ef026a14b425b874d0d62069c3a18737177a12840ac817300ba1c2c3da892f12a6254420683e5091a338c38687b9891a10dc6438c948f6b14b46908a3114fa2a1424687b5151a10dc1ff8c9508ca17ec67147b5893232fa385c6430aee301438285430c821cac1fe840d0e1605fc6338655071228743ac868507fe10d42ed8a25093211da206c95100ba102c1ff840f081a1c364ab84990f691c2e02e85770e16102c1ff840f081a1c343dac12719862ce2386c577093229fc52a8c1b072e061c1a884db034226dc6138111015e0b44575470b8e16309c2a982d1093e2d2c34b8a7a8e17136c27c8c1b149d057e0498321064e0cb4684808f148a06cc42e81a712b23484548815f0c8629da0afc577150228a4099848d02be1c0e24c8507968215420afc48d09e22a1c21b83ff0a0d024e1908327065a3424047815f01261be62bb86f481270c84193832d1a12023c0af8a4514522a0404986f583662172049c0930902126424f8a8714ee10dc1ff84f10a0e2a4461486bf834e2562283ca870a820564099867b0c82178423281a70e721cec39e895918721d4c3cc8c670a0e2a943428a570bee0dbc0c383e981ba0682049c1590aa2154c28b84db034e25646908c1b033e2a4452b836f0125057e1908327065a3424047815f07d228bc0d3892f1a4228c432881b3108a1a5c2bb8a21096a190c50e45778a6e15da25ac48d09690fa61908327065a3424047815f0c4a0fa454a8c290c4f069c4ae43e98c4a0c84193832d1a12023c0af813509de19ec67f8a5d07d2) (q (ReplayFast.packedGroup 6 0x1c946568965063a25a26aecd59105211e624c84789ab720a46acc1b711ad355e0b280d903392e7e2428b9e802b005400c80f09aa713f424f83d30aa51b566a984370da9325e64b81ba96cb0a845b24d55806e07862c281e08137026c11c4a39895a129c0a944f789ee051c51c4d53830205741c38198868b0bfc1a24ced88e633b2625c4f71895327639b8c0519393546351875e85f70bec23d426b809609ac0f44cdf89620b9c50f45a38b46337a6a7c4a7095618e26a6c16319122faa350c6a1066132762358469099e327223cc0df109a144c28b847909ca06725f5c16303452dbe1c881e716dd2d862638bea86670ccc19849358d3e2d820adc48502b516fe49a85be9a971a74174480f89da203a65ec48b197932be2438cae99c31a5c6704433890610ca671c4ed19c5199624286649a93189452b4d4786f60dfc4ea4d45875a332a68fc6251a3d350e32886688e1b12b425582da8d071a0c267870c892f17844fc4403892e100a699c5cf089533c62548cf0981b194c0f6c5cb0cd1016e0f6805a87e30fc425e4bb58c960e7c34840d78576035c0904b43854234ca27ac3590efa269a0b0c73b18d22d0a0a0c161028205e200ec135096d003e007801d0295130660684c109ea1ae20e0c2a90381192632485ad176a19e2096c141025935060e481c5063534fe15c8120926b0e0c49a4b09984213645844d3d8c3e2f6269dc2011681100e201847c9a731b443be45af8b0616ba5a1c3ff0906106a587cb4303222c3a69bc0a5032534d62c48587011134ce06985e51a1d1b060b986c10ee504c624383ff01a604c2698c5db01cd04c61c585e5026115561ff85548be314ac2f84d2f8d4e190a0c4c04d004104b60c4812c9a5b114c6614d2b893a1762694c27d0589347e2e585c081db014c07645038d9a1b44398878f0a05039e24180e69a3714dc68cc6a718ad345e249854c9a2b127c2ec4d13886a1192687c6150ef211aa361c49d0d850bae37b82ea97bb12f45ee8c0c9a1b14bc334850908891c5e3ba878a846b08d413246af8d5e1c5a519c39314651dae3a18749180a1cc43b5867e8753192c1d48cca9a1716241f94c4998920f12684c52f1a35340e3b8861699ff17242e6883699d7155c2fa4bd989e62f62672c4f90806125421543b38c960ecc349468b8c961a2a36ac7550da933761f1861f0c61336e24c85d88be304dc2f84cd18d4e1d7a2d6c57f0b59332621b8418997f1214069815a8daf121406981990dae056a3aec73d0eb932e621b87370eb2320e2658bb08adb334464143df8aca15b432683de8ed714242234045808a32e231ac2f9068b01040f041c18b9a185a0dfc1bf03820d120f1c04103c514062798bd90c6a16f21fbc4230eee0fda227c5cd055a02ac5824405880a1daa224c4490a02113a658c6a3073232c42a7477f8efe1e2a236c46d0a49162e2c581e08d87126421d45d18ba21b0a5f1c6a3073e2f8a4b6c6530ca225b25c5c2a9171517462ad85670ba12e762a28b9c83c7162c0f14cb58b9e170223dc58f03c10386070847a99670e645dc4ca187323282658c4d9194115662c48d12881f15642074ca787460282643c231068528e63bb817892870a941b985e5078a18543ba8714926b0dec1ba8a388b7f24d42df894298f70f1462485c098e717940ad87790c2531be24785e502b61de431d415b8bca056a281c5030cd130b63b78771180a1cbc33f85038a0633225edc3b317b52c2634f8c2c87bf0f7c25484e8816f02dc05c80208f7b13dc0a18c7a85ab09f413c8692825b0b5409647b589b2139c32584fe8e4f2c242588ae4825b0584096405b82ca016a2e3c7b503ba163c33c44d789ae1c9a2dfc3750f79106625085290ea901a63bc861480cf16fc20c400180ce000403443e7891a171c1f38444973f17843418c2f02b52e760c08cda96c3307c26c8b6097070eac5d94b738342068c28b8d1696c319641db868c96a313e424a854c969f068c0d084db0a2e1532570c16d18dd11f607085ef08f92b462f0893b890a184a426c4990a9a135c26d84790a420672407c5291a151ef61b8837712751eae407884c85d314bc17447a58d2e32d23c3c6410f0d10e61ed84388ec306c43b0433f8ca20cfa10fc037043d1e860b68cb283a713bc65341bb8376074a3cfc163183516f627985bc8c3b13ec61342d785ae1872386c5e10e1a1a023bfc7750c2d1dae253877e88e7149404e84728ecf10dc3b34747886e14bc3b5453f830e196c29f85248e03061c0ce46338d4a1d7a2f8c6250e8e12da22cc4850e010b0e5ff8be8829b2b840a6890105861a8c23b842900fa1fd43f383dd08b217c43f6863189e614d404445f18aba0f742b686310c6613cc29a84bd02921eaa23bc3e10ad20f7c2b2849908ee11e222cc5c90aca0f742b485f10fca0f945ce87f90bc21faa214c3dd07c214dc24e845880fb0f741ef85650aba13e424f8429085601f42d742c38aca15743af85770c8616b43fa87e70b920b0c3f283e50fd90b0e1ee8b9f173618345c187e5058616ac3e742058f422b44102820b16a11c6e1ee856d0aba13dc25e8089029218ca0a6c55d0ad224042e985d107ba0f8429b814d0f3e02f424e845a829b05342ae8565120215a42e88c710b5a14dc1ee8011002e315c58b84fb097a0ca45a783d7011e0c8c0f081f70e36) (ReplayFast.packedGroup 6 0x1a16320865518ce1c1c3424b0f8a5613b425b486b862630ea360c04307e918ae0d988368acb2684329862b187a0c1a0f9c1f3185207c42b2800901b51af60d3892482e72da443589610d2a1d7c4718bf1161e14e460f861d18f215442758481132e26f443f89ad02b204d403081730d7a2ef440789b109262f0c36089b69b1b06a442e4b0f91c61a5458785370aee315c6c5c8351aff06cc43f4b0f91c627045f886950ebe21ac4d885d70d2e17244e18d21124a2c3c32181a910692c3e4d889bd135a16cc5e183e51736330c1fa8043161d2fc6471886b134e31446bf4b6997e221ac5b48d8798a2238a5b4cbf10d2a0c8c18e853916d226dc6938d8696d314e443f898d188a270c6c385e116d1361e6c3887e96d306343af8577135a26f45b489b097e335fc4d3832317e221fa6c4cd7312492fc66bf89a7063a21ac4b086951b0e1d7c3218d89131a27044de89ad124a04dc0e984ef00c2055c5f881729b130e9c1b54d87906a06cc4714d73834e238a435cd73065a269c6bf886b1ae530fe1678c3e9ae721fc6b9808f1b0136163af83329b0336044d34d8385ee19e26c0c1b511c535fe34e89c096d304dc6ba486b8a721a5462b43ed924a0d1e0d588e285b30d1c17782d884fb09f45b4402f805e0fb2169c12905a5200e43580a7015e200a6becd7d014e02ac4884d7d90ae02bc409486b8ff602ac43540ed84f603b2648c3ff192135d66ba880e994b1e842918ca49af703745704d7987fe12242354c918bd232421d5c3ab17cd35de09a8c5e9aeb1d0c39b80e69ae71a543af46b181ba03543588777024111ce61183af0cbe139c23981a098ef31dc334401d8a5a00726b8c6a50aa135be29c86a6988f311c0c94d6d871a1e5461c897e9ac7058c6038d6300d51d5e1c685e90caa1a12229c4530ead1a4e23785f6868b163c1a2451f876e03ac349851f0a4611fc27281a49ad70a842f282769ad306d44d3437586f60dd451b4d49942a352452e4d678392071c1a64d5d82c606726acc853054e27a268bca250bca273264fc6251501325e5a9892e992b02740784b5392ba18944ac446d82b616ac538424d849a2d4a210c101179110265368a6b0c4a286a028c42100a210220cdc19b08d9115622a80c299130e640504c31843232520f5c02503d62f5c5d64059843a0162380c1630e012eee2f0848b0ca218ec3b78b4d8e6e3014267cbb1099e19f20f6c5371a2d054e29981ec806b00d40a94b398a2a315a4bfc17f190d25f63298c868697194c1a549798ca2327a4bacc630a461e82239c4730d2515b6329856c92db194c167856c92d32fb45f9459f8a6a1ddc28040918b3e0242146c689051a17da43dc58307f1077627d855280b3096417981dc80af01640fb805709d120a60fd8b4d03a90eee64483ba813302fc04c819c8f9b06c440940138026002c0424027804e325c032475d8aea0752137c6991a85063624f8c3082b7056c43d818d04dd04ee1d0813a831b056c43d818d12e206d446b418d82b621ec46b81a7123e11e44be818d02b621ec46b81a7123e11e44be875f0aee190c4bf89790cca25d236cc3a501410e5660287370bc232740cb868282b7056c30e89711ab2247c0d588d682b7056c3e6891f1672056c3e6891f09f6153462b8983162e2f0424c897912ea25f446b8695035635844b886a31309056e4c186d9105214d44bf84a10a6e25e446b85270a2e145427d815b123e06ac4b883950d461a3c32185530bb625d424c83e512fa0ffc3a3415b82c6067423c80dd189e03244be896312d6150421b815b02fe194c3ae46d9930620a44c286970ca214d44bf853712f2235c25a89750c86354c353451387aa316a1cac8d70a2e149c29b89790a6a25fc250882912da247c0be85450a260dbc6ae896b072a0e644b4898502ba194432086970cfe1e543cd84190db210dc0cc897d01922eec25a89749abb235c28b85270a6e25e429a897f094220a44b6891f02fa13ec6ae832312d135761b7891f02ba357435183a30aa6258c24c86d712f9357648f89850d2e30d46adc79517fe0ba24b6c4790f3e34846058c7d07d225f44b5898512da25a41b789630a8210dc2f4817f0c821d543ca8684905314d44bf853712f2235c2938517105206dc05481a912e2247c3cf8d21181631f44b5896d12d20dbc0bf832912ca04e4612815582aa064a3e6c9830f9a13ec2a6848118ae1a544c18163033a067c06483cd12e235744be8d5b162e03744bc89631acb17241528c729ab7058c0cf8c57079a356c4b847cf809a18fa3e6c8d709f61f3441481b71a0a25c23e6c18712d6194c46b8185030613ec62b869502c61f3c3e68479162e2f04035897d12f225d40bc8d61096a26144bf8d2109ee052406a83b5065d35666ae897d02c635646328c5d0a722c5c5e089850d2a25e44ba85e10e161d0439e87190f3235940c3896b0caa0ddc3404d65833a067c06e836f12c60a941e24d63822a060c0ce4d59905218746ac89709abf03ac570418d8d4a260c35189850d2a357c4bc8d6112ea34544bf818d034e247a6b0c5c90a66194438587850e71063635289831abe25e42e484370a661a8c4c286510a861a54250866512ea2f0428b8c0b07d225a44b186410f0e11643ca818d0ea9357e35189850bc21a944c186510d2a31c460c8d2b12ea13ac4bf83ff0942)))) (q (q (ReplayFast.packedGroup 6 0x2a43978459089227741f2849513b105ee27d8885036623a20b5c8f3036622320acc39d0742275423c816b02f60e5c1d083a506de23c40ac8697140d05660ac8a0719761e545ff89e113d631c411fc2e913e105660ac84f1047e281c25085430c8232ec3cb875307fe27e211fca0713fe34ac4fc8d6113e105ae0bd83a1074a05ac5048479184e1a944fe84f909e615dc4f78a0313ea199447a416b847e1a542a1817b073a0e8423c875f0c8615dc0b589d713f628044f689f302b2190425084ef0a520ffc1f2872b177a35dc479416b8d2a15dc321875f08f205ec1ce83a1184e13ac2a189d513d627c44fc89ff02b219041ff870b094205aa11fc3970742278423c865502f608e61d283a10bee0e744ea8a0513f2125c61386a5158213ac27c8cad07fe27aa0bdc3a111160ca41cb83a113c20e741d089d5074227341d283a106de11e44fc817b11e107ce1d083cd0ebe27fa0bdca070bc21a1202bc17b00ae0e844c3405782f60c044c380dd17fa0fa467982bd03e614740c284db09ce015c2b085a1047e0a420f9c0dd17fa0fa415e828f05260614640417b8fa22584180826702f607cc11c826903ce0f5c5b242699a4208e41eb8391070a25840bd83010fa2099c0f981e7134a130c06f89bb04ce17942fb82a116d508e64b0817b06021f4413381f303ce05cc5b88385072234844d284c301be26ec2f285f716ed05ee4b0817b06de0e941cb823902e621f44d281590ec61bfc3cb8cbb07d908e61d289c306de25840f3817b02e619045f987970dfe0c340ac887e82f70ca44b0879f02c633cc4c381e7180e08e40bd883102e616cc5e18b6316ea0f341eb8b6d04d22d9a0bdc9610f3e058c67983ed130e079c18081c503e630a41b7819d02f61592349cc6b15950fb64e0869307da1c1c47184790f56202c27d84f3019626dc4de887f0cca26c42bb86a51ad1202e0658c21184e30644d389a106e220623d5c0cb08f22ff43d589870ffa269c1bc880b18322062419c7990e7a039a40cc173138626dc55289b090171ff44d384fb18a91c1e4e0870711c51ff661384db18351eae1d78b088e0f220430e8d8a87db0fb44cb469387da265c4e0870701960fb429c8173124a35cc43f861d18ca13ec58b89a7138615344d8869309322a944db470793821eac30e89a70e0e06c40db88c68f571eac4638871036620623d5c7fd0352202a349c37b0706266a1f6c9c10d260fb2324c6590c910fb63d589c3188a0fb44d347ab8e96270a349c9c10d261eac47181a7036624946bd88349063102c065482d87fe338a349c9c10d261eae43f861d064a361a349c9c11b121a4c6c086a5073a2dca349c693019612442438ba310691a4e06489870bc619ec29c8173074e1eac4d386a5073a15443498b97071a26823d5c0cb02e606e41c089a1106a195423c8c91136d1a0e1db851381ba2faa230cc050e6e17842458682868f2f0429c8d2e85470cac16240cb935a11840658513134e0d1c0db81b1118e313c5f38701074e0eac473836f019223644c382a30c8231c446e81730f0e178c5cf879911be1dd45a8863b0a7223921a3c513134e0d1c2898925189e2f9c38083a706de03244168bc10a721eaa416cc7102e620c441c882d0c822e7c419849516a235bc0ee47ab989e34ba36ac4850b92194413785e1169a1e0a289c79f106e1b5428988188dab31c43cf88371242187449385c902e603dc24788c701861b543d586a312461d6c49448378a2620d40d488e28f5731c430e85d7092a0774586810707aa2e1a065c9ad08c2032c432479b8152064a3adc6510eb5032e06588e28eb714bc2e4848f086e17845dd8b4d020e04ee396844a8197032c41b8c710a26030c30e85d702e604ec4d289a3133a1eac29985c90ca2123c1918b0d132212543208459133d04ee0d4861d18e205cc09d85350bb22d44240875b136626d449089af02c60c8c2f08ce113261e0c1c48685190a262c30f8c4a8eb731c430e85d711c2270209dc17f035231c430e85d702e604ec46d853111c227144dc89bf0a86195421b84a106461d6c4cc879b17e5238605481730b922c541ea8b050562042c4b0807f158d236e63889b5135e0c8c2f0899307121a14194898a827731c430e85d7092a2d440ee8517027624841e68c7c827702a42478b0d0b92249c09d8c7d130e0f3c1538b02906f144c41a482f9a3a0ba2289cc71093e144c32140cb98e218742eb81730d4634846a88c790c86077428a8527018612545f180cb106220bc419883719fe206421b8abf173a1e0c17440cb8daa032c46d46d58bae05cc0d48cd3124d032e46e88e5118e238446f88d90ca61514065818109421b52432c9ad11c62194440cc53134d21965e0853906d11186230887e8c572f5c0de44619b0226b447188651a4213e46138c3b08c22714440862b0c862f0424f84790a2e26e460583e9090a17844cc89870bee0e441e68b908c5713e4613862a88c330ec47188651a4221fc4e1846116d22e8e23c89b688c3172427c8c2718e2175c6908461090a17845b48bc1093e145c5d183e90bed30ee63889b090cb1af4471480b835a2192219c641072210ca383c70710152fc629b8c5697a712640ee45d58b7633ac2ea46bd8d7a21fa5b4c1b310691ff640581a70ff9168e5e985a280cf13b41f2848307fe019a383c1ab1031) (q (ReplayFast.packedGroup 6 0x13541eb854e83f70bdc1dd40c79576031c01541058956129c08240c785ee0f4426a836d0ce2307a015c4a7155600ac55d82f707762adc1288173157a19c4168402b9556031c127825115322adc01581f9041207ec1038ab515522a5c0e2859d0436305c0c4862306260a42015c2d30a221354682802a85a70b7c173803b154500ae25383eb156200ac2bd84ab03aa1b6c36f86c50ef60f0c330853f00760d94551833709620b4c50c8aad07820b64557453f85de0bd4556866315450f0e25383eb15620f0c17782f5155a2a8c30c84b10c510f0e25383eb156212ac01d8aa3096218a45158a190c3219cc5568abd05b20f0c55741d1894e0b7c17182e7155a2a8c29f870c818f2aac1f6857b094e19dc4c681d105de0bd410481fb040e2ab45518ab515522a5c30c802d0252086c0eb8301018d19de31289bc83a315ec0e886db0d8a263433b82ef155919de4c682f5154619840b98abd07a6198e169833706d1188e25584a90afe33a2015c4a7006200ac55883eb1531161e2058415082e2ac46968ab2879f12c455d40fd808e03f4032403b807628e21ddc6770b0d09fe13f83cf0d120eea0c4c033095212b404b81888bcf135429245d3835e018a122c5d3049e094c1228b568ba7174c57a824315f9174e123825115dd0d1635c83450111161e2c38d4e8b5313b461b459f825e203a2bcc69b0d3a2a5227ec3e5122d11c626e84710a4909f648c8625122d04162c086368047008c08280648427084c13e43db812e0444237805307b503e634b8bba805300a407c44d1854e13f2037c3ff09a1019e294806680b701bc02d456989de35da187c4f30b3d0a26144886a85a70b9416942d9861e0b62229c11108a50076277801c805f15e4017447788ee00422aec0df1099056601b81588a7f0c940a744f586a613d229dc5411971147e2428c7289fb033463744d189da32ba25ec52f1a6512462948cf6888f14ac6774439870628ca214c67d185e35e2038c16300e2035217cc033199909f6027827c82a3010417c81da8087010c0a843bd877202541de4419851613421f8c53b07e1103629284e1033d01de27e807702f10f8608a881487bb1a741c0897885ff17bc28f41a58bde058c1db80eb0a3e06942718c8a85fb12745a7426989b22f120c7c08905fe12f20a6c14d181d0586651814d89ce308a0a5c0e70e721cbc29884370a820f946ba8419031e111a05fc0ab161901f634b875a803f1784320867c802f16ac3b94011803e005c00880bd07ba0f8424e80be802300443ee807d0f92005c1f084a9003e14fc2b4855d0ba610a205fc53708b501f63e0807d034e1eea00fc01f00fb00443ee84fb00fa1f240b183a7189e0f7a03ec7c1035605343f0401f8fd6005c3e087bb0fce12443f0807d0fca19943f685e70ebe35443fa86951ac21fe200bc7a9002e02fc3dd401b830e103200bc7a9002e2b6c3e4401780221f7400d80170e020eac07840118fd610e4008801f0f921b643fc85e10c3a1a94613875f0f7613e43f687e502c21f9c2bb87a9017f06cc3e0401f8b5200463fa843900221a5c3fc8d21029a1f22008c0bf04d202fc1ee8011003e16f431882fd029502fe3fa87c10a6605fc32984390fd60f7400883e10ad2006c2ae87ed094216dc3f385370c461eec27785f10fa60d6c2e98429017e117a311c7eb0fea1f040bf85330fda12842db87e70872194c63887e515aa1c9419487d28b53240421c457386ee118460a4565836e217221cc7e10aca1f0403e843887431a6c1d045658fc21fac2d485650ae5179e1ee8011003e16f4318862d029515ce24887c08acb31942b282690f821fd43f6817f0a5a12842db85730fcd16de3298541086e20ba2d4c7e10fd61f943e087f90d360e843cc873d0e161f9c2488573962e10e22b2c69d0fe9125e06e8d5c892306d43dd4439836e1ea2200c373190d04c60c0813087b70a2c078423384662d645aa824515e50f3629784a107ca13b45ce872d0e86111433184b2874b0abc62443a186ee0bea0b0c3e509de35d4073817102c10bee32a85e10d010a8632d82a0857b13bc2f842a1830e33c2149c3a7066509a629a871a844b08946aa4239871a2cca119c233049e09245bc42339602090c57d41f386a60d442eb41bf84f62f3a0bdc573082a00ba0b5c3ff07ca1d1a0acc22105f5025604a83a102b231c44f54159874202540ac89eb140a13e46134159874a0e8450389f102f60e741d0869705d21e0c6028bf313a904ee2a084370eb204ea04ac3a1074a281c04a815907421a5c0b5884111e606cc119416b8c3a0e840ac883f04d2222a04ac39d074227540bd8bf3037e05ac1d0817b03e605641b7883f012a23c20b5c795177a05ec32a81f309da05641d0816b0d4a14e411c8551092627c41f285291aee23c20b5c16f02d621020dfc3a1037e08ce445861d140906fe0bd8bf302b20e8441f81f302f60e841b7809510ce05ec0f9852b0f2a2ffc67783a10652273204ac4910f2a2ffc2958c0d0f321dd439e879718d230e432a854309da12840bf834b190a06fc3aa82e90cd20d0c30c862307b616dc04a82330dd21bac3b484390802179c2d48cbd0ee509a60d988f082f70f341cb839d0742273c1d289e50c82056441e836f0ebe277c0bd8c270aa6153c4f188e90902149c29b86510d2e32344ed87950b92) (ReplayFast.packedGroup 6 0x4c08a854c802700140158241005a008c55a857505ce075c370871f0b860004550801315560094558802f08222acc08d802915310096000802b0a3a146425484ad0072014c55481c5009e02dc0514013800a03dc0158241005a008c55a857505ce075c37085c30002046454c808d178d00160158241005a008c55a857505ce075c37085c30db61b8c0008005156200e40128013155207fc2cb8053044e01243d180651542012c021c04303d10196000802b048212a4256804d0312008454c808b0165014e0118ab50b2e07fc00080390db61b8c01581cb094e2aac1358aa100a60fe4211860f1565014e2af858903120992024c023156a165c0ff80311542012c13581e91556010e133827107962aba018c0010072008c55a84a7009a02142118ab30212181c54c83eb156d004e0008039009e085c0098084804b0004253843d1932004e21180c6800b00ac120802d00462ad42ba82e703ae1b8438f86df0d6e1b6c37180010956129c25684b107de00bc42e840b002607e4113821715562aa42cb826b154200940418033153202a409e8005025231fc556830105de0b6a012c4a7011e00ac120802d00462ad42ba81d70dbe1adc0b7832b027e06dc50c4013887a129c009885c804700040158241094e08ac2128ab1006215f40118025154600ec55d84b110ba0b9c0eb86e10e3e1ab41f7802f087a102c009c087002605bc09f80a902be2a6201dc2f70209009601180010456144426a8177010e109c2a64023839600ac00080351546129c2128ab10afa00c411580251566047c2138115004616c45558aa103f616742cd8abb15522ae41738828804b000401d803515462a6425384251562064428c85110902110422d8025121e0bdc1e7403b8002144426a811b0a99009600084a7084a2ac40828cdf1575008e08f811b04c9000e0c481091531000654b80250396008c5558207039e1b84359804300762ad400180fd00022a84116805307b60122029caab0056072c13282870093180c55c40038056072c1dd81bb04c9000654b80231556010c0128207039e1b8435985c30056090428884d501fa2a8402480531532040c6828065000225bc00181b50161014e088810b104d01260118aab152e081c01281cf0dc21acc07e8aa10076010c26e84d5093e126c2178453004a2aac10381cf0dc21acc2e1802b0482072c2538a9904ca040c2ac8065000221745518003026a02c201dcaab0086009410381cf0dc21acc36d86e30a3a146c28884d5007603f45508049157203cc55482190b3a014c0fb81f506260c441d98aaf069a03ec24a849f012e2a640818d05104a20ac1bb8822812f009410381cf0db61b8c0248ab901e62aa410c859d0dc21acc07e8aa100a607dc189851d09c2025c0cf80ee81f703ec5554049840e00940e786e10d6603f455081011552012408580648203086420c403b9556102c01d804700922a8455480fb0432018e20c8ab88077102c555810b1556009410381cf0dc21acc03180fb1572166c2d6802b039609940b8803b154503ee0128207039e1b6c37180f3155208642ce85b10bfe2ada079c26d1a75010e0128207039e1b842e186db0dc600ac1208519094e1444559810d0c1e2ad4021840b08262ac42c1887b07e600fc21e845d153216b405985930b3a166c0018aa9157209b40f44043821a009410381cf0dc21acc07e80651542012455482190b3a10643798ab90bfa2ada011ca97004a00ac10d811d03f208a415a82bf0422073c55a8aa90dc2012435980431566105c3038023156e097454c404383fa00940e786e10d6600ac25384ad03d62adc079841507762ac454c810100c605bc0b88aa305ea010a079c51d0a36146428880650bf603ec55c8aa108de0a3420680f283fb00940e786e10d6600ac28884d5157a152c3028ab703d7097454c81bb020201920ddc4a70816105455884511a15047654b851d09c2047416481bb041607f455a8aa9042a09e4550819d155e03ec0cb881e8377009428e84e1039e1b6c37086e30d6606ec550819d008e03ec40b85d31049073e0158241175a073c2bd857505be2aec0828ab48377099c140827b15722d04554411d823a2a6407b8a970a3a13840638117093e12740ce8aa1008e02340dd820b0b662ad20ddc0250056090425381eb0dc22eb40dd857107e62ac20f5c5c30d6602c403181a7036a2472063c51109aa1532015c4dd09aa00ac12780c703f207ac54b820b03fa2ad455485b30b3a0b2c24f85af085507ae06381f9049e00ac16581d18a22135408f854c818f031c012802d152e00d455140c7849e031c01584a703a20d9455a81eb05960b1c113821104ce2a5c55481bd0dca1b743ae82df05a6108454c41eb878203dc015824f05220d9455a82d9018e15ec27089a712c22eb4113821105761b8454b8aa9130e1acc02481eb00ca0c041bc8417155e2acc08b827f154209cc55c43c18056047454c81d109aa095455b8c190bad0d9628882290b662f0416541d58b0610aa0e8c291049e00ac33083ed06ca2a6408e82cb044e2a5c11481d11569047628884d5023a15320e8c24f018e15ec01582cb058e08440e88267155218ac0ea43bb894e161a1b2c2550ce62ada01ac4a7095a0bd401a42d98b2e16545548ab9042234a201dc2f500750a4628884d50a9d093e015821b8a22))) (q (ReplayFast.packedGroup 6 0x126045851501f60124325839f01db350426d8d04809302c407d808b00a601243d78d2101dd012605880fb001e071c2af81c90116014c01480490cba196407984af0c4a04e431c83c701d903ce07e869501e635443d940f3839204cc08480f30ebe1f52079c2cf070a03ca084c1a71a421f0a07ec1c902fe14cc28a80fd0266042416786a3166104263ea810389e6341207ec7ad0f621ecc1c28d3d12d903ee05880fb029e025c045804900a600a407e8103034e22f444b81390c4a193c0514103834e0e7c32c82d1117a0c241c5888a81fb02c404580fd1a4221da07ec08b01fa02c407d814f012e040c029865d0cb204cc3518d21176a2d4c1688b4b16520416305860d0f922d1c5a2857f0add025e08280b10a46025a082c0b100a6024c448410387a2022a080c4f30d7503fe0ea85b280133334004863e81fb02c419980fb9aa2022a079c3c7165903be0d387c481db2cd45928339165d031e6a8814e816b189469240b38366207a058c51500ca022a051c17f059e0e1c1a082eb0e11025e3d086a0811b04e409988a48017002c3a2408b8cb2197c1b340859296020e0d488528093012432f8a4b00a61454032865f113a34840d3894080a7014c04185150d46315c437408391ee014c69080290cb2020c168816f029e014c32f864f122e09f4469852b026e074c27785f117ee0dac3c4866b035a204c160860b1651020e6a880538092242a027c137121100a6014804f0cb201240298a6c80cb1a8c62b40598b061604044404f80b2013c3518bb51aa20cca02cc06500b2012432c8081834e2532032cd210a461e8419840598cb2230a027c04f0d0e012432c851500b2315c45440598a2a193c32c85db0d0e013c62b8d2110f206a42a8875f18f2201c240849d093222fc45888b5029622ea027c6870ebe1a1c28a8059031a05bc0a7804f0266196432f854f05a20d9c6098d850642069c031c5b316a616d45a240598d0e196432f85150a9e0d9c60981b3034e2082029c6a31671013e32c8a2e809706ac49740498cb2197c1df83668087234c01ec1af10dd00ee32e86590a2a00d62798bdc806314cc0bf8c47190900be3128a44805b06ac4ae402b8e0a1c3a014c659123100962e4877f1a95008e0bf85b68027172446e4005850a026a001c423193100060008aa70026000c1798224800700045538013006e000c55585190956129c2568511156a008c55880051532056455d803505e60884551858b09622adc22f844312ee287c10182e515522ab418882da800b001400082f3154d008e0008aa70b22008c12f84568047129c0008aa70d6a004c21180450a32144422e826105e63132009c00315560004553802300022a9c1798a9700062aac28c84a70a22161401d822300262aec5e88c1d0d5218d40048a9904c22ac422f8aa3156e110c2588977143e08041728aa9155a0c446184023956a00941308022804b2ad40128001154e0bcc54b84dd09aa3134558842f082a00ac0fd81e3157600a4551402b95622a640018aab0a32144455b845f04a626a2014ca9700022a9c1798c4d156210540018aab041a129c258817b12e626ac38e808f041e1b8c5308aa9053206f2012c0031556000455382f304c6008e3048ab6800b0004553803d000a004e11181e0800b000c5558001154e098c55b86091569000e0008aa704b2000455380030dce000410e8aa6800700045538abb000608740008151154d000e0008aa700062ad42c2805880072a8c0008aa7043a077c55884b10006138426a817909ba135400185a7085e2a5c5588415094e05c4456400380022a9c00182f3043d000e0008259154d00060018aa3006a0002001c023156a000401581cb0a3a12a425684e1005a001455d8003154206740148aab0026082407f81cf0db61b8c0128aa9038a085c02780b7102e065c3018aaf05122ae2014c00103a214742708003033a2a840028abb000200ac28d8519095a137426f80291552084c55c847f005e09e415b82d5155e065c01882f1069a16fc4a485e1129d00c600082131572001455d8023156a147428d8311069a180417b8abd0ce20d9a017c04f044e12ac25381f517960b242ab87b8805300041138003154200b40118ab503fe165c02581cf0db61b8c02140258b2e09aa001c1cb005600040028abb004a01340118ab50956129c014800303f208240ff808115562aa413d81bf1796155c18f86368007001455d80010056072c25584a70006089c17b81fb04ca18dc2af8188800700b40e786e10e3e00a40018ab1039600ac0008005157600940268023156a15d4042840b07b200c40c4802f153100c60028abb03922ab417082f70f9500a60018ab10002001455d8033153200a4017c44303f62ada014c02d039600ac0008005157600940058029039e1b842e180331532064428880030482146405a81071556089c46a825b08bd00a60118ab50002147427081f9041207fc5558aa904f603b45e58313033d000e0e5802b0002001455d8025005a008c55a8575048212ac25384ad007233042c6842317aa2acc21e8029044e000c0eb82df05c2353c556835905b9000e000803900462ad437085c30006071455481ff00621e8a001c00100060192014c023156a00045558209039e014c5548603042e018a012c113021e004e0fd8264800b000428884d5000a) (q (ReplayFast.packedGroup 6 0xba43c587750f1a1ccc3c187370b92194c298805712b61fbc3f88a8914f210dc2db848501ce326c22583e7094612942ee85df019e0344056800680af019435183a30a2a07743478481011e176c29d861114e616ac4bd403f8e6e1ccc25d401b922e22f437a80b50142085c02b86951a42061c23c8477072e2ecc27284db0ffa2a0400d85150a8e359c06a8a9103d201d4215803f039d07a60f48a86803702d4050821700ae1a540c383e91a4211e42fb8213072e006c1d387fd15022f04548808f185207a44fb897b16de29020f4c1e914ed015e0c383e91a4211e42fb8213072e2ecc26d83a700362a042a9811106a207cc0478057015e1734588421399523442108c4950aa507fe057845883d3358454740a194ae028410b82130d4a14e463c8a77117a1bd405a8a811a4211e454384370a82309c26d8cf30bee05fc0ea84810d4a14c40f481ff0caa178407387390e7a1d543cc84cd153e1d5c088809483ff280c2f280e70e7631a400b81fe83d302d454080af06be05ca050c2130142295c45e817f016a2a0429886f5184e136c690847919e617dc54381d509021a942a08437152219542f08ac10eaa1ce43ca84ce8143084c10a81e90a721a9405a8a810a621afc43a80a1116e349c10840a18a8a10dc24280a1118219542f0806104331e543cc87550e7a320a050cc450142329c44a836f021a2222109c21704260862113ca35149a10cc5294219917a085c10c8a8f0446295c05a8a81044b042452242239a422a4210cc2171a4202d454081b310ba35ec5478a9114ae0ba43c18c05159627fa10ac17d02fe24fa02bc057132902d605a869517e222f448b80b50d2a1be204ac09516e5084e69080bb951e1a5c54840b5817602d410a861d0425085605a80bb042a1ff40dd88d10dea21d210ac0b50176084e638853719622a3c548895914ee19441d38c1b0036291426d80c90c8230642a6885d0926083c54340b5816a2c5c6c68916817702ec52b420787a62d2a101c5e1043d02ee29b8203017507ee0d489588177245c45e81fb040e26f4548835b14520c2c52281a712b202ec37a42078d4614dc0328d210aee217410a820683f714dc0fd820389f634120fdc91703f606ec10941fb8406090419b836b03f60c7410c8a9117e62912110c0dd05f9084e10a885c8407348435182130d4634842bb820310b9087e0a9871707f5087604a8bea84371a8c54842198f2a2ffc0a98a8e842f1afc45e4203840606cc43a4215836622f2109c8d10aee0846101885c841f1784214420d82fe14cc0fb42099ada2b2a103c86d035a234205ac0b5122d080e0d681a910d900ae1b882cf078a00ac1a0420182d2038c0d141ff811e26020fec56b004107ee32a8653152507de6068ccf12f9034e069855483eb2fb43c341eb8b7609920f4c93f034e226a04bc65f030e0ebc65180971771078e28b8d1883ab14e46b8418f831e07520f0c3170632168a0c7c6b9031d077e1e9875e80b314d42798cd700b2018a0edc65118021e143ca41d7995614146564061871e0bea00bc4f100c2005a0eac751068a11ec26041d38b9a2e2a0e8c4f30ba234d403140bb981614841ce8c4102da11e40088c190aee127426c8d4101aa02ec22d8039039f0f5c09340f389f603ca02ac05509ba14942388c94811b19dc4c6404f811a013c434406d80da049200cc0190f01072e196815a839314a42d440c58a82332200cc019001a03120bdc17b1635026e365877c81270d740df8093013506fe1ae88f6837b038c06d4171891a0f94224409b8c3a2242049c09b06ba024a04dc3c706ba23dc352835d01362dcc06e861d19f6224204dc3d10c3a06f41a9835f06ba1b6444885390d4a309c2798b730aa2136c0a7809b064e067c29185c7139a08c40b888f9145a259c09a8297164105c6118838d16aa2de411981710222115204cc03305f20262070c24501c106f61a9835d142906ee352857681c303840dd8255049906ee578824b15f106260c489c90712271a0c4c38d0722282a0bdc13f048e2c720bbca390a4905c6128824316f9056601b81da82a3092c593413f96462c841288b18827b10dc248412984d2307a08ec4930aa104666528419034504360ae86d6820b194c082410b98fa145c62b41099ab62fca082c139014503f6196832501fa0ef4632832b06cd03f607e832d125623c40d589e881fb0cb4195836718fa145c62b869506560c9458b8c65020a03f4503832d064a27841bb838913a104164ed89f513a623b418589ca81fb319463e85171782315c34a8479064a281c4ea89eb154a27e207dc48f0b9200ea079c16302f103be04a8c7c81db197c1a640e1848a2d745bd82491609031e1ba893906e22502058c3c90141025e26f8cec81170a7c1e240638c621e4c5ec40538b921a742e040498a722d4201dc50b0a1a31dc225402989320382007c08b0162031c014808b1a421a8c04b800f00920e8c05880530cba196432f8515006a018c348803b192e02d60d388bc8077145401a82d1117a04cc01d82b706d500ee5a58b29117a069c08240298116025c02480b100a600a4257814f0076018e32583328077196425782d10272189469086a3074614cc28a86910a9e31e426d84eb0666023c6808063059a02d4145831a801f022c058800f00920e8c076803b066503b628a864b01d9) (ReplayFast.packedGroup 6 0x12e00d8c4f0046012a016c69d12b9008e011831f0035008e00d8c65004600b40c841c1836e033a0c8c69d036e217a016c0230d2a006c62b81dd0a2e00b40b1819d022a00ee17a80f2805b1a740164023835606dc00d852d094200ec523884b12722c5c6278479147e28dc0118a42807706ac0db803b003613ec0c8885f107e207c1bc8c4f109e0cac0ad8c6d0e222ffc17488570a6e31c40f6854d10aa216424085ab1285064601d801b0656056c00d8b1701fa06440b18c4f08f20874636870f0e221c5437786fb17fe1dd40e081e7060e08fc52e8a83151605fc2f280c5067609d211fc479047e17246a58a550bca24ea11fc6ef08f2056c29684a114a229fc0bf86530a8235ac3ac80c908c606744a18517178211b20e0c9e1047e28120c8c01b162e06ac296895d1256254c1bc81e70b9231b463d870f0e221c5437d86c90e5e2ef45ff8775099219a42868509049206440e04249962e254c2968193101e317c4a883e3088201ec24f8cb7085903f615282af12c501de15282af01fa258a01dc03b035606dc00d8077018e250440f895d162e089e195895302b60e94174407789f6058c34181a5076e089c3d387a910b231f410085170656051403b854d02b603cc42a848118da0174276820d87fe16ac20e8712819f06ac40f403b86aa006c067803b132e291c4ea81ab1272313c10e820d146d00ee067803b077e0da201dc01b077e313c0db81ab124a2574495881f05560de458b89530076092438883c4849302bc2e5852d0d921cbc5ff819302a6170428481c18962113201dc92512a602bc2e5852d0a1a00ec25a848112a20a8c62d40cf803614b42508249019e06dc0d5881f1282257458b817f0ca6254c25a85b712a2100c4ab40cf89f606dc0d5892512ba207c58b81cb0656254c4ab815b015e121421b84bd0e5e1dc40e085a70b6a01ec24f80ce84930efc1d58368848b0f944a8421d843a28dc1bc89e0844f212c1b8884e83ef0a94159883e803706d411381b5048a227429681f70492222c1b9817f0f6e1eec32584a1076a05b43a588c3036e1e845f78ca512ea068c0b488050a3a1a5406c80df17820a9410688b9115e11d443f85b7090e13a405b88b30a92006a124c2271af6088a122c1b5044e0e9c0fb4233815e254a114c5c9136108964278373107d07de1df8331036a089c0da8225113a08a40fb88c30d3e14e429681b7025231e42a888050bb622bc2408499093a08cc45c88b30e7235d41f2850684671a7c29c8479178215dc09488b9115e34c445941f791160a9444b837102fe0efc29684a10d3a07dc43f81b7100a11e445c85e50b6e22cc29b80bd18e215dc24e8c19115e136c243801b0d1208ae5c482bf0669006e0cf8b7f0a42006a114c1b5044a22741db8229126a230a114c17f0a5a128434e822308f2088445c85b7116508960da8225044f06ac43b40d3890e034a112c35711861a74112888b054a088c1d78479039e130c45c88b30192172428f422597fa088e0db88048227044c261421d86e60dc44ea41bd876e08740b48011037908761db82ff01d6139c0d1421b89b2136c60842198bde00442f54213876e08020fdc5170339005e243801681d303940748020816b13ec1da8c410f4232945f58bc10a3a11d435540ad815a001c53581fb13fe084c05a8a910d360e042b28b1708f22a0454380bb14ae0e9c3808a45042f03243208b9e817710dc24285310bc6150c0bf8acb0caa086205ac16309f629ac6118c2114ae02d454780bb0ac908560668d788177194c299817f162e11e454080bb150d084e53581ab12b107ee056800714d607ec4ac83ab14ae084c548869b06ee15940b18b171af611e406e8a81148a2a1c0ce8aa50a2e2f0453b4213800e29ac05681fb12b21a0c2b241fb835629aa0f4c85d1af625620edc0790576058c06e80f3033a048419581830f0101d629b80750a9904362378ad68177121417485e5017502b6056810c839f308c26d8c1883970eb424c85ef08fa138c665410d800e29aa068c6130ede1dc439b8bff159e11a2067c431085a138c1fe83e31a8a176c3a340bb8a761e0a05aca6b0d3a2a3a056c1b5117901d61da816d0c96126c3d08ca503461474291847518c61524274401b84b61172003c9170036187403a80ad0036001c05a8a8f01761e7c54085310b922a444ac81db148902b635180ad10ba006c003879f03f502b600d8d53011e16cc00d8007016a2a041a881f307a22a3c056817314ee072c2d581d2815b0f4400380b503e60d4404785b300362a042e48ba9171e2f0c15481ca814308c414d8af880eb0c8c00d4057825e1e6a003c01b0c3a015c0038a5900ea1a5c6908a5a80eb02d4540805714b217240038531003634841918a5b146a1944320807510ba02a4247845914a602842f182a7072230b431d40a193be03ac10e40759a42296c00d832302c602d45408cf31aa611e411389e080af006c30e800700ae088a032c5030325001e00d861d14ae001c02bc01b016a2a0433d80bb06460894547400780ae295c0038a910036085405a8a810d460774191849912b227fc5438a4507160432003c01b0c3a2a3c10a8a57000e015e0fd885c800f006c05a8d53000e126410d81dc800f2a0432980070d2a02ec27d854f0a2a0e8c5f1868d12b2291431e832902ba0e1c61f8a28800f))))) (q (q (q (ReplayFast.packedGroup 6 0x3a443087f7140e1fe42ae8d15064a01c46b185f7151a07844c283450b66179410240e9836e13cc2a683a70286051c25380e90fba213c3ed89e10aba345419280711ac6178c2fb81e112d60d142d9820481d30e9c13681b701fa05fc32a80e9078a1c3c602867f099a059c0a2853104a5059e56589f881d3059c24c80e50f521e9c01080e9080e2fac18a8bbe81fb0c9407e420182ce0ec410042158bd208520cec437033908de4ab83ff12a108a60d5895e8447058c27f414b855e0aac14a83ad005a06ac1d6891f124a016c0a542198ebe217210bc5c90e5e2ffc22281fd99ba014a015c17f0ca600aa0e3c0dd076e0aec0d085170d61070e29a84a71782336c2d1419d8906326a0c8c14707e1052e0c58021046e03b2096c611191e1dc428487848213145c28a83ad1ace0b5c10c8d44802b00545db40df8b56343a03bc37d154901b60b18c07030e196c06f8d570a4a07f421d402d838a071c147401b805a006c0da869b0d2a231462e857880d706d4111402d80d60424096826d036e00b4036404789321532016c02d008e01ac084812d02720b7c1df83670a722f0458b826d00ee0f143878711180a2ef40a2880f149e2b2c4f5414594a22b2c4f8412d805a042402382df036e01ac25783bf025a076c42783770616212c57080eb064a21640ad879105f500b6084804702720b7c0d581b7036a01ac00d84af100a053c43b889d08f205fc32a8377061622e40168897118635ec29c888b178217dc0c885e9115e22cc08ac487093a2cfa084c1ab036e01ac0a28109103e20fc1d381f510950426023806b02120514128802d09f604e416f81ab162e052c08a826082971c0406483a708f22c5c128814b0a722f040ce81c3148607d44fc41c38bc235d45cf8641147906764f881f5147d052e50281f504e5051608483ab025b06ac0db881f162e13ec02382df00d6006c296825912ba045629c8bc10a9a12641344109808e06ac0db81b500d609ec01382791185011e0d581b7036a01ac25783bf008e21144978891162e076c23c8a21139a28941c08109142a05fc32a8190821328841d38701042e283a023c1b700d604b4084826d008e01b641f81f70d26213a023c06b021209b4023853900da13ec2a681ab00362c5c24c8115125625044a980bb12ad04561df832b02b603f418f832b077235340b480d9022a045c614814503862b62084c06d036e01ac084884f063e0ddc425823f04510426023853900da13ec2a68481035601ac58b8499178204244a0895312ae092c4a84109808e14e45e0806d09f6153424c8b17090201ac19585131af6056c1b7810900d6052c52a823f1485052e03585e1033a28dc51e86550295067611f825c8213294411f8a3e80db011c29c81ab036e06d4035880510ee227423c8bc10caa0ddc45c88af05f6178424383ff0f2a1e640a58c390e7a22cc235849d1832032426d8c07033a060c036888b12fe0d8443f406d86ee1eec3db8d7b112e08fc0ad82bb00d9011e0d581b700d6006c296827f0212011c13f801b077e1a9c62b851704be31f2023c27f035606dc035801b0a5a011c084c81f04aa2572023c27f036e01ac00d83bf0d4e315c28b8537092e011c42b885f10960424427412d86ae04b2114c32b02b5009e32d8539100a21dc13d8479074e2f040c3888b1172225c01388af0bc62a943c3848707fe22cc3cc8c190e7a344c2f3412d835606dc13f8229025a217a114c27d035606dc035801b0a5a0efc353822904aa207a114c1dd0902315c29b81b700d60e9c38080c904921e0c1aa82288493194460287a50492300c5e98a42845301ac328852d04de054c114425186de2f9c128427f835606dc0da806b003614b4402887708f222e446183bf0daa1a9c2bb88b284fb06ac0db81b500d6006c296827b0756207c12c895c84f720145fe887684f301ac32882bd005a0e04445427586fa0ddc51b427392ba0e9c5234271980a3232136c38106ee2782135ca151442273405d8a2484d324bc4a9895112ae099609c82638bc235d2130c92f12ba0944016425f863e0ee2096c12d12ba1fcc38080d9028b058c60384790022051212ecaa5149d096633083bf0d4e095462b80dd02c607ea12ac661162e254c1df86a70daa2f4c4ab406b80360efc0da81b703562314430895f00d612bc518813903b6281c23c8a8d162e2a142f28d75068e29f20edcd7b03b60cba035c479151a0efc18f832b149226140358a071a9a0a7c1bc81e701920f1438786ef1ad501ae3fb87f90656261458b8a8502c6301c28980dd06de0674636851703061c445e0806b177a29f42cf80f284a71504663414580d600840a280f284a30e041c1892a849f05f40bf8940849b1ffc40084ed19e9037e06f870083eb0e0434d82a503e9092e32a85e1029507d60fa83c484930cfc1ee883a847f25a463640c58caa05fc5f9830b0f2a288c0628a26843b16ac416419195a603143ca404b8e52107a023c3b1181100b634c852d0c4a2d8467a402787020df4441402398ea12da00dc027077e008c00d8c6506cd009e00d8c4f0382006c62780230a5a12bc07b8b1718ca0b440258139035600b464b895d12a6014c2e487830f1a1e243c5873718b21bdc3ba84b7161e12e4262895107c601ec24f842d19ca169c4ab8485086e185c56f846705da0abc1558047004d) (q (ReplayFast.packedGroup 6 0x4041a8801b0756252a080c35101b1007e5fa801e805f00bc0748101028e0c8c0a5c01b1435051e191801b14da038c00d89e914960e340a38cd114d5051e67a8447098e09c43c1412998823462080c89101d2036443b8c0b0a2e060c46288c30a6622744458acb0f2a2ffc5f484470c3e040400340e981d20c8c1d3810d8036252a074c3a710ed00be074810d005e04a20a2c30b128100be0a18145148e283c2998a3713aa2b2c3ca8bff17d2077c01741458286051451781890a66194465d87950f322ffc39e866909f627342e48a21162e31c40f68845143a085451241458616051452e853303be32ec00387950c4a0b0a0a2c39113c1050e524812b94622a5429981df000e189452f817f059e15b41c28a06825303a4028c051112d043600d810d025224dc49e894f061624b2094c3b903c631f2086c01b1132223c449830b115503a61a880e881fb077c19940e98036252c06c801b01c6346c5368be706de006c299865101d21e545ff866901db172453240e98ca232ec34085e313a1038e00d8a6e81b3006c45340d782da0ed43258c92819f19440a940c7815e173412b40b58a5a14c4540409d99321b04079409183f6315a044c2cb01c101de398844880eb13cc29a808900c61ae42c1822c804f121401340258a5e0092038c1f71ab101b62ab856280d71a7c09440698a5a15a2015c281022e310a013c69d1ac9009634c86d4802b1a5c6b0400b8016005430d80f08037006c056802b0ebe1a542ec81b509e60094013806900da308425f806b112e22cc4628d15093203a407e406d80d2009c015875f0d2a17640d581b50a6a13cc012806d00e2058c625814902f218bc1fb85bc80e300940da81ab0ebe1a54015802700d201b41df86a70bb21204279806b1186225c3db87bb113a22cc24c85331a96194c0bf837111721e0c3c7853b0e321794636888b038e056a036c0c712ba21dc113894080d300ac29a8d2b00d6016e17b8c4a804f06ac0da81b7004a016c6958069004e01d2034c5d900b6126468a8d2b00561d7c34a8481035606d429a84a7077e1a9c05a895d10ee254c4ab85330656172421b815b0b6a085c1578d0280b700ac3af81ab036e0efc035881f097e015662786a680571d7c34a81ab036a06dc29a84f3004a00ac06c805b184201d401380e900aa01a42ae884506162182034c75f0d2a13cc02d8c2101b200940db81b5035600ac03a802701d201a468a806d144228945188aa5143901b60da875f0d2a0364279805b184200940db81ab005601d40138051077e01a41118143025e058c6038d1501d201540bf853509ee0f7c2ec82cf06161fdc53e8a85151a01c46b1853107720cbc06b81f9014a2f840c982410d8e1bec3828737060e309419e80e7033a195c2cc809080ab1d7c34a884f08f234540764051913a224418588c4804f13cc610875f0d2a176429a84a70cb60a840c38525004e2f9c1d581630e0213dc04e819b087615842b3864d09d2015402887bd00d9009e01388c480eb1d7c34a81ab036e01dc4a9405b877e0d9c1df875f0d4e00ac34a85d9090206ac0da81b70a6a129c01280b5019e257443b87c70f92254c68a84990a6617244a88957086e085c39c877101ce06742ed85e5019224ac6a284e709c619143da84f70256050c0a580750c2e062c02d85b481b300ac3af85d9035606d40db8535004a0efc3eb87d91096225c49c84791a2a358c0b187bd09ee301c01080d90e02038c34f836680571d7c34a81ab036e13cc0128d2b00d6212c40f88450322058c0158c2110c20c2c0fa884f170620fa015c025036e01ac0d5881f02c61e9c42587a90ebe1a541df885f0d4e313c109884f03ee00aa07ec8b9154a22ba076ca5114aa293c5528a5e81d30dc413a8a5e81c728fc5218a3d149203a451b40b5830e11ca03bc53509e6009440f893919b62f044ab8c2112a201dc1144075875a2f7c0764025803602d401281b7035607a2012c0b5004a06dc0da81ab0ebe34ac402881f0d2a35ec1d8816d09e60eac0c88beb18e207b40b480750192004407187db0f4e1fdc6a087e90fc6195431e820e804b14d405a802502da0ec46bd81b700d62b840b484f70f4e1ea4071406990ae213c42c885b10c214c40bf8655090a10dc2f083a10f2a1e643aa873d09961192012c1c1016a06d40d585d90ebe34544a9887712a2120424c86950a620c944ab823702b616d41578025128201a44af8bdb075225742ed85c9025901a62f080690e150096012895d17b6257c074c703074102d600d80ad016a14d427980e9077e03f42a780750d4d03f605a81b7035634ac40f40b58a6a13cc07483bf036e06d40d5854f01fa20fc445892b016a1a9a07ec53509e6153c34a854d035606d40db80e9077e05140b686a70c961e8465283b5177e06140d180fd02190516240895d103e21dc4a9853317821264192823712ae16d42e485e5025903f61da816d1782329423a81a281d3006c056853909e603a40da81ab00d6153c610888b10ee30642ae83a70d2a231445988b901762272074c4f30a7203a45ec86710a9d03a6279853901fa03a40db81ab0a9a153c632881f1256120434a895f1832336c5e083810bc6254c4ab8237078a1abc5d840e981fa13cc29c8c5d0e960e9c34a854d036e03a424e8861107e213c112869281d306dc279854d094e) (ReplayFast.packedGroup 6 0x9042eb800702720b440658c9712aa02bc2e68b4700322c4a06cc2410bae001c09c86250b9609041688b4706d600643cf8233162502360ef84fb0a6e2c5c0f6854d09020364517865102a61e0c0468c0502c61e7c1918ce114262fcc50640d989f614dc2a6848103da31c400380d919ea060c276878312a229d40b18ce0811b023440d40d992ba032e3cf832302550236328821f0bc2255a03bc2410f3e0daa020c1df000e053c1688041112209042eb813900ee2d1c2e585cd1169020e09c807716950106448800718e20b440a78241027201dc5a5836b07aa2ca415680831832136c2758c1b0081020e126880680ef1894461404199ea21e2000c01f0016000407185390036010403b80ad01b213ec01a8bc11436298c532854d027217342468491093210dc53440778a72006c03b8cdb178229945318a690b9a14c4057848d086e1d9438540778bb212042798c1f019609040be801b06c619c45ec8631025e0f8c0d4885109ea173403b86cc8083006c01a8b17114d00d600d80828003006c4a5800b003e036401a80e30002058c603853909f6153462b824106c619bc1d38701030e13fc08b8111001302345d780410d8605da000c2410186032c29c84fb0a9a315c12083630cde19cc5f383ab0e020d2416380090336000454d82471539032e00d80ca806b038c00d894b162e13ec0f6801b10a6029c004c53918ae090400d83630ce62f9c1d5870106920a34163803500122c44583824715fd038e120836c8197029c0578850811b09041b1867317ce0d24070401f8016007c071808d118903162e78acc811b28c430e81df000e05f409c8189035202343be8a950da21e3c65a408d90c22c5c542401f803e038c462895f0646062c30e8142803f038c462879f12bd002e00581a70016007c33083ed06be038c29c801b01b213ec06581a91436031429c801b011a214c5258a651782336c5318a6901e31c2c6178060819719841ac83ec818b02b409c808d0a9a214c5328bc10932298c1318a68811b006c58b8852803f002c00f80f1022a002c0ef8007018a2704065808d09da051c67a8783180a0c8c61a8988818b0c8c00381a9028a0d4409588471422285c58b80c507a62f4a0a2c007035205143288845162e354c0a5ca21096a28720a2ccf50c4a13b40a38783180a30d44258d53147904a60d4885e822b224400f887f03be001c4618cf50c4a131c67c8351113903c6005801f118a03c40ef89c3000e2a544308b171aa60d445428a7d14be040e32984b481e306a4005401f8296006c07186a714da1944299817d0a8a006c3af840905a202b40a38ac3027233d43c1878d0eb213b43678c5914c6064c25c85f9003d02ee3af80ac803f10fc532400b8016007c017c66106be0fb200fc01b1436002c00f802e80a314b42508bbd0eaa01a421a8cd8803f006c4a58bcd003e006c5e683a7017629bc0288a4a803f05bc0a785390266006c05680bb08f22f046bd85f701c600d4534801f14c502ee00d804880a3006c23c8d7b1a5629a44f480bb14c900d62f185e113cd007e6ba8487167e1274532400b805e0144005892f0266002c0b781df029e0b4464b8206801700d4517803502de14cc078801f073a002c6208007178213bc09a8a310c42008a00fcc710a6606cc5188a0f1442211432885c908f219a400f8a2481e314cc01a816f01e20e9c0d981df000e053c27781351462008c5e48a1d08f235ec51285f704d6345c08a40f1806a28c432881b303be001c25084ef143a283c4228479144a0ffc2f08cac806b04a40a2400b873a31045a88bc102da16940d1810301e2002c202864700690516099816f036603f41ce83a7152a077c0a7885f14ba11e46bd8a8b0bee28142f082388257291c1858a5c821b19440864129826605bc0ef8007029e0b44312820681fb05bc07e410d8ca6297a074c48700af13c432085e107fe075a028c02f021a2f341d38366809306cc429402f805e19841f6801b01d21874024894b0c3a13ec29c866107da006c1ac854d0902014405681db0a5a292c5378a1b10a605fc185813914762b8406480eb064a29a44b885e105623274363876f0326185405485ab14ca126c53140518c3a006c3f08a4b0fbe29bc50d805102cd012630e801b1296187427d85390cc20fb400d854d06b204a402480ad0a5a27a45258a1b02fe2b2c09581390f2a29a4364847903da064c42980a914c9012633083ed06b204a427d85390a9a058c30e801b09ee27a4525817f15961e54364812b14d211e402481ed10a62994280853100ad04ae56587990e7a006c05d8a65162e126c429821514c504a630e80e281d30d7c06c4031874e0cc2017c02f006221fc492801b134e0eac1918144806300bc018887f0036269c06589c101d2001c276812919ea2632094c01b134e0c8c095899a81d3006c0ef89a68063006c4d3887f0f3e2492017c031005d01461d88163188213dc100403180a203a40948185056e35ec1918103000e053c16888c31122189409c8b29113a2014083803082070e6c62081028253006c4a583b102520362032c48f01f60192074c0e900a10616191887682030e9c4a540518202061402881458322062c4978145127106464af818b89f6099c07785171a0906263128a94830b04041b341838c4a051a0b3c30b1475051e2998be88203))) (q (ReplayFast.packedGroup 6 0x1640e8873901ce2e543018b8080a7006c47b8661095e1894168805317261e3424f8c590392243206bc5c900360a9406d83c481a3006c05c88d30d2a002404588fd06f6078c068835511c606bc43782ab0cc2175c48885c9077e1a9c1e287150eea035c0e583ad122a2b74242832b05e6185c46b820b16bd035e00d80b911a6022c47e815d06f61a5400481e301a20d5447182ab078a1c3c36989110e222ffc684850d033203240d7886f077e23c436b891509320a8c09240d186f6006c0f081af0f1e21bc38c832b18da235a045c01b122202e446981e3001219841df86a70d2a035c1b3836d11ee0ea42ed85c90a5e006c0d7886f064a235c157808b11e2072c15c8915086e121430980d10ee203243978c610241022e15785c900360dfc04580db98f61c3c3128737122e32fc66d891481af006c18f803c81731a540048661077e1a9c06f81e2805b0edc06e80f1005a02e406d401188f200441d38d7b01ae05b41da8ca506d207142d0811903de0a0c0b485f5057e076405b81ea81bf11e4330801b077e24540f4849d039e31c41b4890d017a121c1ff80f1024e048c4788295057e03242f280df11ad07a623c801b122a244421b848503d223f40fa802788f2006c48a8bfd075e130c01388f083eb006c48885c90a5e19841df8369120607841b8878d0f1e1ccc38c844b078a029415280f111e107a623c801b122a35ec0b683b511e2068c013c0c9004d078e0048661077e1a9c0f18367030a0efc627803083c7060c01d81858036061440941e192220ba448141db88f2006c07980250f0630141ee833f11de35ec47d41bb8b922ffc0fe812882d717940b541b78b92172c4d841298e5e2ffc68641178bc2122c1fd40f38b9204a2078c0dd1a7d002600d81b70d3e246c0db8675037613ec078854d01e6058c01d866f077e1a540ed8b17180e07841ac81870e020fb45f08117001107860ed8bc108f22c5c00d8903122a244409e890d10660e820edc01b03b607061d383ab0381076e00d890303af204c1bb82b3078a1c3c602846117e62b2c0dac91511fa357c47840f1803603c446981b706b20fb434f8675037613ec00d869503ae2c5c5e089110a9a246c48685cd09320aac0da891481e306dc34f86750376006c46984fb00361a540eb8b17178224442a689031236243424c80f11229075e00d87cc8377006c34a886f036e19d434f891b035e234c0dd81ab038f0e9c5fe81c191fa07d447841ab803606aa0ddc01b1236240c0dcc65506ee006c0dc881308f22f0409e8915121a1a0424380570f3a23f438c8d7b078a0a9447841b7803624620dac70b0ef22b4205fc48f0b9a02fa0d5c1b91025066e2978a808323214c0d9890a831f06a44a5418b90a606260bd890a830b06c446941838036204c0dc886e82f706cc453410f821e1f3a027c04f111d05de279818e82cf246434c891a828b23ac0a288fe82a703741db8b7282a3145c28a83b71855052e0a588eb056620320a5c2a7054a20420a4c4f9042102460b18090828f052418741458462269a0a1c8cd11960f94468413f92a609144ac413d8bc22452099c025122904ae40981ad10dd04a62978d42822b03f446488090372218a07ec761102206bc3fd401380260fb42e689128027172c00940e39166069c4a940d9900a032e0d48876811b006c298853314cd020e00d8a6514c619945344051826a14b43648d3700a101960bd813f04860542020c439147629945318aa514d1008e29985c901520192005c135094205fc29982e90f061e343ac86cf18b2064c21f806880030004005824100360104011809306c62f341d381a71259008e000800b01060104120836d000e04d429684ef06d6069c0d9808d01960e9c64b8931004624ca065c007026a14b42778a310196325c01189308197306c23c84db183228bc29682410ca2283c5108a250c8216e40ff408d9792212401188468107002c12081df06d90106000816f001604cc0208083011a0f4c0658007029e06cc0d38321078e03641208c0b1882148c2e38b1f039a056a06cc53903aa31e440f8499093a25444ab866512a5032e0ef8040811b020c0208001026605bc005824106d60f4c1d3875f029e0b445a581a7192d020e02080fd000101de32882bc80830004005804104820d8c1d3801b034e252a020cbcd0001007e120809306d500660f38af68003007c00580010032020c04986a50c3a14e403b8633000e053c09c8041031a349c0ea84811166173445c813d115d01de0dd861d00ed020e00c8083011a032c0ef800701b2354c0718a2e822312645868cc31731038e328814a81b309042dc85d70352090406182d110862f240578b128197023458b81a9108902360be808d03be001c05a81390196354c06c8a83064629ec0578a47091a0f9440783930c821daa06cc1391a3e33d43c684ed0d9e1df453840cb800e0b4412085d70252090406185cb0c4a35f4589408d962e04a427d85370a9a12040f68b170ca2054c3c181a9072a2162041c89103be001c0a782d107a6020a03bc1a91009006600c861d11220064352861d00ee18cc003814f0272010461381d50932136c0468cf310ed02362fb8b490bc6178444340778d4a18740dd8633000e053c09c8805055a0f4459540418482200c0618aec8033010400c8077125d006604681df01b2) (q (ReplayFast.packedGroup 6 0x2434a804b00f201ec58b86a700fe244446b890d0b920abc24685ab0c2e1dc40dd84fd0251012e01083d306ce008c01c8c4f030900e61e986a6804700841e986950072008c004802107a60db41b3890b162e01ec03c84fb0d2a000462785b30d2a25c45318a65129612342d5804b0a6a151c20482d11741012e4b88a630b5629942468a1b0a9a047c08d849914d20ffc6718b4314d627a40bb81d1046900e634f80388047008c34f83d300421a5401cc0011215008e01083d306ce1a9c62780f48043008427d80090096006c011807900f62c5c03f83d300121a9c46b85b3121a2444339867506c216ac2a683ed023e074a011c0210096006c03f805b0072058c27d83d30012017434a86a71236204c48b86730cea0d5c1b0890307da026432a83770046244419585cd05960142011c54d090207b4638813d122a2434340846107fe13b43cc872108361cf41f1802280ff1a7c48c405b830a012e01083d30012013402d84af1216012c03c807b162e326435389710b66298c532867306c231442d583e50b9a2e6a025c3d30042012c1ab8a6c809700841e9890b0096058c02680090d2a1a9c5378a4b0ce60d8432a817f134e026418f8a3b17e60e243ca8c39068608bc179832b0111016e02686a7097e29aa026c69f14d9012e1e9808480430f4c004805d004201e403d8b17009a326402583550cc2175c2d9807f003606dc48b88d7121a016c488407f8b662994076897114c629ac02dc5ab0be5012e58b86950095015648a816b11e1012e02a801b03c2245c46b890d12221e341f284ed091a16ac02540559216292c5328a63020629aa026cb1700f6051a010c66107a6008402a80fa80430c7c01080398a6a016a010c0090d2a008400d8813120623f448b82b306e200e462481e080730acc00d84fb00ba14dc63881ed0a9a243448a848109da006c19583c5041a235a011c5ed08c900861e986610d4e03ec0b180090d2a242c5358a3b10a6292c29984a10ca605fc0108a6501da0ba405484b50b6e008c247878d14c629a4097873300fe06940728449059201c40af82f70e4d0086250885309f631c40f68a6314d213b42a083ff00420dbc1db807113d203342f28d790e721d0439e8c390de20d2c13b8303060a134a010c4fb03da29a46388a630a6e1f7c3f0816300ba068c2d2819f02d201340108521065600cc01c897108be0ac42d585c50cd903ee1e9818501eb021448540b7928a006c465402983be001c2508919021a240c471852b181a1e0c6028bf3159623f44788d7b11a602dc5ce80610d0210d448a85db005103c660c84db093a14dc23c822105fa03540cf810f007203d206dc05111c50296328852b0b9619a4052881301b6240a028c0c300a235f458240e78366230a06fc52f101e12445fb85090f1219a206ec0771231036e3c1878b180a1dd45f98acb022e06d203bc8f710de01dc48d40d9966e20d2052c0a5018e06cc068c1ad11a5031e40980bd834e207a05bc91b12060e3c46940a581b221ba020c1a912b900fe5358a6313d229a40b58a64805b03ec2db400987a60024016890a806300c4020402d8d2a002401683d300021a7c05b803f00eb0d9c45381a702020cc201fc3670002313c5368b17011a0db453280ed129605f40528d1519b617645318a6909020ffc01f8971065e16ac1d485db025900fe68a8a6319b629a41ff8b1714ca10dc2ec8481057e0c9451d80750c3e17043c1803f0f1901d60ae85d90902345458b84fb17b218c403a817507c607940e181290c7a1ce437e830d032e0672052ca1b14d6102416881390b821e343678c5903262c3c25c80a514c6110424f8ba504b6049a05bc3d30012062c1e9800910a6002401683d30d2a000434f8367189e063a040c91b1222243448a813d1ae9010604088a8805b00b4004869507a629b448586750d3e0d5c1b08a6f1496269c32a80b70082069c4a5847914d202e45e089e914c635ec0748a3a8173195410440418116229c27d8b17063e2f042a68499008102de00483d31216214c0d980c6805b0f4c016405191c60ab4409402d805a14dc3308009016e1a9c05c8b17093a229c6388a63034e34ac4a580ad08f2073c53483691496150405e865302fe049c12d82bf00a225c43918016817302dc00488530172031e0d4808a8173002442981b3016f0024485402d87a600b433080090d2a299448586a701da06a442981a7114e13ec18f80b7134e0da42eb80af06560bdc17982f517b233140bc84d7015a059405c817114c630cc5e0849f18b603fc08482c48173269c4b882a914761cd439786ed0ee2031c05c89e90396351453485db127502e613381e703e20b1457540b794ca06a4429831f1476057427d814102fa1f7c3f083551496194c17483870f061b4c0cc80c905ee0bd45ec8179015a059425a80b714c6127c091402d801200b41e9808b929600ec453402d81160f4c33080090d2a29944a586a701da11e4534802d17fa0ebc1aa84c313d2269c064829d0a3d00b6242890b0a621f8433083691496194c0bf82e90f0614ec2f289e9057200b2045c00907a6064202cc5430015002605c81e30036234c0048b170079002600d80b911a6078c0048661077e1a9c34a89110b92022c47e837b01a20d9c1b688f701ae23c40e582b9075a24542428053122e14d468a81bb121a) (ReplayFast.packedGroup 6 0x6343af890d10de23dc4888917029e04dc1f28b3d19aa01141f983f51a162d2c58f855b001a19e4171865b05ba2cc2010c9111236246434b89190a5e23dc48d80210c86077c486891707ca13b43128c750965008648c891b005a1d7c010402d805a242a012c75f05250046002801106ba0d3c1ad80571026246c34b8024805310dc24183cc804b00a448d4011800a005c004890b1026246c488801111a6009402481af10de00b65e98132804b0044004853918ae21bc46981af1215004600b891112360014409890b00221a640ed401190260024321890d12162464012886f0d360042012c00918ba077404883e100750016004875f0009002e3128038800b002c02e8001004a00b4002805100b5017601283290059016e0d480308097094c53a40378352254a016c00b000a00b400081b3006d00b6012800b002e0014330800906b600b46bf85cf015203dc06185d7162a06cc023402d836622ca005c017000a002c01280f70012016c27d8007123624442a984a10902017447b862500be012c1a88903005a24342e48acc805b052448a86970059012e061804a80bf1944488810700be24340e48bf70f121a5c333405f829203e448a405d8012005c07b835b0186238c6be804b8cc21a5c025405b800a0094003891b00b61a5c03b405b804a005c48d80050cc200241ad869701ee238c6be80c3009500160128017000602d4003805b0c3a2a5454180a9000a28bc09c81a912ba1e7c1918a5d148e05fc0aa8c66800b005c30e8a83015203dc1a7835b14ba030c1f680410012315c28b810b012203bc1e480050141016e0128003000e005c00480e706a60d7c29c83ed18f2024c09c81b3113a22cc457817f0136203a001c0030c3a2462001c0171222015c07b800912320d7c29c81d5037e030c471800710de053c63c8d7d026e243402f83e5158a000c573405786ba2462028c009078e042a025c5d700262c52012c0170012014427d8025183e1d7c5328a6b14de29b4328890b03ba012c25a807d14c6125453440258012014462e80510036246c0b380f7030a0024024801700362444048802501e624543c180eb180a0f744784051831203dc0c1404d8a7a018a00bc0090a6e315c00b404b94de1a5c5364017801215dc00b40499232006c5364047918600de34b88c4802f14dc004811d002d00c634b895e802f009c01880171172201401b8d21019500de00485f9115e231402388c306a60d741af889d112221fc3af817f014e001c2f0852d0272064c3638737035208546bc803710ed011e46280470d2e0002023c8c50ca200242fc88af09120d6c43f8697040500ce0078be30665005e0188027002e348401980bc802f00c40138537001217e4023866106a60d7c1f68551183e024c24084db0366218442a80c7109e33f4425839d0346032442c8861109e33f442583ff0bc211ac39d8c69002e0c840ad40478062011c0d98858808f00243af8031004e14dc00480070a5a00cc430885f018e15442a7848109b61a5c60d8ce10002213c3c1835b181a20d201cc697146100de0648094806706cc018c86f004e204c0188d2101a100c640980090bf2243402f802700620d740df875f000e053c09b808f121a021c2d988d70b562b22018c0090062246c48c869701ba0d3c1ad80a511c500c63af8006804f060c0c5402181ba245a005c52b03350026005801b008e008434a8031001219d434f886f11a6246c0dc81c71205004600d8479122a0ffc243813d06ae0d8448188e30caa0e8407487950f3223f461c873d1af61194478850b08010026018800b0036011c1e9803900fe234c013836700220022013c01b039e009c48840098016006c010803911fa00c402388d30f7e01fc1e980090d2a0da44818371006607843c7871918da0f1446b82a500e606f44784033803611e448a87c10f7e12740788c710d120edc48688f1090e0a942f2822a8063002c010818280170f4c485800b00420f4c34a803300021a7c018836680670124005804700420f4c34a804d129611e445380330cea0d5c1b08bc114de29a452589a714c6195405c848700ae27a46bd8a3a80670f4c536800b87a6242c330802107a601d4330804707a60024005835500921a9c4d387df12961f840c383af039e053406a81130342175c11e803700660382005c04b008e012429983d300121a5402887df1296292c23c865302fe29a42a0805b14ca0ba400584850f0602b429d84f30a6a1ddc2f281bd13d1016e1e9847914d21f843ef800901e234ac24e8c710d120edc5358a6313d204d424385e505ea2cfa028c661007101261e98049009700841e988a6808f011c0d7804700360084437404787a6242c1e980210047069c453402180420144025869f0cea19cc3308023003613ec1e980090d2a1efc3e0891b11a624442a68d631026011c481835907560fb406182c7089d011e00d87bf0f8213ec2a68d6303ad0086028804b0d3e19d433080230036008427d80090d2a23dc48d8911008e240c1ac83ed055606c4409807900f6235c2d98159121a15340e685ab023e2d6a023c01b09f6016c48a81b1008e204a02dc01b03620184409879900f61cf4385890c80a31a54011804b0d3e014458b801b09f6246c40988d303da245402d81c11205016e159857280a3065458b81850045012e1e980230036)))) (q (q (ReplayFast.packedGroup 6 0xb2451d80c1003225c2011c0030076006c011403b8006002405d80270006006c0008017001212bc4a5804902a6190c23c803e807300e443981b3103900e60d38d22805700040048c4f18ba0d9a014c00f18c60cc2012c89d1172230c45786530b9e120c09d4005830212843128a2500522872001c0390002005c004800f000600940ef80050a720d7c653806b1a4e175433c840f00da17d2002c003004a00e400080170012077c00384a10c86003c5f18d210066315c5e985271222243427683e511a6151448c802b11fa24542e48ca102ba18f4002403383be00ca012c0090006009429c8c570072000401d803d11fe0cc429c818d120a315c434897517b6232447581570262349c483403d80120004012853918ae00e4198853918ae25d4021403b80120004012853918ae00e40094025800600e4000801700120d9c0128be502c2234c47b89110076246448588f11a8e1a7406b403b82c2244446981cb075a2464485891506f61214029875f122d0096004800100720d9c5f288fc80272f9419840038002000c0098025005e00e40078be31a42005c004802b922223dc48c88d3120623f44c7852f0ca617240c0838706821c143af8783000e1894335402586a2238a009c0090026242c62e818280270024000803906ce058401e400380720024120803b0006000401d8d21004a005c12080c300120e6464481f31966004c4098d7d11a602fc06d8b0b0056065c571403b90260024120803906da005c0008363007614e404b88d280070dac33088130ebe000a01ec8d3102600ee0d8890a80730094000800900721d7c01d86610a720d741b08c6500d631e42a883ed0bb6120407e84990b9a243448a8917005b0f94294802c8077002401d86430ebe00e40128001007a0d3c003804b009a349c24c85150aa6136459d404d8a5212844868903122a0604014c0290b6d012e02b803d801200ec321875f0072009448c8917121624342e4869d091a0f94094803d0e220cac18f88d711fa0dec636403d807200f4485403b802e00ec1ad80130bae030c0258039004a04ac19188e3102602ac22783c91616240c1c388fc80970d3c01dc90b0f9a00e60128001002e00243af803b0cc214e41b0806b18f215441f685db0902012c24c804d11a2232c0a188cf0a5200e2026c009000200ec29c85510096126432c836100d6005c49a85d51b05012e004803b183e13541ab80010cb20d8429c806b013e31941ae8025002e0454061866107da319449a82c70296060c408814501562be201dc009004a000401d88d30c861d7c02384791232245c02a890c8077234c0008d21121600046908009008e052c3af8025002e246401d81ab10de245c486809d07ca1a7419582c91709011e1db81510436153a01dc0090002009448c814918f20544409891511e21a74268403189e618b40264025802e2442010c80f09222fdc2848d06803b194c05140158ca604ea006c49f03b9002e00d8947034e2282002c43707fe120c3a7872d0889000600b8009001a0054002864303be001c05a84a10076002c29c835d06a60d7c0ea8d27000205cc2408093015e04e400e83e5101e1d243a687310da21cfc02f877c803b29f453a8a4f0a8610dc0bf86551a72143a005c03b002a003400281df000e005c05a80090c8600740108001008e07745e98481004a002c01881c917ee1e24025817306a20162025c0af018900c634b8a7c804b2a5453d8a2f04ca2a2a010c01d0076005c0068015000a077c05a80070012190c1a7835b0042043401280310652011a018c4b5000d00963218329115d00862508a95118629ec52e83ed17a60f940bf8655015e0144545401d80760054006800503be001c00b80b50012190c0b7804b00020084005801d034e2fdc0188789004a016608685c90cd500860b78a9500b60082025c03b002e003400a800503be02d400380090c860d3c1ad804b02e627044d089c3021a016202fc17f049e11e452a405b88f2189a025c0af026a012c1f28045101e142c0bf874914ba1cc42e7844c809704d42508a7b14fa293c328817f034e1df44a886c708f2012a01dc017001a005400281df000e0024542803b0a720d741a9861d184e349c0a78a2114a2038c45984db14fe04e467e8cf30bc228fc2fb89f1073a08e201dc017150a2a0c01d8017150a00540068001069e0d6c52889b1019e1e0c6028bf3063a28fa002c0050012086400b800510ae0054006800900be14e41ae835306be187463c8001109e05cc402805b10a9017e0028861002e215c00a800d0012217c34b85c900020d6c41a85d7018635f458a4015801a006c00280170012214c00a853900be1d7c535405f8036063462b88a71a4e020a00ac00d003629bc00b8a65000a214c0048a6d00be29ac3b6849f0932005202fc00d003600240028853002e29945378a6d00c2017c453406180362f4c321801594d20054531405f801a006c00b800510a600240d3894b08f2190c041404f895e006c09a804e80bb006c44f81a7016d016e0bf804480a3120c129872d0e7d01161f28011826a026c034400d800a005c0048011001900864618021151d00ee34b8a8280731734016c3ff0ecd008651781371516098c53d400d9026246c47b80210a72315c0c6886f001a00b40ef8d27122e04dc040402d8d36242a006c53918ae) (q (ReplayFast.packedGroup 4 0x2b94574860d15d90036000800b1a42000c00b8009001a1d7c27d80b5000e154c191801b0032004c1a88015103e2f2442f8845109e041442540159a4201042e480a91a42093c2408007094206a464b8015159a12544a840138032006c00580090ebe00046908003002e175c0618023004e004c41a402785a202bc2278bc90b9a2c4a00cc00b0002000c69080170031008e1e8800a8037002c194800c802b25744ab80151281006601b88568027030c2eb844f01b1003600580030002348400680b310ed00360d481a71009002e006800118ca003400180010032005c00480270ebe02b4014800b066214e40c6805d009e003c00d868b0bb635d42a884991292069c451400d8006000400c801700120d9c011801b0026315c5e9800d03ba14d424080ad143629940248a6314d204e42e4802b80de037a011c00300320d9c00d80010012004c01580848033000c00d8001002e002401186610a7219641ab836107da2994525801902fe315c0c688a70062298c02280ac8033000c00d8853006a00640bd40238006005c004802300762f4c00681dd0ebe1204046801b14ca01240768a6914c602b421b83ff07ca13b45fc85ab065625c201dc003006a008c00cc16f0006006c000801700122994429894b011602a4023897501220cac5e5807113d2) (ReplayFast.packedGroup 3 0x190c00a832d0b6607742408bd303be0b44003836b0bae32cc01185db003218945c68ba70c1a2eaa00cca1d005a289200ac001001600440194013801e2f8c0ef8007094202d43218d2114422a0c4a98a71147e327c09c84ed02ba069c25b88b30e862f4c39b8a7f01a62fec4f8863d19cd00460058003001a077c00380090c8600046908017069e0d6c00983290d7a173435e85d7049e02d405780150022069c09f4015894222bc01283e5091a0442009c00b00060004690801712a6069c19488b2801b00040058d210006005c004800d0a720d741a9835f0c3a02c40178c79003e030c3af8649000e053c09c8039015e))) (q (ReplayFast.packedGroup 2 0x145178a7b151608744c14005801a002400a81dd09020004005832d17a6005c00180110026003c5f181df000e02d43218d210b9200641a88005125e25444ab8139005500162e48005003604e40108a4f003a28f200dca1d12ca28942d58066800b00146a440198012005c00080030016003400880130b92) (q (ReplayFast.packedGroup 1 0x2c4017806b1a4e17540a78093047619e409c8065081e163c2b185f4800b002c001800d03be001c00486430002005c0088013002a2f4c0ee832d0902) (ReplayFast.packedGroup 0 0x2c0018001002e002400681df000e001429c865906ba0d4c1af861d194e))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok21679 : (runProg 6 (evenMask 217) (s21679,get4 s21679 0) p21679).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1.H3 := by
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
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
  have Z30 := (m.upC 0 1 [4, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z332 := (m.upC 6 1 [7, 2, 22] (by decide))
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
  have Z353 := (m.sepC 7 (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z479 := (m.upC 9 0 [1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z532 := (m.upC 10 0 [2, 26, 42] (by decide))
  have Z542 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z545 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z551 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1099 := (m.upC 21 0 [20, 23, 53] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1108 := (m.upC 21 0 [23, 17, 53] (by decide))
  have Z1111 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1188 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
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
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1612 := (m.upC 30 1 [28, 22, 14] (by decide))
  have Z1613 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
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
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3534 := (m.bitC 21 5 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4066 := (m.poolC true [11, 22] [16] 1 0 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4198 := (m.poolC true [14, 22] [16] 1 0 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4502 := (m.poolC true [26, 59] [16] 1 0 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4972 := (m.poolC true [11, 22, 38] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5391 := (m.poolC true [19, 37, 41] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5524 := (m.poolC true [22, 26, 37] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6221 := (m.poolC false [9, 54] [40] 0 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6697 := (m.poolC false [53, 63] [40] 0 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6709 := (m.poolC false [57, 63] [40] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [18, 30, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h16 h56 h60 h78 h92 h94 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u30 := (R u94 Z1519 94)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s21679 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z4742,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨Z995,Z5575,Z995,Z995⟩,(R u43 Z1792 43),(R u56 Z2845 56)⟩,⟨⟨Z188,Z4964,Z188,Z188⟩,⟨Z1184,(R (R Z5825 u60 60) u124 124),Z1184,Z1184⟩,Z2049,Z3235⟩,⟨⟨(R u16 Z364 16),(R Z5140 u78 78),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1360,Z6974,Z1360,Z1360⟩,(R u45 Z2299 45),Z3578⟩,⟨⟨(R u45 Z634 45),Z5407,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1581,Z7663,Z1581,Z1581⟩,(R u113 Z2550 113),Z3868⟩⟩,⟨⟨⟨(R u65 Z34 65),Z4782,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R u92 Z1029 92),(R (R Z5629 u60 60) u124 124),(R u92 Z1029 92),(R u92 Z1029 92)⟩,Z1870,Z2956⟩,⟨⟨(R u65 Z239 65),Z5013,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u56 Z1208 56),Z6118,(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u45 (R u43 Z2103 43) 45),Z3294⟩,⟨⟨(R Z400 u80 80),Z5214,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u92 Z1444 92),Z7215,(R u92 Z1444 92),(R u92 Z1444 92)⟩,(R u109 Z2326 109),Z3652⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R (R Z5461 u60 60) u124 124),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1606,Z7835,Z1606,Z1606⟩,(R u113 Z2614 113),(R Z3980 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4824,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1095,Z5687,Z1095,Z1095⟩,Z1956,(R u43 Z3018 43)⟩,⟨⟨(R Z295 u78 78),Z5046,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1241,Z6705,Z1241,Z1241⟩,Z2206,Z3436⟩,⟨⟨Z488,(R (R Z5265 u60 60) u124 124),Z488,Z488⟩,⟨(R Z1489 u30 30),Z7281,(R Z1489 u30 30),(R Z1489 u30 30)⟩,(R u45 (R u43 Z2393 43) 45),Z3688⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R (R Z5506 u60 60) u124 124),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,(R u16 Z1633 16),(R u113 Z2720 113),(R (R (R Z4180 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z161,(R (R Z4902 u60 60) u124 124),Z161,Z161⟩,⟨(R u94 Z1139 94),Z5755,(R u94 Z1139 94),(R u94 Z1139 94)⟩,Z1996,Z3158⟩,⟨⟨Z336,(R Z5096 u78 78),Z336,Z336⟩,⟨Z1315,Z6875,Z1315,Z1315⟩,(R u107 Z2234 107),Z3495⟩,⟨⟨(R u107 Z542 107),(R (R Z5324 u60 60) u124 124),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u94 Z1563 94),Z7480,(R u94 Z1563 94),(R u94 Z1563 94)⟩,(R u113 Z2511 113),Z3739⟩,⟨⟨Z933,(R (R Z5539 u60 60) u124 124),Z933,Z933⟩,(R u113 (R u65 Z1723 65) 113),(R u56 Z2795 56),(R (R Z4580 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R Z4751 u78 78),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1002,Z5586,Z1002,Z1002⟩,Z1833,(R u56 Z2853 56)⟩,⟨⟨Z193,Z4973,Z193,Z193⟩,⟨Z1192,Z5842,Z1192,Z1192⟩,Z2056,Z3246⟩,⟨⟨(R u16 Z368 16),(R Z5151 u78 78),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R Z1382 u28 28),Z6980,(R Z1382 u28 28),(R Z1382 u28 28)⟩,(R u45 Z2309 45),Z3593⟩,⟨⟨(R u109 Z663 109),Z5431,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1585,Z7675,Z1585,Z1585⟩,(R u113 Z2554 113),Z3876⟩⟩,⟨⟨⟨(R u1 Z40 1),(R (R Z4796 u60 60) u124 124),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R u92 Z1033 92),(R (R Z5640 u60 60) u124 124),(R u92 Z1033 92),(R u92 Z1033 92)⟩,Z1884,Z2971⟩,⟨⟨Z262,Z5019,Z262,Z262⟩,⟨(R u56 Z1214 56),Z6350,(R u56 Z1214 56),(R u56 Z1214 56)⟩,(R u109 (R u107 Z2139 107) 109),Z3322⟩,⟨⟨(R u1 Z414 1),Z5221,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1451 92),Z7236,(R u92 Z1451 92),(R u92 Z1451 92)⟩,(R u45 Z2334 45),Z3658⟩,⟨⟨(R u16 Z779 16),Z5473,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1611,Z7845,Z1611,Z1611⟩,(R u56 Z2634 56),(R (R Z4040 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4837,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1101,(R (R Z5706 u60 60) u124 124),Z1101,Z1101⟩,Z1966,(R u107 Z3042 107)⟩,⟨⟨Z300,(R Z5063 u78 78),Z300,Z300⟩,⟨(R Z1252 u120 120),Z6759,(R Z1252 u120 120),(R Z1252 u120 120)⟩,(R u43 Z2214 43),Z3452⟩,⟨⟨Z501,Z5270,Z501,Z501⟩,⟨(R u94 Z1494 94),Z7291,(R u94 Z1494 94),(R u94 Z1494 94)⟩,(R u112 Z2478 112),Z3712⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z5510,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,(R u94 Z1653 94),(R u56 Z2748 56),(R (R Z4244 u60 60) u124 124)⟩⟩,⟨⟨⟨Z167,(R Z4911 u78 78),Z167,Z167⟩,⟨Z1150,(R (R Z5771 u60 60) u124 124),Z1150,Z1150⟩,Z2020,(R Z3182 u30 30)⟩,⟨⟨Z344,(R Z5104 u78 78),Z344,Z344⟩,⟨(R (R Z1329 u28 28) u30 30),Z6912,(R (R Z1329 u28 28) u30 30),(R (R Z1329 u28 28) u30 30)⟩,(R (R u107 Z2241 107) u111 111),Z3521⟩,⟨⟨(R u107 Z551 107),(R (R Z5360 u60 60) u124 124),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u94 (R Z1569 u78 78) 94),Z7508,(R u94 (R Z1569 u78 78) 94),(R u94 (R Z1569 u78 78) 94)⟩,(R u113 Z2516 113),Z3769⟩,⟨⟨Z959,(R (R Z5548 u60 60) u124 124),Z959,Z959⟩,Z1746,Z2807,(R (R Z4662 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4758 u78 78),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R u92 Z1020 92),Z5596,(R u92 Z1020 92),(R u92 Z1020 92)⟩,Z1849,(R u56 Z2861 56)⟩,⟨⟨(R u1 Z206 1),(R (R Z4988 u60 60) u124 124),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1198,(R (R Z5861 u60 60) u124 124),Z1198,Z1198⟩,(R u56 Z2068 56),(R Z3262 u111 111)⟩,⟨⟨Z383,(R (R (R Z5169 u60 60) u78 78) u124 124),Z383,Z383⟩,⟨(R u92 Z1388 92),Z7031,(R u92 Z1388 92),(R u92 Z1388 92)⟩,(R u109 Z2314 109),Z3615⟩,⟨⟨(R u16 Z682 16),Z5443,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1590,Z7805,Z1590,Z1590⟩,(R u113 Z2558 113),Z3880⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4805,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1044,(R (R Z5651 u60 60) u124 124),Z1044,Z1044⟩,Z1888,(R Z2993 u124 124)⟩,⟨⟨Z268,Z5027,Z268,Z268⟩,⟨(R u56 Z1220 56),Z6422,(R u56 Z1220 56),(R u56 Z1220 56)⟩,Z2175,Z3339⟩,⟨⟨Z469,Z5245,Z469,Z469⟩,⟨(R (R u92 Z1462 92) u124 124),Z7247,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,(R u45 Z2338 45),Z3675⟩,⟨⟨(R u16 Z785 16),(R (R Z5485 u60 60) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,Z1615,(R Z2677 u120 120),Z4074⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4860,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1108,(R (R Z5729 u60 60) u124 124),Z1108,Z1108⟩,Z1981,(R u45 Z3108 45)⟩,⟨⟨Z318,(R Z5067 u78 78),Z318,Z318⟩,⟨Z1278,Z6790,Z1278,Z1278⟩,(R u43 Z2224 43),Z3458⟩,⟨⟨Z509,(R (R Z5282 u60 60) u124 124),Z509,Z509⟩,⟨(R u94 Z1547 94),Z7408,(R u94 Z1547 94),(R u94 Z1547 94)⟩,(R u112 (R (R Z2485 u80 80) u111 111) 112),Z3718⟩,⟨⟨Z905,Z5522,Z905,Z905⟩,(R u94 (R u92 Z1662 92) 94),(R Z2781 u120 120),(R (R Z4358 u60 60) u124 124)⟩⟩,⟨⟨⟨Z178,Z4922,Z178,Z178⟩,⟨Z1165,(R (R Z5793 u60 60) u124 124),Z1165,Z1165⟩,Z2035,(R u94 Z3197 94)⟩,⟨⟨Z349,(R (R (R Z5112 u60 60) u78 78) u124 124),Z349,Z349⟩,⟨(R u92 Z1337 92),Z6934,(R u92 Z1337 92),(R u92 Z1337 92)⟩,(R u43 Z2251 43),Z3543⟩,⟨⟨(R u16 Z576 16),(R (R Z5379 u60 60) u124 124),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1573,Z7545,Z1573,Z1573⟩,Z2522,Z3827⟩,⟨⟨Z983,(R (R Z5563 u60 60) u124 124),Z983,Z983⟩,Z1775,(R Z2834 u120 120),Z4691⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4769,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨(R u92 Z1024 92),Z5611,(R u92 Z1024 92),(R u92 Z1024 92)⟩,Z1858,(R u49 Z2902 49)⟩,⟨⟨(R u65 Z225 65),Z5002,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1203,Z6050,Z1203,Z1203⟩,(R u112 Z2084 112),Z3268⟩,⟨⟨Z391,(R (R (R Z5190 u60 60) u78 78) u124 124),Z391,Z391⟩,⟨Z1404,Z7189,Z1404,Z1404⟩,(R u109 Z2322 109),Z3619⟩,⟨⟨Z750,Z5452,Z750,Z750⟩,⟨Z1602,Z7819,Z1602,Z1602⟩,(R u49 Z2588 49),Z3884⟩⟩,⟨⟨⟨(R u65 Z65 65),Z4812,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1089,Z5662,Z1089,Z1089⟩,Z1913,Z2997⟩,⟨⟨Z285,(R (R Z5039 u60 60) u124 124),Z285,Z285⟩,⟨Z1230,Z6438,Z1230,Z1230⟩,Z2180,Z3418⟩,⟨⟨Z478,(R (R Z5255 u60 60) u124 124),Z478,Z478⟩,⟨Z1477,Z7272,Z1477,Z1477⟩,(R u112 (R u109 Z2358 109) 112),Z3682⟩,⟨⟨(R u16 Z794 16),Z5492,(R u16 Z794 16),(R u16 Z794 16)⟩,Z1620,(R u49 Z2693 49),(R (R Z4111 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z130 65),(R (R Z4886 u60 60) u124 124),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u94 Z1132 94),Z5741,(R u94 Z1132 94),(R u94 Z1132 94)⟩,Z1990,(R u109 Z3134 109)⟩,⟨⟨Z331,(R Z5090 u78 78),Z331,Z331⟩,⟨Z1302,Z6821,Z1302,Z1302⟩,(R u107 Z2229 107),Z3465⟩,⟨⟨(R u43 Z522 43),(R (R Z5300 u60 60) u124 124),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u94 Z1554 94),Z7426,(R u94 Z1554 94),(R u94 Z1554 94)⟩,(R u113 Z2507 113),Z3724⟩,⟨⟨Z920,Z5533,Z920,Z920⟩,(R u49 (R u1 Z1688 1) 49),(R Z2786 u120 120),(R (R Z4504 u60 60) u124 124)⟩⟩,⟨⟨⟨Z184,Z4935,Z184,Z184⟩,⟨Z1179,Z5806,Z1179,Z1179⟩,(R Z2044 u111 111),Z3205⟩,⟨⟨Z356,(R Z5126 u78 78),Z356,Z356⟩,⟨(R u92 Z1347 92),Z6959,(R u92 Z1347 92),(R u92 Z1347 92)⟩,(R u112 (R u107 Z2273 107) 112),Z3569⟩,⟨⟨(R Z613 u80 80),(R (R Z5394 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1577,Z7570,Z1577,Z1577⟩,(R u49 Z2530 49),Z3831⟩,⟨⟨Z989,(R (R Z5569 u60 60) u124 124),Z989,Z989⟩,Z1781,(R Z2838 u120 120),(R (R Z4728 u60 60) u124 124)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z4743,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨Z996,Z5576,Z996,Z996⟩,(R u107 Z1815 107),(R u56 Z2847 56)⟩,⟨⟨Z189,Z4967,Z189,Z189⟩,⟨Z1187,(R (R Z5835 u60 60) u124 124),Z1187,Z1187⟩,Z2050,Z3236⟩,⟨⟨Z365,(R (R (R Z5145 u60 60) u78 78) u124 124),Z365,Z365⟩,⟨Z1374,Z6976,Z1374,Z1374⟩,(R u45 Z2300 45),Z3579⟩,⟨⟨(R u109 Z657 109),(R (R Z5415 u60 60) u124 124),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1582,Z7669,Z1582,Z1582⟩,(R u113 Z2551 113),Z3873⟩⟩,⟨⟨⟨(R u1 Z36 1),Z4788,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨(R u92 Z1030 92),Z5630,(R u92 Z1030 92),(R u92 Z1030 92)⟩,Z1876,Z2963⟩,⟨⟨Z244,Z5014,Z244,Z244⟩,⟨Z1209,Z6182,Z1209,Z1209⟩,(R u45 (R u43 Z2114 43) 45),(R u112 Z3300 112)⟩,⟨⟨(R Z401 u80 80),Z5215,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u92 Z1445 92),Z7223,(R u92 Z1445 92),(R u92 Z1445 92)⟩,(R u109 Z2327 109),Z3653⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z5462,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1607,Z7837,Z1607,Z1607⟩,(R u113 Z2616 113),Z3986⟩⟩,⟨⟨⟨(R u65 Z70 65),Z4830,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1096,(R (R Z5690 u60 60) u124 124),Z1096,Z1096⟩,Z1962,(R u43 Z3019 43)⟩,⟨⟨(R Z297 u78 78),(R (R Z5054 u60 60) u124 124),(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1244,Z6709,Z1244,Z1244⟩,(R u43 Z2211 43),Z3437⟩,⟨⟨Z489,Z5267,Z489,Z489⟩,⟨(R Z1490 u30 30),Z7283,(R Z1490 u30 30),(R Z1490 u30 30)⟩,(R u45 (R u43 Z2394 43) 45),Z3707⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R (R Z5507 u60 60) u124 124),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1634,(R u113 Z2726 113),Z4198⟩⟩,⟨⟨⟨Z162,(R Z4904 u78 78),Z162,Z162⟩,⟨Z1140,(R (R Z5758 u60 60) u124 124),Z1140,Z1140⟩,Z2000,Z3169⟩,⟨⟨Z340,(R (R (R Z5099 u60 60) u78 78) u124 124),Z340,Z340⟩,⟨Z1316,Z6897,Z1316,Z1316⟩,(R u107 Z2238 107),Z3498⟩,⟨⟨(R u107 Z545 107),(R (R Z5337 u60 60) u124 124),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u94 (R Z1566 u78 78) 94),Z7496,(R u94 (R Z1566 u78 78) 94),(R u94 (R Z1566 u78 78) 94)⟩,(R u113 Z2512 113),Z3741⟩,⟨⟨Z934,Z5540,Z934,Z934⟩,Z1731,(R u56 Z2796 56),(R (R Z4610 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R Z4753 u78 78),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1005,Z5587,Z1005,Z1005⟩,Z1837,(R u56 Z2855 56)⟩,⟨⟨Z194,(R (R Z4976 u60 60) u124 124),Z194,Z194⟩,⟨Z1193,(R (R Z5850 u60 60) u124 124),Z1193,Z1193⟩,(R u56 Z2059 56),(R Z3258 u111 111)⟩,⟨⟨(R u16 Z370 16),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R Z1383 u28 28),Z7012,(R Z1383 u28 28),(R Z1383 u28 28)⟩,(R u45 Z2310 45),Z3595⟩,⟨⟨(R u109 Z664 109),Z5435,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1586,Z7678,Z1586,Z1586⟩,(R u113 Z2555 113),Z3877⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4798,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨(R u92 Z1035 92),Z5641,(R u92 Z1035 92),(R u92 Z1035 92)⟩,Z1885,Z2989⟩,⟨⟨Z263,Z5020,Z263,Z263⟩,⟨(R u56 Z1216 56),Z6402,(R u56 Z1216 56),(R u56 Z1216 56)⟩,(R u109 (R u107 Z2140 107) 109),Z3325⟩,⟨⟨(R u65 Z440 65),(R (R Z5232 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1453 92),Z7237,(R u92 Z1453 92),(R u92 Z1453 92)⟩,(R u45 Z2335 45),Z3668⟩,⟨⟨(R u16 Z780 16),Z5475,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1612,Z7851,Z1612,Z1612⟩,(R u56 Z2647 56),(R Z4052 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z4846 u60 60) u124 124),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1102,(R (R Z5714 u60 60) u124 124),Z1102,Z1102⟩,Z1967,(R u107 Z3044 107)⟩,⟨⟨Z309,(R Z5064 u78 78),Z309,Z309⟩,⟨(R Z1253 u120 120),Z6779,(R Z1253 u120 120),(R Z1253 u120 120)⟩,(R u43 Z2216 43),Z3454⟩,⟨⟨(R Z506 u78 78),(R (R Z5274 u60 60) u124 124),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R u94 Z1500 94),Z7292,(R u94 Z1500 94),(R u94 Z1500 94)⟩,(R u112 (R Z2482 u111 111) 112),Z3713⟩,⟨⟨Z883,Z5513,Z883,Z883⟩,(R u92 Z1656 92),(R u56 Z2749 56),Z4262⟩⟩,⟨⟨⟨Z172,(R Z4913 u78 78),Z172,Z172⟩,⟨Z1154,(R (R Z5776 u60 60) u124 124),Z1154,Z1154⟩,Z2021,(R Z3183 u30 30)⟩,⟨⟨Z346,(R Z5105 u78 78),Z346,Z346⟩,⟨(R (R Z1330 u28 28) u30 30),Z6915,(R (R Z1330 u28 28) u30 30),(R (R Z1330 u28 28) u30 30)⟩,Z2242,Z3524⟩,⟨⟨(R u107 Z556 107),(R (R Z5370 u60 60) u124 124),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u94 (R Z1570 u78 78) 94),Z7509,(R u94 (R Z1570 u78 78) 94),(R u94 (R Z1570 u78 78) 94)⟩,(R u113 Z2517 113),Z3773⟩,⟨⟨Z960,(R (R Z5556 u60 60) u124 124),Z960,Z960⟩,Z1754,Z2828,(R (R Z4664 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R (R (R Z4765 u60 60) u78 78) u124 124),(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1021,Z5601,Z1021,Z1021⟩,Z1850,(R u56 Z2864 56)⟩,⟨⟨(R u1 Z207 1),Z4992,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨Z1199,Z5862,Z1199,Z1199⟩,(R u112 Z2077 112),(R Z3263 u111 111)⟩,⟨⟨Z385,(R Z5170 u78 78),Z385,Z385⟩,⟨(R u92 Z1391 92),Z7032,(R u92 Z1391 92),(R u92 Z1391 92)⟩,(R u109 Z2315 109),Z3616⟩,⟨⟨(R Z696 u30 30),Z5446,(R Z696 u30 30),(R Z696 u30 30)⟩,⟨Z1591,Z7806,Z1591,Z1591⟩,Z2575,Z3881⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4806,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1065,Z5653,Z1065,Z1065⟩,Z1889,(R Z2994 u124 124)⟩,⟨⟨Z270,(R (R Z5033 u60 60) u124 124),Z270,Z270⟩,⟨(R u56 Z1221 56),Z6426,(R u56 Z1221 56),(R u56 Z1221 56)⟩,Z2176,Z3357⟩,⟨⟨Z471,Z5246,Z471,Z471⟩,⟨(R (R u92 Z1463 92) u124 124),Z7269,(R (R u92 Z1463 92) u124 124),(R (R u92 Z1463 92) u124 124)⟩,(R u45 Z2339 45),Z3677⟩,⟨⟨(R u16 Z788 16),Z5486,(R u16 Z788 16),(R u16 Z788 16)⟩,Z1616,(R (R Z2679 u120 120) u124 124),Z4098⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z4865 u60 60) u124 124),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1111,Z5732,Z1111,Z1111⟩,Z1982,(R u45 Z3115 45)⟩,⟨⟨Z320,(R (R (R Z5070 u60 60) u78 78) u124 124),Z320,Z320⟩,⟨Z1279,Z6794,Z1279,Z1279⟩,(R u43 Z2225 43),Z3460⟩,⟨⟨(R Z510 u78 78),(R (R Z5289 u60 60) u124 124),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R u94 Z1549 94),Z7411,(R u94 Z1549 94),(R u94 Z1549 94)⟩,(R u112 (R (R Z2486 u80 80) u111 111) 112),Z3719⟩,⟨⟨Z906,Z5524,Z906,Z906⟩,(R u94 (R u92 Z1664 92) 94),(R Z2782 u120 120),(R (R Z4460 u60 60) u124 124)⟩⟩,⟨⟨⟨Z179,Z4929,Z179,Z179⟩,⟨Z1167,Z5796,Z1167,Z1167⟩,Z2038,(R u94 Z3199 94)⟩,⟨⟨Z350,(R Z5113 u78 78),Z350,Z350⟩,⟨(R u94 (R u92 Z1344 92) 94),Z6938,(R u94 (R u92 Z1344 92) 94),(R u94 (R u92 Z1344 92) 94)⟩,(R u112 (R u107 Z2269 107) 112),Z3553⟩,⟨⟨(R Z589 u28 28),Z5384,(R Z589 u28 28),(R Z589 u28 28)⟩,⟨Z1574,Z7558,Z1574,Z1574⟩,(R u49 Z2524 49),Z3828⟩,⟨⟨Z984,Z5564,Z984,Z984⟩,Z1778,(R Z2835 u120 120),(R (R Z4722 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4771,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1025,(R (R Z5614 u60 60) u124 124),Z1025,Z1025⟩,Z1859,(R u113 Z2928 113)⟩,⟨⟨(R u65 Z232 65),Z5006,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1204,Z6054,Z1204,Z1204⟩,(R u112 Z2086 112),(R u56 Z3273 56)⟩,⟨⟨Z392,(R (R (R Z5191 u60 60) u78 78) u124 124),Z392,Z392⟩,⟨Z1412,Z7190,Z1412,Z1412⟩,(R u109 Z2323 109),Z3620⟩,⟨⟨Z764,Z5453,Z764,Z764⟩,⟨Z1603,Z7823,Z1603,Z1603⟩,(R u113 Z2602 113),Z3885⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4814,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1090,(R (R Z5669 u60 60) u124 124),Z1090,Z1090⟩,Z1939,(R Z2998 u124 124)⟩,⟨⟨Z286,Z5040,Z286,Z286⟩,⟨Z1233,Z6442,Z1233,Z1233⟩,Z2202,Z3432⟩,⟨⟨Z479,Z5257,Z479,Z479⟩,⟨Z1484,Z7276,Z1484,Z1484⟩,(R u109 Z2360 109),Z3683⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z5493,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1623,(R u113 Z2708 113),(R (R Z4112 u60 60) u124 124)⟩⟩,⟨⟨⟨Z139,Z4888,Z139,Z139⟩,⟨(R u94 Z1136 94),Z5742,(R u94 Z1136 94),(R u94 Z1136 94)⟩,Z1991,(R u109 Z3141 109)⟩,⟨⟨Z332,(R Z5091 u78 78),Z332,Z332⟩,⟨Z1304,Z6824,Z1304,Z1304⟩,(R u107 Z2230 107),Z3488⟩,⟨⟨(R u43 Z528 43),Z5302,(R u43 Z528 43),(R u43 Z528 43)⟩,⟨(R u94 Z1556 94),Z7429,(R u94 Z1556 94),(R u94 Z1556 94)⟩,(R u113 Z2508 113),Z3733⟩,⟨⟨Z930,Z5534,Z930,Z930⟩,(R u49 (R u1 Z1697 1) 49),Z2787,(R (R Z4542 u60 60) u124 124)⟩⟩,⟨⟨⟨Z185,(R (R Z4949 u60 60) u124 124),Z185,Z185⟩,⟨Z1180,(R (R Z5814 u60 60) u124 124),Z1180,Z1180⟩,(R Z2046 u111 111),Z3211⟩,⟨⟨(R u16 Z358 16),(R Z5131 u78 78),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R u92 Z1348 92),Z6963,(R u92 Z1348 92),(R u92 Z1348 92)⟩,(R u112 (R u107 Z2275 107) 112),Z3572⟩,⟨⟨Z618,Z5397,Z618,Z618⟩,⟨Z1578,Z7574,Z1578,Z1578⟩,(R u49 Z2531 49),Z3847⟩,⟨⟨Z990,Z5570,Z990,Z990⟩,Z1782,(R u56 Z2841 56),(R Z4733 u78 78)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R Z4748 u60 60) u124 124),(R u1 Z9 1),(R u1 Z9 1)⟩,⟨Z999,(R (R Z5584 u60 60) u124 124),Z999,Z999⟩,(R u107 Z1819 107),(R u56 Z2851 56)⟩,⟨⟨Z190,Z4968,Z190,Z190⟩,⟨Z1188,(R (R Z5836 u60 60) u124 124),Z1188,Z1188⟩,(R u56 Z2052 56),Z3237⟩,⟨⟨Z366,(R Z5148 u78 78),Z366,Z366⟩,⟨Z1375,Z6978,Z1375,Z1375⟩,(R u45 Z2306 45),Z3589⟩,⟨⟨(R u109 Z659 109),(R (R Z5416 u60 60) u124 124),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1583,Z7672,Z1583,Z1583⟩,(R u113 Z2552 113),Z3874⟩⟩,⟨⟨⟨(R u1 Z38 1),Z4789,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1031,(R (R Z5635 u60 60) u124 124),Z1031,Z1031⟩,Z1879,Z2965⟩,⟨⟨Z247,Z5015,Z247,Z247⟩,⟨(R u56 Z1210 56),Z6221,(R u56 Z1210 56),(R u56 Z1210 56)⟩,(R u45 (R u43 Z2115 43) 45),(R u112 Z3306 112)⟩,⟨⟨(R Z404 u80 80),(R (R Z5219 u60 60) u124 124),(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u92 Z1447 92),Z7225,(R u92 Z1447 92),(R u92 Z1447 92)⟩,(R (R u109 Z2328 109) u111 111),Z3654⟩,⟨⟨(R Z776 u111 111),Z5463,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1608,Z7838,Z1608,Z1608⟩,(R u113 Z2617 113),Z3988⟩⟩,⟨⟨⟨(R u65 Z71 65),(R (R Z4835 u60 60) u124 124),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1098,(R (R Z5695 u60 60) u124 124),Z1098,Z1098⟩,Z1964,(R u107 Z3037 107)⟩,⟨⟨(R Z298 u78 78),(R (R Z5055 u60 60) u124 124),(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1249 u120 120),Z6714,(R Z1249 u120 120),(R Z1249 u120 120)⟩,(R u43 Z2212 43),Z3439⟩,⟨⟨Z499,Z5268,Z499,Z499⟩,⟨Z1492,Z7285,Z1492,Z1492⟩,(R u45 (R u43 Z2395 43) 45),Z3708⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z5508,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,(R (R Z1647 u28 28) u30 30),Z2734,Z4202⟩⟩,⟨⟨⟨Z164,(R Z4906 u78 78),Z164,Z164⟩,⟨Z1144,(R (R Z5765 u60 60) u124 124),Z1144,Z1144⟩,Z2017,(R Z3180 u30 30)⟩,⟨⟨Z341,(R Z5100 u78 78),Z341,Z341⟩,⟨Z1317,Z6905,Z1317,Z1317⟩,(R u107 Z2239 107),Z3500⟩,⟨⟨(R u107 Z547 107),(R (R Z5349 u60 60) u124 124),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u94 Z1567 94),Z7504,(R u94 Z1567 94),(R u94 Z1567 94)⟩,(R u113 Z2513 113),Z3756⟩,⟨⟨Z936,Z5541,Z936,Z936⟩,Z1742,(R u56 Z2797 56),(R (R Z4612 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z4754 u78 78),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1008,Z5591,Z1008,Z1008⟩,Z1841,(R u56 Z2858 56)⟩,⟨⟨(R u1 Z195 1),Z4977,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1194,(R (R Z5851 u60 60) u124 124),Z1194,Z1194⟩,(R u56 Z2061 56),(R Z3260 u111 111)⟩,⟨⟨Z372,(R (R (R Z5162 u60 60) u78 78) u124 124),Z372,Z372⟩,⟨(R Z1385 u28 28),Z7023,(R Z1385 u28 28),(R Z1385 u28 28)⟩,(R u45 Z2311 45),Z3596⟩,⟨⟨(R u16 Z673 16),(R (R Z5440 u60 60) u124 124),(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1587,Z7683,Z1587,Z1587⟩,(R u113 Z2556 113),Z3878⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4801,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1038,Z5642,Z1038,Z1038⟩,Z1886,Z2991⟩,⟨⟨Z265,Z5023,Z265,Z265⟩,⟨(R u56 Z1217 56),Z6406,(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u109 (R u107 Z2141 107) 109),Z3326⟩,⟨⟨Z455,Z5237,Z455,Z455⟩,⟨(R u92 Z1456 92),Z7240,(R u92 Z1456 92),(R u92 Z1456 92)⟩,(R u45 Z2336 45),Z3671⟩,⟨⟨(R u16 Z782 16),(R (R Z5478 u60 60) u124 124),(R u16 Z782 16),(R u16 Z782 16)⟩,Z1613,(R (R Z2675 u120 120) u124 124),Z4066⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4851,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1105,Z5719,Z1105,Z1105⟩,Z1968,(R Z3047 u124 124)⟩,⟨⟨Z310,(R Z5065 u78 78),Z310,Z310⟩,⟨Z1254,Z6781,Z1254,Z1254⟩,(R u43 Z2217 43),Z3455⟩,⟨⟨(R Z507 u78 78),Z5275,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1518,Z7399,Z1518,Z1518⟩,(R u112 (R (R Z2483 u80 80) u111 111) 112),Z3715⟩,⟨⟨Z894,(R (R Z5518 u60 60) u124 124),Z894,Z894⟩,(R u92 Z1658 92),(R u56 Z2750 56),(R (R Z4302 u60 60) u124 124)⟩⟩,⟨⟨⟨Z173,(R Z4915 u78 78),Z173,Z173⟩,⟨Z1155,(R (R Z5786 u60 60) u124 124),Z1155,Z1155⟩,Z2026,(R Z3184 u30 30)⟩,⟨⟨Z347,(R Z5107 u78 78),Z347,Z347⟩,⟨(R (R Z1333 u28 28) u30 30),Z6916,(R (R Z1333 u28 28) u30 30),(R (R Z1333 u28 28) u30 30)⟩,(R u43 Z2244 43),Z3534⟩,⟨⟨(R u107 Z557 107),Z5372,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨(R u94 (R Z1571 u78 78) 94),Z7541,(R u94 (R Z1571 u78 78) 94),(R u94 (R Z1571 u78 78) 94)⟩,(R u113 Z2518 113),Z3823⟩,⟨⟨Z968,Z5557,Z968,Z968⟩,Z1755,Z2831,(R (R Z4684 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z4766 u78 78),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1022,(R (R Z5605 u60 60) u124 124),Z1022,Z1022⟩,Z1853,(R u56 Z2865 56)⟩,⟨⟨(R u1 Z213 1),Z4996,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1201,(R (R Z5872 u60 60) u124 124),Z1201,Z1201⟩,(R u112 Z2080 112),Z3264⟩,⟨⟨Z386,(R (R (R Z5175 u60 60) u78 78) u124 124),Z386,Z386⟩,⟨(R u92 Z1393 92),Z7033,(R u92 Z1393 92),(R u92 Z1393 92)⟩,(R u109 Z2316 109),Z3617⟩,⟨⟨Z724,Z5448,Z724,Z724⟩,⟨Z1599,Z7808,Z1599,Z1599⟩,(R u49 Z2576 49),Z3882⟩⟩,⟨⟨⟨(R u65 Z63 65),(R (R Z4810 u60 60) u124 124),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1070,Z5657,Z1070,Z1070⟩,Z1890,(R Z2995 u124 124)⟩,⟨⟨Z273,Z5034,Z273,Z273⟩,⟨Z1228,Z6430,Z1228,Z1228⟩,Z2177,Z3378⟩,⟨⟨Z472,Z5247,Z472,Z472⟩,⟨(R (R u92 Z1464 92) u124 124),Z7270,(R (R u92 Z1464 92) u124 124),(R (R u92 Z1464 92) u124 124)⟩,(R u112 (R u109 Z2356 109) 112),Z3679⟩,⟨⟨(R u16 Z789 16),Z5487,(R u16 Z789 16),(R u16 Z789 16)⟩,Z1617,(R (R Z2680 u120 120) u124 124),(R (R Z4109 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z127 65),(R (R Z4873 u60 60) u124 124),(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1114,(R (R Z5735 u60 60) u124 124),Z1114,Z1114⟩,Z1985,(R u45 Z3121 45)⟩,⟨⟨Z328,(R Z5080 u78 78),Z328,Z328⟩,⟨Z1286,Z6801,Z1286,Z1286⟩,(R u107 Z2226 107),Z3462⟩,⟨⟨(R Z511 u78 78),Z5290,(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R u94 Z1550 94),Z7415,(R u94 Z1550 94),(R u94 Z1550 94)⟩,(R u49 Z2505 49),Z3721⟩,⟨⟨Z907,(R (R Z5529 u60 60) u124 124),Z907,Z907⟩,(R u94 Z1666 94),(R Z2783 u120 120),Z4490⟩⟩,⟨⟨⟨Z180,Z4931,Z180,Z180⟩,⟨Z1170,(R (R Z5799 u60 60) u124 124),Z1170,Z1170⟩,Z2041,(R u94 Z3200 94)⟩,⟨⟨Z351,(R Z5114 u78 78),Z351,Z351⟩,⟨(R u94 (R u92 Z1345 92) 94),Z6942,(R u94 (R u92 Z1345 92) 94),(R u94 (R u92 Z1345 92) 94)⟩,(R u107 Z2270 107),Z3563⟩,⟨⟨(R u92 Z594 92),(R (R Z5387 u60 60) u124 124),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1575,Z7560,Z1575,Z1575⟩,(R u49 Z2526 49),Z3829⟩,⟨⟨Z985,Z5565,Z985,Z985⟩,Z1779,(R Z2836 u120 120),(R (R Z4724 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4776,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R u92 Z1026 92),(R (R Z5622 u60 60) u124 124),(R u92 Z1026 92),(R u92 Z1026 92)⟩,Z1862,Z2942⟩,⟨⟨(R u65 Z233 65),(R (R Z5009 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u56 Z1205 56),Z6086,(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u112 Z2090 112),(R u56 Z3279 56)⟩,⟨⟨Z395,Z5198,Z395,Z395⟩,⟨(R u92 Z1440 92),Z7198,(R u92 Z1440 92),(R u92 Z1440 92)⟩,(R u109 Z2324 109),Z3632⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z5456,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1604,Z7827,Z1604,Z1604⟩,(R u113 Z2605 113),Z3886⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4815,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1091,(R (R Z5677 u60 60) u124 124),Z1091,Z1091⟩,Z1943,Z2999⟩,⟨⟨Z289,(R (R Z5044 u60 60) u124 124),Z289,Z289⟩,⟨Z1235,Z6446,Z1235,Z1235⟩,Z2203,Z3433⟩,⟨⟨Z484,Z5258,Z484,Z484⟩,⟨(R Z1487 u30 30),Z7277,(R Z1487 u30 30),(R Z1487 u30 30)⟩,(R u109 Z2361 109),Z3684⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R Z5496 u60 60) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1624,(R u113 Z2718 113),(R Z4128 u78 78)⟩⟩,⟨⟨⟨Z141,(R (R Z4891 u60 60) u124 124),Z141,Z141⟩,⟨Z1137,(R (R Z5750 u60 60) u124 124),Z1137,Z1137⟩,Z1993,(R u109 Z3143 109)⟩,⟨⟨Z334,(R Z5094 u78 78),Z334,Z334⟩,⟨Z1305,Z6859,Z1305,Z1305⟩,(R u107 Z2232 107),Z3489⟩,⟨⟨(R u43 Z531 43),(R (R Z5310 u60 60) u124 124),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u94 Z1558 94),Z7430,(R u94 Z1558 94),(R u94 Z1558 94)⟩,(R u113 Z2509 113),Z3735⟩,⟨⟨Z931,Z5535,Z931,Z931⟩,(R u113 (R u65 Z1714 65) 113),(R u56 Z2790 56),(R (R Z4544 u60 60) u124 124)⟩⟩,⟨⟨⟨Z186,Z4955,Z186,Z186⟩,⟨Z1181,(R (R Z5815 u60 60) u124 124),Z1181,Z1181⟩,(R Z2047 u111 111),Z3232⟩,⟨⟨Z359,(R (R (R Z5135 u60 60) u78 78) u124 124),Z359,Z359⟩,⟨(R u94 Z1352 94),Z6967,(R u94 Z1352 94),(R u94 Z1352 94)⟩,(R u107 Z2277 107),Z3574⟩,⟨⟨(R u45 Z622 45),(R (R Z5400 u60 60) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1579,Z7608,Z1579,Z1579⟩,(R u49 Z2532 49),Z3861⟩,⟨⟨Z992,Z5571,Z992,Z992⟩,Z1784,(R u56 Z2843 56),Z4736⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z4749,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1001,(R (R Z5585 u60 60) u124 124),Z1001,Z1001⟩,(R u107 Z1828 107),(R u56 Z2852 56)⟩,⟨⟨Z192,Z4972,Z192,Z192⟩,⟨Z1190,(R (R Z5840 u60 60) u124 124),Z1190,Z1190⟩,(R u56 Z2055 56),Z3239⟩,⟨⟨(R u16 Z367 16),(R Z5150 u78 78),(R u16 Z367 16),(R u16 Z367 16)⟩,⟨(R Z1381 u28 28),Z6979,(R Z1381 u28 28),(R Z1381 u28 28)⟩,(R u45 Z2307 45),Z3591⟩,⟨⟨(R u109 Z660 109),(R (R Z5428 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1584,Z7674,Z1584,Z1584⟩,(R u113 Z2553 113),Z3875⟩⟩,⟨⟨⟨(R u1 Z39 1),Z4790,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u92 Z1032 92),Z5636,(R u92 Z1032 92),(R u92 Z1032 92)⟩,Z1882,Z2966⟩,⟨⟨Z261,(R (R Z5018 u60 60) u124 124),Z261,Z261⟩,⟨(R u56 Z1211 56),Z6298,(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R u109 (R u107 Z2129 107) 109),(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R Z405 u80 80),Z5220,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u92 Z1450 92),Z7234,(R u92 Z1450 92),(R u92 Z1450 92)⟩,Z2329,Z3656⟩,⟨⟨(R u16 Z778 16),(R (R Z5470 u60 60) u124 124),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1610,Z7844,Z1610,Z1610⟩,Z2628,(R (R Z4038 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u1 Z89 1),Z4836,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1099,(R (R Z5705 u60 60) u124 124),Z1099,Z1099⟩,Z1965,(R u107 Z3041 107)⟩,⟨⟨(R Z299 u78 78),(R Z5058 u78 78),(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R Z1251 u120 120),Z6727,(R Z1251 u120 120),(R Z1251 u120 120)⟩,(R u43 Z2213 43),Z3451⟩,⟨⟨Z500,Z5269,Z500,Z500⟩,⟨(R u94 Z1493 94),Z7288,(R u94 Z1493 94),(R u94 Z1493 94)⟩,(R u112 Z2475 112),Z3710⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z5509,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,(R u94 (R u92 Z1652 92) 94),(R u56 Z2746 56),(R (R Z4242 u60 60) u124 124)⟩⟩,⟨⟨⟨Z166,(R Z4907 u78 78),Z166,Z166⟩,⟨Z1148,Z5766,Z1148,Z1148⟩,Z2018,(R Z3181 u30 30)⟩,⟨⟨Z343,(R Z5101 u78 78),Z343,Z343⟩,⟨Z1327,Z6910,Z1327,Z1327⟩,(R u107 Z2240 107),Z3501⟩,⟨⟨(R u107 Z548 107),Z5351,(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u94 (R Z1568 u78 78) 94),Z7507,(R u94 (R Z1568 u78 78) 94),(R u94 (R Z1568 u78 78) 94)⟩,(R u113 Z2515 113),Z3763⟩,⟨⟨Z941,Z5544,Z941,Z941⟩,Z1743,Z2804,(R (R Z4640 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4757 u78 78),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R u92 Z1017 92),(R (R Z5595 u60 60) u124 124),(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1844,(R u56 Z2859 56)⟩,⟨⟨(R u1 Z201 1),Z4981,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨Z1195,(R (R Z5860 u60 60) u124 124),Z1195,Z1195⟩,(R u56 Z2065 56),(R Z3261 u111 111)⟩,⟨⟨Z380,(R Z5166 u78 78),Z380,Z380⟩,⟨(R u92 Z1387 92),Z7027,(R u92 Z1387 92),(R u92 Z1387 92)⟩,(R u45 Z2312 45),Z3614⟩,⟨⟨Z676,Z5441,Z676,Z676⟩,⟨Z1588,Z7684,Z1588,Z1588⟩,(R u113 Z2557 113),Z3879⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4802,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1042,(R (R Z5650 u60 60) u124 124),Z1042,Z1042⟩,Z1887,Z2992⟩,⟨⟨Z267,(R (R Z5026 u60 60) u124 124),Z267,Z267⟩,⟨(R u56 Z1219 56),Z6418,(R u56 Z1219 56),(R u56 Z1219 56)⟩,Z2155,Z3337⟩,⟨⟨Z459,(R (R Z5244 u60 60) u124 124),Z459,Z459⟩,⟨(R (R u92 Z1461 92) u124 124),Z7246,(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,(R u45 Z2337 45),Z3672⟩,⟨⟨(R u16 Z783 16),Z5481,(R u16 Z783 16),(R u16 Z783 16)⟩,Z1614,(R (R Z2676 u120 120) u124 124),Z4070⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z4856 u60 60) u124 124),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1107,(R (R Z5722 u60 60) u124 124),Z1107,Z1107⟩,Z1969,Z3105⟩,⟨⟨Z315,(R Z5066 u78 78),Z315,Z315⟩,⟨Z1255,Z6788,Z1255,Z1255⟩,(R u43 Z2222 43),Z3456⟩,⟨⟨(R Z508 u78 78),Z5276,(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R u94 Z1546 94),Z7406,(R u94 Z1546 94),(R u94 Z1546 94)⟩,(R u112 (R (R Z2484 u80 80) u111 111) 112),Z3716⟩,⟨⟨Z904,Z5521,Z904,Z904⟩,Z1660,Z2754,(R (R Z4304 u60 60) u124 124)⟩⟩,⟨⟨⟨Z175,(R (R (R Z4918 u60 60) u78 78) u124 124),Z175,Z175⟩,⟨Z1160,(R (R Z5787 u60 60) u124 124),Z1160,Z1160⟩,Z2032,(R u94 Z3188 94)⟩,⟨⟨Z348,(R Z5108 u78 78),Z348,Z348⟩,⟨(R u94 (R u92 Z1334 92) 94),Z6933,(R u94 (R u92 Z1334 92) 94),(R u94 (R u92 Z1334 92) 94)⟩,(R u43 Z2246 43),Z3536⟩,⟨⟨Z565,Z5373,Z565,Z565⟩,⟨Z1572,Z7543,Z1572,Z1572⟩,(R u113 Z2521 113),Z3826⟩,⟨⟨Z970,Z5558,Z970,Z970⟩,Z1756,Z2833,Z4689⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4768,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨(R u92 Z1023 92),Z5606,(R u92 Z1023 92),(R u92 Z1023 92)⟩,Z1856,(R u56 Z2866 56)⟩,⟨⟨(R u65 Z221 65),(R (R Z4999 u60 60) u124 124),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1202,Z5978,Z1202,Z1202⟩,Z2082,(R u56 Z3266 56)⟩,⟨⟨Z389,(R (R (R Z5180 u60 60) u78 78) u124 124),Z389,Z389⟩,⟨Z1403,Z7051,Z1403,Z1403⟩,(R u109 Z2317 109),Z3618⟩,⟨⟨(R u16 Z732 16),(R (R Z5451 u60 60) u124 124),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1601,Z7816,Z1601,Z1601⟩,(R u49 Z2579 49),Z3883⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4811,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1076,(R (R Z5660 u60 60) u124 124),Z1076,Z1076⟩,(R u45 Z1892 45),(R Z2996 u124 124)⟩,⟨⟨Z276,Z5036,Z276,Z276⟩,⟨Z1229,Z6434,Z1229,Z1229⟩,Z2178,Z3417⟩,⟨⟨Z475,Z5248,Z475,Z475⟩,⟨Z1466,Z7271,Z1466,Z1466⟩,(R u112 (R u109 Z2357 109) 112),Z3680⟩,⟨⟨(R u16 Z791 16),(R (R Z5491 u60 60) u124 124),(R u16 Z791 16),(R u16 Z791 16)⟩,Z1618,(R u49 Z2687 49),(R (R Z4110 u60 60) u124 124)⟩⟩,⟨⟨⟨(R u65 Z128 65),(R (R Z4880 u60 60) u124 124),(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R Z1119 u30 30),(R (R Z5740 u60 60) u124 124),(R Z1119 u30 30),(R Z1119 u30 30)⟩,Z1988,(R u45 Z3125 45)⟩,⟨⟨Z329,(R (R (R Z5085 u60 60) u78 78) u124 124),Z329,Z329⟩,⟨Z1287,Z6803,Z1287,Z1287⟩,(R u107 Z2228 107),Z3464⟩,⟨⟨(R u43 Z519 43),(R (R Z5295 u60 60) u124 124),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u94 Z1552 94),Z7419,(R u94 Z1552 94),(R u94 Z1552 94)⟩,(R u113 Z2506 113),Z3722⟩,⟨⟨Z908,Z5530,Z908,Z908⟩,(R u92 Z1669 92),(R Z2784 u120 120),(R (R Z4502 u60 60) u124 124)⟩⟩,⟨⟨⟨Z182,(R (R Z4934 u60 60) u124 124),Z182,Z182⟩,⟨Z1173,(R (R Z5804 u60 60) u124 124),Z1173,Z1173⟩,(R Z2043 u111 111),(R u94 Z3202 94)⟩,⟨⟨Z353,(R (R (R Z5124 u60 60) u78 78) u124 124),Z353,Z353⟩,⟨(R u94 (R u92 Z1346 92) 94),Z6947,(R u94 (R u92 Z1346 92) 94),(R u94 (R u92 Z1346 92) 94)⟩,(R u107 Z2272 107),Z3566⟩,⟨⟨(R u92 Z605 92),Z5391,(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1576,Z7565,Z1576,Z1576⟩,(R u49 Z2529 49),Z3830⟩,⟨⟨Z986,Z5566,Z986,Z986⟩,Z1780,(R Z2837 u120 120),(R (R Z4726 u60 60) u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z4781 u60 60) u124 124),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1027,Z5626,Z1027,Z1027⟩,Z1863,Z2946⟩,⟨⟨(R u65 Z237 65),Z5012,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1206,Z6089,Z1206,Z1206⟩,(R u112 Z2093 112),(R u112 Z3293 112)⟩,⟨⟨Z398,(R (R Z5205 u60 60) u124 124),Z398,Z398⟩,⟨(R u92 Z1442 92),Z7201,(R u92 Z1442 92),(R u92 Z1442 92)⟩,(R u109 Z2325 109),Z3639⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z5457,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1605,Z7829,Z1605,Z1605⟩,(R u113 Z2613 113),Z3976⟩⟩,⟨⟨⟨(R u65 Z68 65),(R (R Z4823 u60 60) u124 124),(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1093,(R (R Z5684 u60 60) u124 124),Z1093,Z1093⟩,Z1950,(R u43 Z3015 43)⟩,⟨⟨(R Z294 u78 78),Z5045,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1239,Z6697,Z1239,Z1239⟩,Z2204,Z3434⟩,⟨⟨Z485,Z5262,Z485,Z485⟩,⟨(R Z1488 u30 30),Z7280,(R Z1488 u30 30),(R Z1488 u30 30)⟩,(R u109 Z2363 109),Z3686⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z5497,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1625,(R u113 Z2719 113),(R (R (R Z4178 u60 60) u78 78) u124 124)⟩⟩,⟨⟨⟨Z159,(R (R Z4901 u60 60) u124 124),Z159,Z159⟩,⟨(R u94 Z1138 94),(R (R Z5751 u60 60) u124 124),(R u94 Z1138 94),(R u94 Z1138 94)⟩,Z1994,(R u109 Z3147 109)⟩,⟨⟨Z335,(R Z5095 u78 78),Z335,Z335⟩,⟨Z1307,Z6872,Z1307,Z1307⟩,(R u107 Z2233 107),Z3493⟩,⟨⟨(R u43 Z532 43),(R (R Z5311 u60 60) u124 124),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨(R u94 Z1560 94),Z7464,(R u94 Z1560 94),(R u94 Z1560 94)⟩,(R u113 Z2510 113),Z3738⟩,⟨⟨Z932,Z5536,Z932,Z932⟩,(R u113 (R u65 Z1720 65) 113),(R u56 Z2793 56),(R (R Z4578 u60 60) u124 124)⟩⟩,⟨⟨⟨Z187,(R (R Z4963 u60 60) u124 124),Z187,Z187⟩,⟨Z1183,(R (R Z5820 u60 60) u124 124),Z1183,Z1183⟩,(R Z2048 u111 111),Z3234⟩,⟨⟨(R u16 Z361 16),(R Z5138 u78 78),(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1353,Z6968,Z1353,Z1353⟩,(R u45 Z2297 45),Z3575⟩,⟨⟨(R u45 Z628 45),(R (R Z5405 u60 60) u124 124),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1580,Z7661,Z1580,Z1580⟩,(R u113 Z2549 113),Z3866⟩,⟨⟨Z993,(R (R Z5574 u60 60) u124 124),Z993,Z993⟩,(R u43 Z1789 43),(R u56 Z2844 56),Z4738⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p21679 ok21679)
