import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1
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
private def s35623 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9445854496202495295672) (lf 882783596854083598) (lf 57349)) (node (lf 6715398561535624495238) (lf 136349106503747) (lf 6715398561535624495238) (lf 6715398561535624495238)) (node (lf 69823350956079) (lf 7084324427007554584600) (lf 69823350956079) (lf 69823350956079)) (node (lf 16711885001) (lf 1008916280176607290) (lf 16711885001) (lf 16711885001))) (node (node (lf 92919001325703) (lf 3293443) (lf 801731997163995174) (lf 92919001325703)) (node (lf 33538393350187) (lf 123157517459510) (lf 33538393350187) (lf 33538393350187)) (node (lf 17181450424) (lf 9371702681051725103134) (lf 17181450424) (lf 17181450424)) (node (lf 1990891) (lf 116009482878988) (lf 1990891) (lf 1990891))) (node (node (lf 13959831694) (lf 3326257) (lf 1153025966801928240) (lf 13959831694)) (node (lf 35737416605737) (lf 123155504037912) (lf 35737416605737) (lf 35737416605737)) (node (lf 7181279307) (lf 6862972514117985091624) (lf 7181279307) (lf 7181279307)) (node (lf 1925227) (lf 7674593206973476683784) (lf 1925227) (lf 1925227))) (node (node (lf 10671579275) (lf 3195235) (lf 10671579275) (lf 10671579275)) (node (lf 66524279136297) (lf 900822189719748666) (lf 66524279136297) (lf 66524279136297)) (node (lf 114912724066449) (lf 9371810775139363586092) (lf 114912724066449) (lf 114912724066449)) (node (lf 1990771) (lf 936838887815544844) (lf 1990771) (lf 1990771)))) (node (node (node (lf 1204363) (lf 70926889361469) (lf 1062930883168141332) (lf 1204363)) (node (lf 31339370061861) (lf 107212585271320) (lf 31339370061861) (lf 31339370061861)) (node (lf 106115691372719) (lf 7822239225953552613400) (lf 106115691372719) (lf 106115691372719)) (node (lf 2056413) (lf 1008918479602548800) (lf 2056413) (lf 2056413))) (node (node (lf 7379454317793767399556) (lf 3293453) (lf 8707718977986822127654) (lf 7379454317793767399556)) (node (lf 59927477723173) (lf 123158390112320) (lf 59927477723173) (lf 59927477723173)) (node (lf 8412670170696942895236) (lf 7822203200455068467230) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 7852564517) (lf 116009483075620) (lf 7852564517) (lf 7852564517))) (node (node (lf 1220755) (lf 3522875) (lf 882806686598266936) (lf 1220755)) (node (lf 16308953267) (lf 86871083286558) (lf 16308953267) (lf 16308953267)) (node (lf 100344827939109294114947140) (lf 7527136365566029725736) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 13429788191944845590604) (lf 1044909887320358920) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 105014031999119) (lf 3162479) (lf 105014031999119) (lf 105014031999119)) (node (lf 136901614297241) (lf 918844284810657864) (lf 136901614297241) (lf 136901614297241)) (node (lf 102762974726248130400632900) (lf 1144037462198173740) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 13724936103172250566740) (lf 882798990016725004) (lf 13724936103172250566740) (lf 13724936103172250566740)))) (node (node (node (lf 10000343173) (lf 141304358953151) (lf 90163980402724) (lf 10000343173)) (node (lf 101716168319113) (lf 89620801880094) (lf 101716168319113) (lf 101716168319113)) (node (lf 7084410014100092207262) (lf 9150449835259330035736) (lf 7084410014100092207262) (lf 7084410014100092207262)) (node (lf 1843421) (lf 9372062987713613070400) (lf 1843421) (lf 1843421))) (node (node (lf 43432789794827) (lf 3408159) (lf 9445561721537805353002) (lf 43432789794827)) (node (lf 26941189316623) (lf 1117004870861127756) (lf 26941189316623) (lf 26941189316623)) (node (lf 40136939708425) (lf 7379562407478526738462) (lf 40136939708425) (lf 40136939708425)) (node (lf 7449927751) (lf 129749620613180) (lf 7449927751) (lf 7449927751))) (node (node (lf 84022336846697872777953286) (lf 3375433) (lf 1098982770468175932) (lf 84022336846697872777953286)) (node (lf 134152768077988) (lf 819749699845537836) (lf 134152768077988) (lf 134152768077988)) (node (lf 1695823) (lf 1116985074887098408) (lf 1695823) (lf 1695823)) (node (lf 13503584176538450182190) (lf 1098953083654209544) (lf 13503584176538450182190) (lf 13503584176538450182190))) (node (node (lf 1466531) (lf 3219847) (lf 1466531) (lf 1466531)) (node (lf 33539064487979) (lf 113259362353230) (lf 33539064487979) (lf 33539064487979)) (node (lf 680007) (lf 1008919577906233390) (lf 680007) (lf 680007)) (node (lf 16577880247) (lf 97860561813516) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 13355786375) (lf 141304358969569) (lf 8560145024297365651492) (lf 13355786375)) (node (lf 90068884532266470469812234) (lf 123156846370860) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 4362575929) (lf 927825094444171288) (lf 4362575929) (lf 4362575929)) (node (lf 843877) (lf 1117004866096398412) (lf 843877) (lf 843877))) (node (node (lf 96217938911371) (lf 3260711) (lf 1044936275599491120) (lf 96217938911371)) (node (lf 131403384971431) (lf 15033401411) (lf 131403384971431) (lf 131403384971431)) (node (lf 128107132035269) (lf 9371873817837565493278) (lf 128107132035269) (lf 128107132035269)) (node (lf 13282128667113555558440) (lf 639585917903945736) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 84122774184073) (lf 3391829) (lf 1099009158747635772) (lf 84122774184073)) (node (lf 135802505339063) (lf 954858788178526254) (lf 135802505339063) (lf 135802505339063)) (node (lf 8781650092566125265038) (lf 1008906383632285740) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 9372022478413690945710) (lf 9445795890026731372552) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 30239724216359) (lf 107212585435160) (lf 30239724216359) (lf 30239724216359)) (node (lf 68723839311931) (lf 7379409281792660979736) (lf 68723839311931) (lf 68723839311931)) (node (lf 2023575) (lf 9371864823832450269238) (lf 2023575) (lf 2023575)) (node (lf 113643491687329514818043960) (lf 1062957271447273484) (lf 113643491687329514818043960) (lf 113643491687329514818043960))))) (node (node (node (node (lf 548871) (lf 8523833451) (lf 1071934784022216718) (lf 548871)) (node (lf 8486322024707295297670) (lf 139647641436227) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 69823216705591) (lf 7822194189957278826520) (lf 69823216705591) (lf 69823216705591)) (node (lf 778333) (lf 1008922877246472250) (lf 778333) (lf 778333))) (node (node (lf 92918464454789) (lf 3514795) (lf 8560118003799113007142) (lf 92918464454789)) (node (lf 24741897609229) (lf 123157785894970) (lf 24741897609229) (lf 24741897609229)) (node (lf 1630403) (lf 7379472335485979164702) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 14160461836) (lf 1990819) (lf 1990819))) (node (node (lf 3422724115) (lf 3277107) (lf 1098986069003108400) (lf 3422724115)) (node (lf 1369129474381430828) (lf 756691608480841758) (lf 1369129474381430828) (lf 1369129474381430828)) (node (lf 13758980235) (lf 9371729708147047514152) (lf 13758980235) (lf 13758980235)) (node (lf 16040960235) (lf 9445480638052814864392) (lf 16040960235) (lf 16040960235))) (node (node (lf 1261716) (lf 3342691) (lf 1261716) (lf 1261716)) (node (lf 66524816023577) (lf 123157785739322) (lf 66524816023577) (lf 66524816023577)) (node (lf 15101206729) (lf 900814491796176940) (lf 15101206729) (lf 15101206729)) (node (lf 16846332147) (lf 1153011673150554124) (lf 16846332147) (lf 16846332147)))) (node (node (node (lf 7158066364012550996100) (lf 114852675792889672658288700) (lf 6789149506826970382372) (lf 7158066364012550996100)) (node (lf 57727112224777) (lf 878301993499017246) (lf 57727112224777) (lf 57727112224777)) (node (lf 140200686117039) (lf 7084387477402337886232) (lf 140200686117039) (lf 140200686117039)) (node (lf 2056403) (lf 1008919579114192960) (lf 2056403) (lf 2056403))) (node (node (lf 2885804043) (lf 3293455) (lf 8781713119864653971494) (lf 2885804043)) (node (lf 11611226276) (lf 107215269625920) (lf 11611226276) (lf 11611226276)) (node (lf 6912811079) (lf 7084369466302363254814) (lf 6912811079) (lf 6912811079)) (node (lf 15638241477) (lf 14160461872) (lf 15638241477) (lf 15638241477))) (node (node (lf 14295441557) (lf 3277117) (lf 1071957873766400056) (lf 14295441557)) (node (lf 8929061901273685835922) (lf 819747500822282280) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 130306155323595) (lf 9150449844055423057960) (lf 130306155323595) (lf 130306155323595)) (node (lf 15906726093) (lf 801715504489578504) (lf 15906726093) (lf 15906726093))) (node (node (lf 999903581552427150) (lf 3178869) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 12416524441) (lf 1117002668415320136) (lf 12416524441) (lf 12416524441)) (node (lf 119311307415701) (lf 6863008546213539004462) (lf 119311307415701) (lf 119311307415701)) (node (lf 16712114389) (lf 1098971775351734284) (lf 16712114389) (lf 16712114389)))) (node (node (node (lf 13221666949) (lf 140204310388927) (lf 1044925280483147812) (lf 13221666949)) (node (lf 828755251310133384) (lf 878301994170105896) (lf 828755251310133384) (lf 828755251310133384)) (node (lf 9371810785588483047582) (lf 1008916277894905880) (lf 9371810785588483047582) (lf 9371810785588483047582)) (node (lf 778319) (lf 1008922878185996360) (lf 778319) (lf 778319))) (node (node (lf 9961593105863866925062) (lf 3522847) (lf 1062942977796046890) (lf 9961593105863866925062)) (node (lf 61026184060943) (lf 123159128072270) (lf 61026184060943) (lf 61026184060943)) (node (lf 57729796874309) (lf 1008911880250982430) (lf 57729796874309) (lf 57729796874309)) (node (lf 16577798375) (lf 134155384815676) (lf 16577798375) (lf 16577798375))) (node (node (lf 12282175639) (lf 3490121) (lf 1062957271447273532) (lf 12282175639)) (node (lf 1499191) (lf 918828891647868972) (lf 1499191) (lf 1499191)) (node (lf 61028197556239) (lf 6862972516317008347180) (lf 61028197556239) (lf 61028197556239)) (node (lf 17114718443) (lf 8560145008904202862600) (lf 17114718443) (lf 17114718443))) (node (node (lf 88255274378863047984037892) (lf 3441021) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 94905178124558541550600218) (lf 116557897236564) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 103367511432038938879508502) (lf 1144037462332391470) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 9372063017957968363702) (lf 1062950674377408524) (lf 9372063017957968363702) (lf 9372063017957968363702)))) (node (node (node (lf 11208417415) (lf 141304358772929) (lf 9445831934216913190948) (lf 11208417415)) (node (lf 102815948431499) (lf 107213927448620) (lf 102815948431499) (lf 102815948431499)) (node (lf 8657575997) (lf 9371900836136794882072) (lf 8657575997) (lf 8657575997)) (node (lf 876647) (lf 123159127752782) (lf 876647) (lf 876647))) (node (node (lf 113811198697607) (lf 3162411) (lf 104457765879856) (lf 113811198697607)) (node (lf 105015105872015) (lf 139651063988348) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595131529) (lf 9371900839435329765406) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638257865) (lf 7674512142180183867400) (lf 15638257865) (lf 15638257865))) (node (node (lf 972861642219094152) (lf 3539285) (lf 8560172060188781084734) (lf 972861642219094152)) (node (lf 135802505322663) (lf 1144009972528431150) (lf 135802505322663) (lf 135802505322663)) (node (lf 1513254010252525640) (lf 7084387488397454164012) (lf 1513254010252525640) (lf 1513254010252525640)) (node (lf 17248936169) (lf 78069352218636) (lf 17248936169) (lf 17248936169))) (node (node (lf 88859811084653856798556166) (lf 94567664214060) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 11658900736126696767532) (lf 711652312329994264) (lf 11658900736126696767532) (lf 11658900736126696767532)) (node (lf 8120901717) (lf 1144037462869262390) (lf 8120901717) (lf 8120901717)) (node (lf 141303956299961) (lf 1153051255569743884) (lf 141303956299961) (lf 141303956299961))))) (node (node (node (node (lf 1106053) (lf 17114816699) (lf 738671706776043540) (lf 1106053)) (node (lf 22542605918217) (lf 878307490654584856) (lf 22542605918217) (lf 22542605918217)) (node (lf 34638307647519) (lf 9371720692151699734552) (lf 34638307647519) (lf 34638307647519)) (node (lf 1007699) (lf 9372062984415078187066) (lf 1007699) (lf 1007699))) (node (node (lf 110511187435657) (lf 3211529) (lf 936839987327369254) (lf 110511187435657)) (node (lf 59926403964941) (lf 918839882200645667) (lf 59926403964941) (lf 59926403964941)) (node (lf 97926681079912863791333380) (lf 9150359766565317345310) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7315726437) (lf 122605076348942) (lf 7315726437) (lf 7315726437))) (node (node (lf 7748434236364146507923) (lf 3424567) (lf 1099005860212703280) (lf 7748434236364146507923)) (node (lf 32439284424723) (lf 837756401773658142) (lf 32439284424723) (lf 32439284424723)) (node (lf 1679437) (lf 1008906383363850280) (lf 1679437) (lf 1679437)) (node (lf 16846250155) (lf 7674611221371986198536) (lf 16846250155) (lf 16846250155))) (node (node (lf 14765211796) (lf 3309929) (lf 14765211796) (lf 14765211796)) (node (lf 12953526455) (lf 900825488254632000) (lf 12953526455) (lf 12953526455)) (node (lf 8265082710607389065360) (lf 918828890305691692) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 2007157) (lf 1062940778772611084) (lf 2007157) (lf 2007157)))) (node (node (node (lf 2483101701) (lf 2089087) (lf 9002758795676143108132) (lf 2483101701)) (node (lf 57728185999369) (lf 927848736225869854) (lf 57728185999369) (lf 57728185999369)) (node (lf 140200551866551) (lf 1008908581313396760) (lf 140200551866551) (lf 140200551866551)) (node (lf 2056347) (lf 1008922877649125440) (lf 2056347) (lf 2056347))) (node (node (lf 909820593553129611) (lf 3277079) (lf 882798990016774186) (lf 909820593553129611)) (node (lf 129753983303844) (lf 123158725419080) (lf 129753983303844) (lf 129753983303844)) (node (lf 15503794375) (lf 7084387480700872769566) (lf 15503794375) (lf 15503794375)) (node (lf 15906676901) (lf 116011630624828) (lf 15906676901) (lf 15906676901))) (node (node (lf 1220741) (lf 3522881) (lf 8707746009480191049784) (lf 1220741)) (node (lf 12013838485) (lf 918826692624613416) (lf 12013838485) (lf 12013838485)) (node (lf 130306960662733) (lf 9150503887250951602216) (lf 130306960662733) (lf 130306960662733)) (node (lf 15906480301) (lf 7674674271766769500168) (lf 15906480301) (lf 15906480301))) (node (node (lf 19327877150) (lf 3375481) (lf 19327877150) (lf 19327877150)) (node (lf 136902151184553) (lf 954875280852942924) (lf 136902151184553) (lf 136902151184553)) (node (lf 9003002018649834406084) (lf 1008908582789791790) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 8121147447) (lf 4026925068) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 1543577607) (lf 9445881518900173848766) (lf 8560118002699601379364) (lf 1543577607)) (node (lf 1044936279962452104) (lf 123158389915688) (lf 1044936279962452104) (lf 1044936279962452104)) (node (lf 35738356260913) (lf 7822338305145354944536) (lf 35738356260913) (lf 35738356260913)) (node (lf 1827023) (lf 1117002667073142856) (lf 1827023) (lf 1827023))) (node (node (lf 96216999387275) (lf 3178789) (lf 7674728333653995716650) (lf 96216999387275)) (node (lf 61026049810447) (lf 1144027568137027662) (lf 61026049810447) (lf 61026049810447)) (node (lf 99135754527527676485877828) (lf 900806795214782494) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 16577781927) (lf 140752454680636) (lf 16577781927) (lf 16577781927))) (node (node (lf 12282224791) (lf 3359055) (lf 1062963868517138492) (lf 12282224791)) (node (lf 34638307680295) (lf 1116987275252531244) (lf 34638307680295) (lf 34638307680295)) (node (lf 100949364644900102929432590) (lf 7600842279266732589100) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 16040911055) (lf 9445615746041636225032) (lf 16040911055) (lf 16040911055))) (node (node (lf 125905692598437) (lf 3383707) (lf 125905692598437) (lf 125905692598437)) (node (lf 102816351084699) (lf 139653010292862) (lf 102816351084699) (lf 102816351084699)) (node (lf 2023641) (lf 9371783759039157452854) (lf 2023641) (lf 2023641)) (node (lf 70926621122665) (lf 114354578489356) (lf 70926621122665) (lf 70926621122665)))) (node (node (node (lf 40134926082057) (lf 17248821441) (lf 91263492030502) (lf 40134926082057)) (node (lf 129205167022219) (lf 123156980588590) (lf 129205167022219) (lf 129205167022219)) (node (lf 8657575985) (lf 1116976278794076184) (lf 8657575985) (lf 8657575985)) (node (lf 1892581) (lf 136354475245688) (lf 1892581) (lf 1892581))) (node (node (lf 7600842263877932630150) (lf 3326251) (lf 129749620326448) (lf 7600842263877932630150)) (node (lf 855780147877691534) (lf 783709907710230552) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8560262142083443769540) (lf 1116979577328959518) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 15638241481) (lf 7674584199774221926408) (lf 15638241481) (lf 15638241481))) (node (node (lf 972878684850651272) (lf 3490135) (lf 8707908142365311565886) (lf 972878684850651272)) (node (lf 9076626847213796245654) (lf 918834389206007862) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 123709085573321) (lf 837764097012875308) (lf 123709085573321) (lf 123709085573321)) (node (lf 15906709713) (lf 765693303332175884) (lf 15906709713) (lf 15906709713))) (node (node (lf 127005338443943) (lf 109964250185800) (lf 127005338443943) (lf 127005338443943)) (node (lf 35738356244535) (lf 7084306412609045069848) (lf 35738356244535) (lf 35738356244535)) (node (lf 8120901657) (lf 7379562422871689527354) (lf 8120901657) (lf 8120901657)) (node (lf 136905641107641) (lf 8707610878401625505806) (lf 136905641107641) (lf 136905641107641))))) (node (node (node (node (lf 1138823) (lf 70926889607229) (lf 81367887380500) (lf 1138823)) (node (lf 57727649128487) (lf 123156242300952) (lf 57727649128487) (lf 57727649128487)) (node (lf 106115691405495) (lf 9150368770466037219352) (lf 106115691405495) (lf 106115691405495)) (node (lf 104576584825608356753915930) (lf 900825486912454720) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 7379382255801213173892) (lf 3178765) (lf 1098969576328626214) (lf 7379382255801213173892)) (node (lf 33538393350157) (lf 954870336271843392) (lf 33538393350157) (lf 33538393350157)) (node (lf 117111747289221) (lf 6862972508620426952734) (lf 117111747289221) (lf 117111747289221)) (node (lf 7852630117) (lf 116008409333780) (lf 7852630117) (lf 7852630117))) (node (node (lf 1243006692703223812) (lf 3326265) (lf 1153055653616320560) (lf 1243006692703223812)) (node (lf 11289920813158002606098) (lf 927828394321231902) (lf 11289920813158002606098) (lf 11289920813158002606098)) (node (lf 59928820162629) (lf 1008908582387138600) (lf 59928820162629) (lf 59928820162629)) (node (lf 68726792478797) (lf 74770817613832) (lf 68726792478797) (lf 68726792478797))) (node (node (lf 2080563215) (lf 3244397) (lf 2080563215) (lf 2080563215)) (node (lf 106115288719529) (lf 123158188392512) (lf 106115288719529) (lf 106115288719529)) (node (lf 1990867) (lf 9150539918246993887276) (lf 1990867) (lf 1990867)) (node (lf 66528306045013) (lf 93461709930508) (lf 66528306045013) (lf 66528306045013)))) (node (node (node (lf 4630618117) (lf 115457138711704186097745982) (lf 8560054952304818077732) (lf 4630618117)) (node (lf 128104447402149) (lf 123156242350110) (lf 128104447402149) (lf 128104447402149)) (node (lf 105015642808479) (lf 7379562404179991855128) (lf 105015642808479) (lf 105015642808479)) (node (lf 8389369941) (lf 1117015865776078912) (lf 8389369941) (lf 8389369941))) (node (node (lf 1207006484530044938) (lf 3473689) (lf 1071950177184907306) (lf 1207006484530044938)) (node (lf 34637904994347) (lf 1144024269602144328) (lf 34637904994347) (lf 34637904994347)) (node (lf 15503777927) (lf 1008908581716049950) (lf 15503777927) (lf 15503777927)) (node (lf 1892455) (lf 127550328823868) (lf 1892455) (lf 1892455))) (node (node (lf 1237015) (lf 3293509) (lf 882809985133166652) (lf 1237015)) (node (lf 16443187365) (lf 1116985076229275688) (lf 16443187365) (lf 16443187365)) (node (lf 1062963875027697860) (lf 1008922876038512680) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 61030076637231) (lf 936823494652952584) (lf 61030076637231) (lf 61030076637231))) (node (node (lf 417827) (lf 3473785) (lf 417827) (lf 417827)) (node (lf 1531963) (lf 1144026465202847820) (lf 1531963) (lf 1531963)) (node (lf 9003002017000365523092) (lf 9371810776238875213870) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114800375) (lf 129749620228108) (lf 17114800375) (lf 17114800375)))) (node (node (node (lf 79187223900077411688054791) (lf 70927023841345) (lf 1044925280483246116) (lf 79187223900077411688054791)) (node (lf 58827831894059) (lf 878304193461829676) (lf 58827831894059) (lf 58827831894059)) (node (lf 4362592313) (lf 9371864807339775852568) (lf 4362592313) (lf 4362592313)) (node (lf 1013431976714764496) (lf 9371900864724097204300) (lf 1013431976714764496) (lf 1013431976714764496))) (node (node (lf 113809185431687) (lf 3326245) (lf 97860561813552) (lf 113809185431687)) (node (lf 91276186993368266130636814) (lf 136354475212867) (lf 91276186993368266130636814) (lf 91276186993368266130636814)) (node (lf 128106595147973) (lf 9150503881753393463326) (lf 128106595147973) (lf 128106595147973)) (node (lf 66527500754985) (lf 828737101985054728) (lf 66527500754985) (lf 66527500754985))) (node (node (lf 1677893641) (lf 3490127) (lf 1153049056546455612) (lf 1677893641)) (node (lf 93696104730989123407757334) (lf 837765197866680366) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 131405666967695) (lf 783720901484331052) (lf 131405666967695) (lf 131405666967695)) (node (lf 16040714415) (lf 9002947931467330224136) (lf 16040714415) (lf 16040714415))) (node (node (lf 15369347237) (lf 3506559) (lf 15369347237) (lf 15369347237)) (node (lf 1126004372998013082) (lf 6346391613663047041048) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 2023647) (lf 9150449851752004452406) (lf 2023647) (lf 2023647)) (node (lf 66527500640313) (lf 134148203708428) (lf 66527500640313) (lf 66527500640313)))) (node (node (node (lf 9740205152083657170948) (lf 3219847) (lf 1062940778772693030) (lf 9740205152083657170948)) (node (lf 8633913990596238000266) (lf 107214061666350) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 140750441922744) (lf 7379454321087469649950) (lf 140750441922744) (lf 140750441922744)) (node (lf 1876131) (lf 122604673794056) (lf 1876131) (lf 1876131))) (node (node (lf 114908697059465) (lf 3211569) (lf 882809985133166640) (lf 114908697059465)) (node (lf 1071961176664227982) (lf 900803498022076440) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8560262142083443769480) (lf 1008900885805629480) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16712016041) (lf 747672308155727880) (lf 16712016041) (lf 16712016041))) (node (node (lf 1269907) (lf 3490139) (lf 9003074065242245660740) (lf 1269907)) (node (lf 35737953558569) (lf 1116992772810670134) (lf 35737953558569) (lf 35737953558569)) (node (lf 123709085573265) (lf 7822284272944942678060) (lf 123709085573265) (lf 123709085573265)) (node (lf 130857723298000) (lf 765702099425329164) (lf 130857723298000) (lf 130857723298000))) (node (node (lf 100617059360903) (lf 15033565219) (lf 100617059360903) (lf 100617059360903)) (node (lf 35738356211759) (lf 9150341748868272947224) (lf 35738356211759) (lf 35738356211759)) (node (lf 14564368537) (lf 1008911882130030650) (lf 14564368537) (lf 14564368537)) (node (lf 9445854497302812360888) (lf 78069352497166) (lf 9445854497302812360888) (lf 9445854497302812360888)))))) (node (node (node (node (node (lf 90117) (lf 2056315) (lf 936826793187835918) (lf 90117)) (node (lf 8486322024707362447522) (lf 136352529252472) (lf 8486322024707362447522) (lf 8486322024707362447522)) (node (lf 69823350956063) (lf 7379472332187444281368) (lf 69823350956063) (lf 69823350956063)) (node (lf 14564270233) (lf 1008918479199895610) (lf 14564270233) (lf 14564270233))) (node (node (lf 110511187370119) (lf 3318163) (lf 828753594928267302) (lf 110511187370119)) (node (lf 26941055131661) (lf 123158390030390) (lf 26941055131661) (lf 26941055131661)) (node (lf 565315) (lf 6420241643651337650206) (lf 565315) (lf 565315)) (node (lf 1925315) (lf 122606552645644) (lf 1925315) (lf 1925315))) (node (node (lf 114358941237384) (lf 3162419) (lf 936856480001851440) (lf 114358941237384)) (node (lf 11215908654132681343016) (lf 1116976280136253464) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 5167996939) (lf 1008901985317273640) (lf 5167996939) (lf 5167996939)) (node (lf 7449976939) (lf 8560036922513145774088) (lf 7449976939) (lf 7449976939))) (node (node (lf 12550660251) (lf 3228003) (lf 12550660251) (lf 12550660251)) (node (lf 66524279136281) (lf 918836588229263418) (lf 66524279136281) (lf 66524279136281)) (node (lf 15101206733) (lf 7822320301741961707564) (lf 15101206733) (lf 15101206733)) (node (lf 7852679219) (lf 1044925280483049484) (lf 7852679219) (lf 7852679219)))) (node (node (node (lf 1597579) (lf 68727329366077) (lf 1153002877057728532) (lf 1597579)) (node (lf 26940786647049) (lf 878296495940796446) (lf 26940786647049) (lf 26940786647049)) (node (lf 106115691372703) (lf 1008906382290108440) (lf 106115691372703) (lf 106115691372703)) (node (lf 1810587) (lf 9150503900445091135552) (lf 1810587) (lf 1810587))) (node (node (lf 1138699) (lf 3326221) (lf 8781505954281794551846) (lf 1138699)) (node (lf 59926403915789) (lf 1116999922857476160) (lf 59926403915789) (lf 59926403915789)) (node (lf 8412670172895966150788) (lf 1008901984646184990) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 6778560549) (lf 122606552842276) (lf 6778560549) (lf 6778560549))) (node (node (lf 14295408787) (lf 3178813) (lf 936849882932019256) (lf 14295408787)) (node (lf 12550824083) (lf 1144001176435408926) (lf 12550824083) (lf 12550824083)) (node (lf 100344237589254090412032012) (lf 7600923341861002149928) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 13429788191944845590572) (lf 1062924286098276360) (lf 13429788191944845590572) (lf 13429788191944845590572))) (node (node (lf 999886538786652302) (lf 3285391) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 12953526441) (lf 927851484065415240) (lf 12953526441) (lf 12953526441)) (node (lf 102762089264516544363790356) (lf 1116987273910353964) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 136905641320661) (lf 1044928579017981964) (lf 136905641320661) (lf 136905641320661)))) (node (node (node (lf 11074084997) (lf 141304358887615) (lf 855774093315014692) (lf 11074084997)) (node (lf 128105521160357) (lf 107212987924510) (lf 128105521160357) (lf 128105521160357)) (node (lf 9371810785588751548590) (lf 864774699660869656) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 14832804045) (lf 1144019866925105216) (lf 14832804045) (lf 14832804045))) (node (node (lf 43432789794823) (lf 3440927) (lf 882798990016872490) (lf 43432789794823)) (node (lf 61026184060967) (lf 112163273277516) (lf 61026184060967) (lf 61026184060967)) (node (lf 57729796874311) (lf 7527136360068471586846) (lf 57729796874311) (lf 57729796874311)) (node (lf 7449927719) (lf 129757338239036) (lf 7449927719) (lf 7449927719))) (node (node (lf 10268893331) (lf 3408201) (lf 1153025966801928252) (lf 10268893331)) (node (lf 134152768077972) (lf 837764098355052588) (lf 134152768077972) (lf 134152768077972)) (node (lf 61028331806735) (lf 9372062974519473537064) (lf 61028331806735) (lf 61028331806735)) (node (lf 13503516619794991923246) (lf 1152996279987961864) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1351717) (lf 3375485) (lf 1351717) (lf 1351717)) (node (lf 34638576115755) (lf 1144027564714475598) (lf 34638576115755) (lf 34638576115755)) (node (lf 974919) (lf 1008922876441165870) (lf 974919) (lf 974919)) (node (lf 17114783975) (lf 101159096745996) (lf 17114783975) (lf 17114783975)))) (node (node (node (lf 10134610055) (lf 141304358969537) (lf 8707718976887310499876) (lf 10134610055)) (node (lf 102816082665643) (lf 123156845584428) (lf 102816082665643) (lf 102816082665643)) (node (lf 70922862567481) (lf 1008922874964770840) (lf 70922862567481) (lf 70922862567481)) (node (lf 876645) (lf 9372062994310682837068) (lf 876645) (lf 876645))) (node (node (lf 113810124955787) (lf 3309863) (lf 1062950674377408560) (lf 113810124955787)) (node (lf 105015105904783) (lf 15033983100) (lf 105015105904783) (lf 105015105904783)) (node (lf 114912455598217) (lf 1008922875367424030) (lf 114912455598217) (lf 114912455598217)) (node (lf 13282196222757367775272) (lf 7674485120582419595272) (lf 13282196222757367775272) (lf 13282196222757367775272))) (node (node (lf 101715094446217) (lf 3424597) (lf 1153052355081388092) (lf 101715094446217)) (node (lf 101717107859607) (lf 123156980432942) (lf 101717107859607) (lf 101717107859607)) (node (lf 8781650092016033906830) (lf 9150404810258172526636) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040960233) (lf 9445831918823750402056) (lf 16040960233) (lf 16040960233))) (node (node (lf 56628540153895) (lf 86871082819614) (lf 56628540153895) (lf 56628540153895)) (node (lf 68723570860077) (lf 7526983234382605828120) (lf 68723570860077) (lf 68723570860077)) (node (lf 9076798002143725928598) (lf 1008922876978036790) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 113643749955258445145505848) (lf 1062963868517138444) (lf 113643749955258445145505848) (lf 113643749955258445145505848))))) (node (node (node (node (lf 155659) (lf 8523833403) (lf 1152999578522845198) (lf 155659)) (node (lf 1384489) (lf 139651064135806) (lf 1384489) (lf 1384489)) (node (lf 34638576082975) (lf 1008900884731887640) (lf 34638576082975) (lf 34638576082975)) (node (lf 761939) (lf 1117015865373425722) (lf 761939) (lf 761939))) (node (node (lf 110510650499205) (lf 3547567) (lf 8707691956389057855526) (lf 110510650499205)) (node (lf 59926403964965) (lf 123158390063162) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663171) (lf 7600833264370896437278) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 14965768204) (lf 1597603) (lf 1597603))) (node (node (lf 10134659219) (lf 3309875) (lf 1044949469739221040) (lf 10134659219)) (node (lf 1369129474381430824) (lf 774706006990356510) (lf 1369129474381430824) (lf 1369129474381430824)) (node (lf 15772278987) (lf 6863008542915004121128) (lf 15772278987) (lf 15772278987)) (node (lf 16846266603) (lf 765686706665242632) (lf 16846266603) (lf 16846266603))) (node (node (lf 14765211796) (lf 3178857) (lf 14765211796) (lf 14765211796)) (node (lf 66524279021593) (lf 1116994971833925690) (lf 66524279021593) (lf 66524279021593)) (node (lf 123709085524113) (lf 9371846803936382615596) (lf 123709085524113) (lf 123709085524113)) (node (lf 16443662515) (lf 91262686642188) (lf 16443662515) (lf 16443662515)))) (node (node (node (lf 1089541) (lf 114852675792889672121417788) (lf 747687702123823140) (lf 1089541)) (node (lf 31339370061833) (lf 878304192522305566) (lf 31339370061833) (lf 31339370061833)) (node (lf 140200686117023) (lf 7379535382582227583000) (lf 140200686117023) (lf 140200686117023)) (node (lf 1728667) (lf 9150512907644345892928) (lf 1728667) (lf 1728667))) (node (node (lf 11476787339) (lf 3178773) (lf 9003074048749571244070) (lf 11476787339)) (node (lf 129753983303844) (lf 918844288233209928) (lf 129753983303844) (lf 129753983303844)) (node (lf 4899528711) (lf 7527091324072197799966) (lf 4899528711) (lf 4899528711)) (node (lf 15638241445) (lf 14965768240) (lf 15638241445) (lf 15638241445))) (node (node (lf 10268876933) (lf 3326269) (lf 1153022668267028536) (lf 10268876933)) (node (lf 12416606373) (lf 837761899331797032) (lf 12416606373) (lf 12416606373)) (node (lf 130305886871749) (lf 1008916278968647720) (lf 130305886871749) (lf 130305886871749)) (node (lf 15906726061) (lf 7674647250169005228040) (lf 15906726061) (lf 15906726061))) (node (node (lf 8191210140077751713934) (lf 3228021) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 16711622825) (lf 109960827469896) (lf 16711622825) (lf 16711622825)) (node (lf 134705007206597) (lf 7084369475098456277038) (lf 134705007206597) (lf 134705007206597)) (node (lf 1117027414004498644) (lf 1153014971685486604) (lf 1117027414004498644) (lf 1117027414004498644)))) (node (node (node (lf 13221798021) (lf 9445881521099734106334) (lf 1062939679261065252) (lf 13221798021)) (node (lf 1044936279962468516) (lf 878307491728326696) (lf 1044936279962468516) (lf 1044936279962468516)) (node (lf 9371806279240076607646) (lf 9150485864056349065240) (lf 9371806279240076607646) (lf 9371806279240076607646)) (node (lf 1040479) (lf 1117015866312949832) (lf 1040479) (lf 1040479))) (node (node (lf 9961593105864873598986) (lf 3244321) (lf 1071950177185005610) (lf 9961593105864873598986)) (node (lf 25841409253391) (lf 123159128334414) (lf 25841409253391) (lf 25841409253391)) (node (lf 44535120437257) (lf 9371810767442782191646) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257863) (lf 140746078969916) (lf 15638257863) (lf 15638257863))) (node (node (lf 10671546515) (lf 3375437) (lf 1071964470836232252) (lf 10671546515)) (node (lf 34638441930803) (lf 927836090902626348) (lf 34638441930803) (lf 34638441930803)) (node (lf 61028197523471) (lf 7084333445201925619756) (lf 61028197523471) (lf 61028197523471)) (node (lf 16040943823) (lf 7674728314962298044424) (lf 16040943823) (lf 16040943823))) (node (node (lf 10773348923200854310916) (lf 3506557) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 105015911276715) (lf 1144030863249358932) (lf 105015911276715) (lf 105015911276715)) (node (lf 1777875) (lf 9372062977818008420398) (lf 1777875) (lf 1777875)) (node (lf 2039929) (lf 1098979471933243404) (lf 2039929) (lf 2039929)))) (node (node (node (lf 13356032135) (lf 17249018081) (lf 765703200144965670) (lf 13356032135)) (node (lf 129205167038635) (lf 900827139535339566) (lf 129205167038635) (lf 129205167038635)) (node (lf 4362543153) (lf 1117015863091724312) (lf 4362543153) (lf 4362543153)) (node (lf 942183) (lf 1117015867118256212) (lf 942183) (lf 942183))) (node (node (lf 113811198828687) (lf 3195179) (lf 107756703416368) (lf 113811198828687)) (node (lf 131404458746023) (lf 711652313672171544) (lf 131404458746023) (lf 131404458746023)) (node (lf 119311039013001) (lf 1117015863494377502) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257833) (lf 6125057697579801018376) (lf 15638257833) (lf 15638257833))) (node (node (lf 972878684850667668) (lf 3359063) (lf 9002893917958615629886) (lf 972878684850667668)) (node (lf 7010591510958326464662) (lf 837769595913191478) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 114912858317001) (lf 7527109346167288709164) (lf 114912858317001) (lf 114912858317001)) (node (lf 16040927441) (lf 1062927584632881164) (lf 16040927441) (lf 16040927441))) (node (node (lf 88859811120682653817520134) (lf 107214867136570) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1423205656064114732) (lf 9371657641756916432920) (lf 1423205656064114732) (lf 1423205656064114732)) (node (lf 5973385241) (lf 1116992771468492854) (lf 5973385241) (lf 5973385241)) (node (lf 136905775456441) (lf 738668408241160206) (lf 136905775456441) (lf 136905775456441))))) (node (node (node (node (lf 1138821) (lf 16846315707) (lf 747678906030800916) (lf 1138821)) (node (lf 57727112241189) (lf 927848735823216664) (lf 57727112241189) (lf 57727112241189)) (node (lf 69823216672815) (lf 7527055291976643887128) (lf 69823216672815) (lf 69823216672815)) (node (lf 679963) (lf 7527172407557188288576) (lf 679963) (lf 679963))) (node (node (lf 110512261177481) (lf 3227913) (lf 1044926379994873894) (lf 110512261177481)) (node (lf 33538393350181) (lf 918841539252813888) (lf 33538393350181) (lf 33538393350181)) (node (lf 97926681115941660810297348) (lf 774706005648179230) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7852597349) (lf 122605076447246) (lf 7852597349) (lf 7852597349))) (node (node (lf 1220629) (lf 3506487) (lf 1071986461069115440) (lf 1220629)) (node (lf 63225878470707) (lf 864777999537930270) (lf 63225878470707) (lf 63225878470707)) (node (lf 59928820162635) (lf 9150404808059149271080) (lf 59928820162635) (lf 59928820162635)) (node (lf 15772246187) (lf 8560054936911655288840) (lf 15772246187) (lf 15772246187))) (node (node (lf 1802388) (lf 3342697) (lf 1802388) (lf 1802388)) (node (lf 12416639145) (lf 918839886764146752) (lf 12416639145) (lf 12416639145)) (node (lf 696403) (lf 1008919577772015660) (lf 696403) (lf 696403)) (node (lf 66528306159701) (lf 1071947978161569804) (lf 66528306159701) (lf 66528306159701)))) (node (node (node (lf 4630585349) (lf 70927023792239) (lf 9445480653445977653284) (lf 4630585349)) (node (lf 89462576903014139050622984) (lf 954852741804097566) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (node (lf 105015911243935) (lf 9150422813661565763608) (lf 105015911243935) (lf 105015911243935)) (node (lf 9224371956932425629850) (lf 9150539929242110165056) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 1206988890263601156) (lf 3375385) (lf 936842186350526506) (lf 1206988890263601156)) (node (lf 15839109284) (lf 123158725681224) (lf 15839109284) (lf 15839109284)) (node (lf 13490512007) (lf 7379535385880762466334) (lf 13490512007) (lf 13490512007)) (node (lf 16443547845) (lf 122608700391484) (lf 16443547845) (lf 16443547845))) (node (node (lf 14295408773) (lf 3547567) (lf 9445615772429915291704) (lf 14295408773)) (node (lf 16443138213) (lf 927833891879370792) (lf 16443138213) (lf 16443138213)) (node (lf 130306960629957) (lf 9371864816135868874792) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 8560117987306438590472) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 303139) (lf 3408249) (lf 303139) (lf 303139)) (node (lf 136902151184537) (lf 123158993698892) (lf 136902151184537) (lf 136902151184537)) (node (lf 8117540287063797563540) (lf 9371783754641110941742) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 7986896951) (lf 107756703318028) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 2617319431) (lf 9408965512754617893054) (lf 855774093315112996) (lf 2617319431)) (node (lf 1400875) (lf 92367298781224) (lf 1400875) (lf 1400875)) (node (lf 4362592317) (lf 1008918476918194200) (lf 4362592317) (lf 4362592317)) (node (lf 2089183) (lf 1008919579919499340) (lf 2089183) (lf 2089183))) (node (node (lf 113809185431691) (lf 3195173) (lf 8560172049193664806954) (lf 113809185431691)) (node (lf 61027123585063) (lf 123159530725460) (lf 61027123585063) (lf 61027123585063)) (node (lf 99135164195684672269221896) (lf 9371846796239801221150) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 15503777959) (lf 1071979319612260414) (lf 15503777959) (lf 15503777959))) (node (node (lf 12282159239) (lf 3408207) (lf 1153035862406725692) (lf 12282159239)) (node (lf 93694038668630720082395158) (lf 94567664681004) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 100949364644899552838074382) (lf 7822203208151649861676) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 16040911023) (lf 8560226073697495678984) (lf 16040911023) (lf 16040911023))) (node (node (lf 11342749829) (lf 3408255) (lf 11342749829) (lf 11342749829)) (node (lf 855786745484361882) (lf 136349106536568) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1777815) (lf 7527136373262611120182) (lf 1777815) (lf 1777815)) (node (lf 70926621122617) (lf 127550328635404) (lf 70926621122617) (lf 70926621122617)))) (node (node (node (lf 9740061028098481635332) (lf 1157564758855778496) (lf 855775192826642470) (lf 9740061028098481635332)) (node (lf 6862972516324592599178) (lf 123158389964846) (lf 6862972516324592599178) (lf 6862972516324592599178)) (node (lf 96718788228421268288241712) (lf 9372062965723380514840) (lf 96718788228421268288241712) (lf 96718788228421268288241712)) (node (lf 1925349) (lf 1144050659827368056) (lf 1925349) (lf 1925349))) (node (node (lf 7600842271574581174410) (lf 3440943) (lf 130849266171952) (lf 7600842271574581174410)) (node (lf 1071961176664260774) (lf 819738704729260056) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 7969930299079227113608) (lf 6420241649148895789096) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15638241449) (lf 8560027915313891016712) (lf 15638241449) (lf 15638241449))) (node (node (lf 1269787) (lf 3359067) (lf 9445795919713545322558) (lf 1269787)) (node (lf 9076653869361651826838) (lf 927841588460765238) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 14027448521) (lf 9371783753541599313964) (lf 14027448521) (lf 14027448521)) (node (lf 17248919761) (lf 81367081844748) (lf 17248919761) (lf 17248919761))) (node (node (lf 100616656707719) (lf 113262785069134) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738356244527) (lf 7527028270378879615000) (lf 35738356244527) (lf 35738356244527)) (node (lf 15101272277) (lf 7527136375461634375738) (lf 15101272277) (lf 15101272277)) (node (lf 141303956185273) (lf 8781397854696597929998) (lf 141303956185273) (lf 141303956185273))))) (node (node (node (node (lf 1204359) (lf 70926889558125) (lf 855765297221992468) (lf 1204359)) (node (lf 31338833174537) (lf 123158389784600) (lf 31338833174537) (lf 31338833174537)) (node (lf 106115691405487) (lf 783709906368053272) (lf 106115691405487) (lf 106115691405487)) (node (lf 1827037) (lf 9371846814931498893376) (lf 1827037) (lf 1827037))) (node (node (lf 7379454313395251101828) (lf 3195149) (lf 1153012772662378534) (lf 7379454313395251101828)) (node (lf 59927477755949) (lf 123158187737123) (lf 59927477755949) (lf 59927477755949)) (node (lf 8412670172896167502018) (lf 7084333437505344225310) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7315693637) (lf 122605479100436) (lf 7315693637) (lf 7315693637))) (node (node (lf 1243039678052057092) (lf 3359035) (lf 1062947375842558002) (lf 1243039678052057092)) (node (lf 11289920815357025861650) (lf 954849992085504030) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 44535388872717) (lf 9150422822457658785832) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792478765) (lf 855758700152225800) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 4228112399) (lf 3260781) (lf 4228112399) (lf 4228112399)) (node (lf 136902151184567) (lf 1116998270368809024) (lf 136902151184567) (lf 136902151184567)) (node (lf 1728659) (lf 954857687324721196) (lf 1728659) (lf 1728659)) (node (lf 68727329300565) (lf 801734195516096524) (lf 68727329300565) (lf 68727329300565)))) (node (node (node (lf 2483200005) (lf 115457138711701987074490430) (lf 8707628904894762926116) (lf 2483200005)) (node (lf 101716168335497) (lf 123155906060318) (lf 101716168335497) (lf 101716168335497)) (node (lf 140200551833775) (lf 7527136356769936703512) (lf 140200551833775) (lf 140200551833775)) (node (lf 8389369933) (lf 123158188228672) (lf 8389369933) (lf 8389369933))) (node (node (lf 9887797121270128132100) (lf 3490073) (lf 1098971775351783466) (lf 9887797121270128132100)) (node (lf 26941189349391) (lf 927853686511222860) (lf 26941189349391) (lf 26941189349391)) (node (lf 8486430125394151096454) (lf 9150422816960100646942) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7449944167) (lf 127557509644348) (lf 7449944167) (lf 7449944167))) (node (node (lf 2080579607) (lf 3342661) (lf 936853181466918972) (lf 2080579607)) (node (lf 16443187349) (lf 92368641425448) (lf 16443187349) (lf 16443187349)) (node (lf 1062970472298815690) (lf 1117015864165466152) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 69826438291503) (lf 1044909887320457224) (lf 69826438291503) (lf 69826438291503))) (node (node (lf 1351843) (lf 3506553) (lf 1351843) (lf 1351843)) (node (lf 34638710399027) (lf 954876380364570702) (lf 34638710399027) (lf 34638710399027)) (node (lf 778329) (lf 1008916279371300910) (lf 778329) (lf 778329)) (node (lf 16712130791) (lf 130849266073612) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 9597689991) (lf 70927023808577) (lf 1062939679261163556) (lf 9597689991)) (node (lf 90067113590792198824411146) (lf 864785697394393132) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 4362592305) (lf 7822347312344609701912) (lf 4362592305) (lf 4362592305)) (node (lf 1153045214564942040) (lf 1117015866581385292) (lf 1153045214564942040) (lf 1153045214564942040))) (node (node (lf 96217938927759) (lf 3162407) (lf 101159096746032) (lf 96217938927759)) (node (lf 91277957943850287122137102) (lf 136354475827320) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 110514274869385) (lf 918821193724297246) (lf 110514274869385) (lf 110514274869385)) (node (lf 66527500509225) (lf 74770817318920) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 3825410069) (lf 3539279) (lf 1071986461069115452) (lf 3825410069)) (node (lf 101717107957927) (lf 864786795630952494) (lf 101717107957927) (lf 101717107957927)) (node (lf 8781650092566125297862) (lf 9371729710346070769708) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485231) (lf 9445669789237164769288) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 15369281669) (lf 3539327) (lf 15369281669) (lf 15369281669)) (node (lf 1126002723126591642) (lf 6420178589958019465240) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1826967) (lf 9371810780636921724982) (lf 1826967) (lf 1826967)) (node (lf 113643749955258445950943320) (lf 140746078781452) (lf 113643749955258445950943320) (lf 113643749955258445950943320)))) (node (node (node (lf 84122371432583) (lf 3227907) (lf 1071947978161651750) (lf 84122371432583)) (node (lf 8633913991695749628042) (lf 1144021519413788718) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 140750441922744) (lf 7822176178857304195102) (lf 140750441922744) (lf 140750441922744)) (node (lf 1925351) (lf 882780299325898760) (lf 1925351) (lf 1925351))) (node (node (lf 9731948680) (lf 3244337) (lf 1044939574134423600) (lf 9731948680)) (node (lf 26941189365801) (lf 918817896531591192) (lf 26941189365801) (lf 26941189365801)) (node (lf 8560262142083443753096) (lf 9150359772062875484200) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15638012073) (lf 6567788562548890320904) (lf 15638012073) (lf 15638012073))) (node (node (lf 1269899) (lf 3318163) (lf 9445831951809099235396) (lf 1269899)) (node (lf 35737953558553) (lf 100065222819894) (lf 35737953558553) (lf 35737953558553)) (node (lf 14027448465) (lf 1008911881190506540) (lf 14027448465) (lf 14027448465)) (node (lf 140753462198480) (lf 90163174998028) (lf 140753462198480) (lf 140753462198480))) (node (node (lf 127005875364007) (lf 15033720976) (lf 127005875364007) (lf 127005875364007)) (node (lf 35738356211743) (lf 6420241640352802766872) (lf 35738356211743) (lf 35738356211743)) (node (lf 15101272265) (lf 9150449853951027707962) (lf 15101272265) (lf 15101272265)) (node (lf 9445854497302812229816) (lf 855761998687109134) (lf 9445854497302812229816) (lf 9445854497302812229816)))))) (node (node (node (node (node (lf 90119) (lf 8523849851) (lf 1044913185855340558) (lf 90119)) (node (lf 8486285992611741450374) (lf 9664692291) (lf 8486285992611741450374) (lf 8486285992611741450374)) (node (lf 34638576148527) (lf 7527046284777389129752) (lf 34638576148527) (lf 34638576148527)) (node (lf 16711884953) (lf 9371864826031473524794) (lf 16711884953) (lf 16711884953))) (node (node (lf 110512261111943) (lf 3350935) (lf 7010591501604692099110) (lf 110512261111943)) (node (lf 59926672416811) (lf 878307492936286266) (lf 59926672416811) (lf 59926672416811)) (node (lf 581699) (lf 6715389548831227346974) (lf 581699) (lf 581699)) (node (lf 1925283) (lf 14160363532) (lf 1925283) (lf 1925283))) (node (node (lf 13959831688) (lf 3195187) (lf 1044942872669356080) (lf 13959831688)) (node (lf 11215908654132681343016) (lf 83572548403224) (lf 11215908654132681343016) (lf 11215908654132681343016)) (node (lf 13893214411) (lf 9150368779262130241576) (lf 13893214411) (lf 13893214411)) (node (lf 7315742763) (lf 8707610875103090622472) (lf 7315742763) (lf 7315742763))) (node (node (lf 12550627475) (lf 3260771) (lf 12550627475) (lf 12550627475)) (node (lf 35737953443865) (lf 927843787484020794) (lf 35737953443865) (lf 35737953443865)) (node (lf 123709085556881) (lf 1008916279237083180) (lf 123709085556881) (lf 123709085556881)) (node (lf 7986896947) (lf 1062939679260966924) (lf 7986896947) (lf 7986896947)))) (node (node (node (lf 1335443) (lf 114852675792889672658419804) (lf 7674728321559367811092) (lf 1335443)) (node (lf 57727649128485) (lf 878297595452440606) (lf 57727649128485) (lf 57727649128485)) (node (lf 140200686117047) (lf 9150404799263056248856) (lf 140200686117047) (lf 140200686117047)) (node (lf 2056415) (lf 918839885421969472) (lf 2056415) (lf 2056415))) (node (node (lf 1006739467) (lf 3162383) (lf 9002866883166711824422) (lf 1006739467)) (node (lf 59927477723149) (lf 105561438289955) (lf 59927477723149) (lf 59927477723149)) (node (lf 1630279) (lf 9371729702649489375262) (lf 1630279) (lf 1630279)) (node (lf 15906709733) (lf 122606686961702) (lf 15906709733) (lf 15906709733))) (node (node (lf 10268876933) (lf 3195197) (lf 1044936275599523896) (lf 10268876933)) (node (lf 16308986035) (lf 774711504548495400) (lf 16308986035) (lf 16308986035)) (node (lf 100344827939109294114897932) (lf 7822284270745919422504) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 13429720636300764741676) (lf 1098953083654111240) (lf 13429720636300764741676) (lf 13429720636300764741676))) (node (node (lf 999903581552459926) (lf 3342703) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12953526425) (lf 954873081829687368) (lf 12953526425) (lf 12953526425)) (node (lf 102762974726248130400632852) (lf 9372062976718496792620) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16712114419) (lf 1062942977795899404) (lf 16712114419) (lf 16712114419)))) (node (node (node (lf 13221568645) (lf 140204578889919) (lf 882795691481890852) (lf 13221568645)) (node (lf 128104447385737) (lf 1144021518340046878) (lf 128104447385737) (lf 128104447385737)) (node (lf 9371810785588751548574) (lf 9371810764144247308312) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 1810645) (lf 1008918480139419720) (lf 1810645) (lf 1810645))) (node (node (lf 43433863667727) (lf 3473695) (lf 936842186350624810) (lf 43433863667727)) (node (lf 34637904994319) (lf 1144026468625399884) (lf 34637904994319) (lf 34637904994319)) (node (lf 44535120453641) (lf 7600923336363444011038) (lf 44535120453641) (lf 44535120453641)) (node (lf 6912794663) (lf 130856849883196) (lf 6912794663) (lf 6912794663))) (node (node (lf 10671562903) (lf 3424585) (lf 936856480001851452) (lf 10671562903)) (node (lf 134152365310100) (lf 864785696119324716) (lf 134152365310100) (lf 134152365310100)) (node (lf 61028197556295) (lf 1144006672785571880) (lf 61028197556295) (lf 61028197556295)) (node (lf 13503584176538449985582) (lf 7231979435594699227144) (lf 13503584176538449985582) (lf 13503584176538449985582))) (node (node (lf 10773096719422698307588) (lf 3391869) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 32439015923739) (lf 123159530569812) (lf 32439015923739) (lf 32439015923739)) (node (lf 581655) (lf 1117015864568119342) (lf 581655) (lf 581655)) (node (lf 17114783927) (lf 882806686598234124) (lf 17114783927) (lf 17114783927)))) (node (node (node (lf 11208351879) (lf 17249067233) (lf 9445588739837034741796) (lf 11208351879)) (node (lf 96218878664843) (lf 123158389948460) (lf 96218878664843) (lf 96218878664843)) (node (lf 4362575921) (lf 9150539907251877609496) (lf 4362575921) (lf 4362575921)) (node (lf 942181) (lf 1144026463994871884) (lf 942181) (lf 942181))) (node (node (lf 96217938911367) (lf 3326247) (lf 1098979471933243440) (lf 96217938911367)) (node (lf 131404458746027) (lf 139653010448510) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107668906181) (lf 9150539910550412492830) (lf 128107668906181) (lf 128107668906181)) (node (lf 13282196222757233557544) (lf 9445372551661757775880) (lf 13282196222757233557544) (lf 13282196222757233557544))) (node (node (lf 119309428007061) (lf 3473749) (lf 1153055653616320572) (lf 119309428007061)) (node (lf 135802102669479) (lf 1116988374764159022) (lf 135802102669479) (lf 135802102669479)) (node (lf 1712209) (lf 819749698503360556) (lf 1712209) (lf 1712209)) (node (lf 17248936173) (lf 747675606019325964) (lf 17248936173) (lf 17248936173))) (node (node (lf 88858040197222780681601030) (lf 107212988088350) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723839311917) (lf 7822131139562495524888) (lf 68723839311917) (lf 68723839311917)) (node (lf 1777753) (lf 1117015865104990262) (lf 1777753) (lf 1777753)) (node (lf 113643749955257345633878072) (lf 1062977062656868364) (lf 113643749955257345633878072) (lf 113643749955257345633878072))))) (node (node (node (node (lf 548875) (lf 17114816755) (lf 9445588727742406836238) (lf 548875)) (node (lf 26940786663461) (lf 878288798956634136) (lf 26940786663461) (lf 26940786663461)) (node (lf 69823216705583) (lf 9150359763266782461976) (lf 69823216705583) (lf 69823216705583)) (node (lf 1007709) (lf 123157785575482) (lf 1007709) (lf 1007709))) (node (node (lf 92919001325701) (lf 3358983) (lf 9002839861568947552294) (lf 92919001325701)) (node (lf 33538124898317) (lf 1116999922454822970) (lf 33538124898317) (lf 33538124898317)) (node (lf 1613893) (lf 7822194193255813709854) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 765690007548936206) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403094675) (lf 3359031) (lf 1062963868517138480) (lf 10403094675)) (node (lf 1369129474381414440) (lf 783713206245113886) (lf 1369129474381414440) (lf 1369129474381414440)) (node (lf 13893197963) (lf 7084369471799921393704) (lf 13893197963) (lf 13893197963)) (node (lf 15906726059) (lf 765686707470549000) (lf 15906726059) (lf 15906726059))) (node (node (lf 14765211796) (lf 3211625) (lf 14765211796) (lf 14765211796)) (node (lf 11511056563710617518104) (lf 102264246075450) (lf 11511056563710617518104) (lf 11511056563710617518104)) (node (lf 14027399313) (lf 7822338316140471222316) (lf 14027399313) (lf 14027399313)) (node (lf 16577880243) (lf 828753594659684364) (lf 16577880243) (lf 16577880243)))) (node (node (node (lf 872488965) (lf 114852565098911132447113276) (lf 7010510435711887654948) (lf 872488965)) (node (lf 57728186064937) (lf 878307491057238046) (lf 57728186064937) (lf 57728186064937)) (node (lf 105015911309487) (lf 7527109335172172431384) (lf 105015911309487) (lf 105015911309487)) (node (lf 2056395) (lf 927847084676726848) (lf 2056395) (lf 2056395))) (node (node (lf 11476885643) (lf 3227925) (lf 801734195516145706) (lf 11476885643)) (node (lf 129753983303844) (lf 927851487487967304) (lf 129753983303844) (lf 129753983303844)) (node (lf 98531217785703672605851654) (lf 1008906382692761630) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16443613413) (lf 122608297689136) (lf 16443613413) (lf 16443613413))) (node (node (lf 117108257235077) (lf 3350935) (lf 8707718987882426777656) (lf 117108257235077)) (node (lf 12416606357) (lf 864783497096069160) (lf 12416606357) (lf 12416606357)) (node (lf 121510062301381) (lf 9150485872852442087464) (lf 121510062301381) (lf 121510062301381)) (node (lf 15906676941) (lf 828737102253850632) (lf 15906676941) (lf 15906676941))) (node (node (lf 4362330137) (lf 3309941) (lf 4362330137) (lf 4362330137)) (node (lf 16711622809) (lf 1144024266179592264) (lf 16711622809) (lf 16711622809)) (node (lf 134705007206549) (lf 1008906383766503470) (lf 134705007206549) (lf 134705007206549)) (node (lf 2023543) (lf 97859890708492) (lf 2023543) (lf 2023543)))) (node (node (node (lf 1105927) (lf 9445881521099733975230) (lf 1098968476816900132) (lf 1105927)) (node (lf 1044928033423917192) (lf 927848736896958504) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 1581121) (lf 900803496679899160) (lf 1581121) (lf 1581121)) (node (lf 778271) (lf 123158725099592) (lf 778271) (lf 778271))) (node (node (lf 9961593105864873598982) (lf 3277089) (lf 1098971775351881770) (lf 9961593105864873598982)) (node (lf 61026049810471) (lf 1117005970372755534) (lf 61026049810471) (lf 61026049810471)) (node (lf 57729259970569) (lf 1008916278297559070) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638257831) (lf 140751649374268) (lf 15638257831) (lf 15638257831))) (node (node (lf 12282159251) (lf 3391821) (lf 1153029265336860732) (lf 12282159251)) (node (lf 31339772796967) (lf 954857688666898476) (lf 31339772796967) (lf 31339772796967)) (node (lf 100949364644900102929465414) (lf 7379481350381815316524) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 16040943791) (lf 8560172030501967134728) (lf 16040943791) (lf 16040943791))) (node (node (lf 11611218085) (lf 3539325) (lf 11611218085) (lf 11611218085)) (node (lf 105015911211163) (lf 136354475409528) (lf 105015911211163) (lf 105015911211163)) (node (lf 1827033) (lf 7084387493895012302902) (lf 1827033) (lf 1827033)) (node (lf 70926621139061) (lf 104457765879820) (lf 70926621139061) (lf 70926621139061)))) (node (node (node (lf 7305658333200028598407) (lf 17249018049) (lf 7231889380094826070054) (lf 7305658333200028598407)) (node (lf 102816082649227) (lf 918841538044854318) (lf 102816082649227) (lf 102816082649227)) (node (lf 70922862534705) (lf 123155503874072) (lf 70922862534705) (lf 70922862534705)) (node (lf 942187) (lf 123159530405972) (lf 942187) (lf 942187))) (node (node (lf 6420178585566483398790) (lf 3244331) (lf 114354578489392) (lf 6420178585566483398790)) (node (lf 131403384938639) (lf 756688309945958424) (lf 131403384938639) (lf 131403384938639)) (node (lf 128107132035209) (lf 123155906527262) (lf 128107132035209) (lf 128107132035209)) (node (lf 136904835915945) (lf 738665108900970504) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 7969822186296669536392) (lf 3424599) (lf 9445615775728450175038) (lf 7969822186296669536392)) (node (lf 9076653869361651925158) (lf 864791193677463606) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 123709085573325) (lf 1008908582655574060) (lf 123709085573325) (lf 123709085573325)) (node (lf 17248936145) (lf 1071934784021839884) (lf 17248936145) (lf 17248936145))) (node (node (lf 100617059377319) (lf 105562780491840) (lf 100617059377319) (lf 100617059377319)) (node (lf 1423205656265465900) (lf 6346436649659320827928) (lf 1423205656265465900) (lf 1423205656265465900)) (node (lf 8120901705) (lf 9372062982216054931510) (lf 8120901705) (lf 8120901705)) (node (lf 136905641238745) (lf 9445471634152094990350) (lf 136905641238745) (lf 136905641238745))))) (node (node (node (node (lf 1204357) (lf 16846250171) (lf 765693303735009300) (lf 1204357)) (node (lf 31339370061863) (lf 954852741401444376) (lf 31339370061863) (lf 31339370061863)) (node (lf 69823216672799) (lf 7822203197156533583896) (lf 69823216672799) (lf 69823216672799)) (node (lf 614427) (lf 1008916280579260480) (lf 614427) (lf 614427))) (node (node (lf 110512261243017) (lf 3293449) (lf 1062940778772791334) (lf 110512261243017)) (node (lf 26941055082509) (lf 927848738507571264) (lf 26941055082509) (lf 26941055082509)) (node (lf 97926681115943859833552900) (lf 9371720695450234617886) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258181) (lf 1004407180038225934) (lf 7047258181) (lf 7047258181))) (node (node (lf 46730922074131) (lf 3522871) (lf 1099008059235991600) (lf 46730922074131)) (node (lf 11289668611578869858322) (lf 900806796556959774) (lf 11289668611578869858322) (lf 11289668611578869858322)) (node (lf 59928551710789) (lf 9371765736944066543656) (lf 59928551710789) (lf 59928551710789)) (node (lf 9224444023324234301610) (lf 801715503818473480) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1302559) (lf 3178861) (lf 1302559) (lf 1302559)) (node (lf 12416639129) (lf 927847086018904128) (lf 12416639129) (lf 12416639129)) (node (lf 1745107) (lf 927836089560449068) (lf 1745107) (lf 1745107)) (node (lf 68727329415253) (lf 1098969576328445964) (lf 68727329415253) (lf 68727329415253)))) (node (node (node (lf 1409392645) (lf 115457138711704186634747998) (lf 765702099828031524) (lf 1409392645)) (node (lf 101716168335525) (lf 954870333990141982) (lf 101716168335525) (lf 101716168335525)) (node (lf 140200551866543) (lf 837753101896597528) (lf 140200551866543) (lf 140200551866543)) (node (lf 1810525) (lf 954868682440998976) (lf 1810525) (lf 1810525))) (node (node (lf 1207006482449645572) (lf 3408153) (lf 1044928579018031146) (lf 1207006482449645572)) (node (lf 1433647) (lf 1117002671837872200) (lf 1433647) (lf 1433647)) (node (lf 15503843527) (lf 7527109338470707314718) (lf 15503843527) (lf 15503843527)) (node (lf 16443547813) (lf 114354779979836) (lf 16443547813) (lf 16443547813))) (node (node (lf 1745045) (lf 3195205) (lf 8707800052675719594040) (lf 1745045)) (node (lf 16443138197) (lf 954855489643642920) (lf 16443138197) (lf 16443138197)) (node (lf 8707854109071898132676) (lf 1008919577503580200) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1067481769849749676) (lf 8707691939896383438856) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 319523) (lf 3424633) (lf 319523) (lf 319523)) (node (lf 136901614182553) (lf 1117004867438575692) (lf 136901614182553) (lf 136901614182553)) (node (lf 9003002018649834406036) (lf 7527136368864564609070) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 8523800631) (lf 114354578391052) (lf 8523800631) (lf 8523800631)))) (node (node (node (lf 2617368583) (lf 2105473) (lf 882795691481989156) (lf 2617368583)) (node (lf 32438747504683) (lf 1144006675268616232) (lf 32438747504683) (lf 32438747504683)) (node (lf 70922862583869) (lf 9150503878454858579992) (lf 70922862583869) (lf 70922862583869)) (node (lf 1826975) (lf 1008922878454431820) (lf 1826975) (lf 1826975))) (node (node (lf 87420906365063) (lf 3227941) (lf 8560226092389193351210) (lf 87420906365063)) (node (lf 61026049777679) (lf 123159530987604) (lf 61026049777679) (lf 61026049777679)) (node (lf 99135754527527676485877768) (lf 7822338308443889827870) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 9076870068535266164902) (lf 1153025966802100286) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1253401) (lf 3440975) (lf 1062977062656868412) (lf 1253401)) (node (lf 93696104730989123407855654) (lf 1144008873016803372) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 114912858300559) (lf 1008901985585709100) (lf 114912858300559) (lf 114912858300559)) (node (lf 17114718415) (lf 8707800026287440527368) (lf 17114718415) (lf 17114718415))) (node (node (lf 15369314469) (lf 3441023) (lf 15369314469) (lf 15369314469)) (node (lf 1126004372998078634) (lf 1144050654458658936) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 2023635) (lf 7822284278442500816950) (lf 2023635) (lf 2023635)) (node (lf 66528306077753) (lf 129749620326412) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 9740205152082650513412) (lf 3187075) (lf 882796790993518630) (lf 9740205152082650513412)) (node (lf 8633913991695816810658) (lf 1116999921649516590) (lf 8633913991695816810658) (lf 8633913991695816810658)) (node (lf 141300197744825) (lf 1143997876692549656) (lf 141300197744825) (lf 141300197744825)) (node (lf 1990885) (lf 139653010145404) (lf 1990885) (lf 1990885))) (node (node (lf 7600842271574581174406) (lf 3506479) (lf 134148203708464) (lf 7600842271574581174406)) (node (lf 1071952929991475342) (lf 837753103238774808) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 8560226109437932765320) (lf 7084324435803647606824) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 136904835899561) (lf 9445471630853560107016) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 3959676955) (lf 3391835) (lf 9445804926912800079934) (lf 3959676955)) (node (lf 9076653868811560468630) (lf 954863186225037366) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 114912858284177) (lf 7379562415175108132908) (lf 114912858284177) (lf 114912858284177)) (node (lf 17248886993) (lf 81367887151116) (lf 17248886993) (lf 17248886993))) (node (node (lf 127005875314855) (lf 116559172468820) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738356244511) (lf 7822176175558769311768) (lf 35738356244511) (lf 35738356244511)) (node (lf 14564368585) (lf 7600923351756606799930) (lf 14564368585) (lf 14564368585)) (node (lf 136904835801273) (lf 9445480641351349747726) (lf 136904835801273) (lf 136904835801273))))) (node (node (node (node (lf 1335431) (lf 70926889558077) (lf 1062930883168043028) (lf 1335431)) (node (lf 57728185999399) (lf 1116999920173121560) (lf 57728185999399) (lf 57728185999399)) (node (lf 106115691405471) (lf 6863008534118911098904) (lf 106115691405471) (lf 106115691405471)) (node (lf 1810643) (lf 7600977398250670227520) (lf 1810643) (lf 1810643))) (node (node (lf 7379454317793297612932) (lf 3244301) (lf 7231979452087373643814) (lf 7379454317793297612932)) (node (lf 59926672416781) (lf 123158188548160) (lf 59926672416781) (lf 59926672416781)) (node (lf 7822338331541218279556) (lf 7379481342685233922078) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315693605) (lf 116009482977316) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268876947) (lf 3391803) (lf 1153019369732145202) (lf 10268876947)) (node (lf 12550856883) (lf 123155906691102) (lf 12550856883) (lf 12550856883)) (node (lf 59928820162573) (lf 9371783751342576058408) (lf 59928820162573) (lf 59928820162573)) (node (lf 68726792429645) (lf 882780298319101960) (lf 68726792429645) (lf 68726792429645))) (node (node (lf 86441664369572064459407374) (lf 3309933) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 101717107875993) (lf 105562780958784) (lf 101717107875993) (lf 101717107875993)) (node (lf 1744981) (lf 1117015864433901612) (lf 1744981) (lf 1744981)) (node (lf 13724936103172250681444) (lf 828755793682972684) (lf 13724936103172250681444) (lf 13724936103172250681444)))) (node (node (node (lf 4630683653) (lf 115457101795695841518534718) (lf 9445498667844487168036) (lf 4630683653)) (node (lf 128105521160359) (lf 123158389833758) (lf 128105521160359) (lf 128105521160359)) (node (lf 140200551833759) (lf 7822284261949826400280) (lf 140200551833759) (lf 140200551833759)) (node (lf 15101305045) (lf 1144037463540351040) (lf 15101305045) (lf 15101305045))) (node (node (lf 1207006484530044932) (lf 3522841) (lf 1153014971685535786) (lf 1207006484530044932)) (node (lf 61026184060971) (lf 123158993854540) (lf 61026184060971) (lf 61026184060971)) (node (lf 1646665) (lf 837756400431480862) (lf 1646665) (lf 1646665)) (node (lf 7047274567) (lf 129749620514876) (lf 7047274567) (lf 7047274567))) (node (node (lf 3691192343) (lf 3211591) (lf 1044939574134423612) (lf 3691192343)) (node (lf 16443023509) (lf 1144006673993547816) (lf 16443023509) (lf 16443023509)) (node (lf 1062970472097464516) (lf 123156577615912) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 61029808201775) (lf 1062924286098374664) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 1368227) (lf 3539321) (lf 1368227) (lf 1368227)) (node (lf 34638710399019) (lf 123159127916622) (lf 34638710399019) (lf 34638710399019)) (node (lf 974937) (lf 1008918478394589230) (lf 974937) (lf 974937)) (node (lf 16712130743) (lf 134148203610124) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 10134560903) (lf 70926889590849) (lf 1098968476816998436) (lf 10134560903)) (node (lf 90068884532267570048622626) (lf 878307491996762156) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 70922862583857) (lf 1008919576429838360) (lf 70922862583857) (lf 70922862583857)) (node (lf 1153045214564942032) (lf 123158993535052) (lf 1153045214564942032) (lf 1153045214564942032))) (node (node (lf 113810124972175) (lf 3211559) (lf 855785088431358000) (lf 113810124972175)) (node (lf 105015105904807) (lf 15033401379) (lf 105015105904807) (lf 105015105904807)) (node (lf 114912455614601) (lf 9371864810638310735902) (lf 114912455614601) (lf 114912455614601)) (node (lf 13282196222757368004680) (lf 936823494652559368) (lf 13282196222757368004680) (lf 13282196222757368004680))) (node (node (lf 3825410057) (lf 3211601) (lf 1099008059235991612) (lf 3825410057)) (node (lf 105015777091751) (lf 900815592649981998) (lf 105015777091751) (lf 105015777091751)) (node (lf 8191291231262545068174) (lf 7084369473998944649260) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 140203773452463) (lf 9003056017858387312648) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 8412490009117514285188) (lf 89620399390744) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 9224227823600260169882) (lf 6862900447727854010392) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2023623) (lf 1008916279908171830) (lf 2023623) (lf 2023623)) (node (lf 113643749955258445950943288) (lf 1153025966801928204) (lf 113643749955258445950943288) (lf 113643749955258445950943288)))) (node (node (node (lf 92918464454791) (lf 3252619) (lf 1098969576328527910) (lf 92918464454791)) (node (lf 1417261) (lf 918841538581725238) (lf 1417261) (lf 1417261)) (node (lf 17181450430) (lf 1008898686111252510) (lf 17181450430) (lf 17181450430)) (node (lf 1990887) (lf 950373879711924232) (lf 1990887) (lf 1990887))) (node (node (lf 114358941237384) (lf 3260721) (lf 1062953972912341040) (lf 114358941237384)) (node (lf 35737416622125) (lf 927825095786348568) (lf 35737416622125) (lf 35737416622125)) (node (lf 1663051) (lf 774711503206318120) (lf 1663051) (lf 1663051)) (node (lf 136904835670185) (lf 6789149491433807593480) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 1532059) (lf 3514795) (lf 1532059) (lf 1532059)) (node (lf 66524816023607) (lf 1144014370574942262) (lf 66524816023607) (lf 66524816023607)) (node (lf 123709085556937) (lf 9150449846254446313516) (lf 123709085556937) (lf 123709085556937)) (node (lf 140753462165712) (lf 90163980304396) (lf 140753462165712) (lf 140753462165712))) (node (node (lf 127005338427527) (lf 15033565251) (lf 127005338427527) (lf 127005338427527)) (node (lf 69823350956087) (lf 6715389545532692463640) (lf 69823350956087) (lf 69823350956087)) (node (lf 16711950553) (lf 864793391358541882) (lf 16711950553) (lf 16711950553)) (node (lf 9187586568371679461560) (lf 1062927584633159694) (lf 9187586568371679461560) (lf 9187586568371679461560)))))) (node (node (node (node (node (lf 155655) (lf 8389615675) (lf 1062927584633257998) (lf 155655)) (node (lf 8486322021408760414342) (lf 13087408252) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 34638576148511) (lf 7600833261072361553944) (lf 34638576148511) (lf 34638576148511)) (node (lf 9150593986187708924056) (lf 9371873833230728282170) (lf 9150593986187708924056) (lf 9150593986187708924056))) (node (node (lf 84122371432581) (lf 3482023) (lf 7231952430489609371686) (lf 84122371432581)) (node (lf 33538124898341) (lf 927848738104918074) (lf 33538124898341) (lf 33538124898341)) (node (lf 1614019) (lf 6862963501421172195358) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 14965669900) (lf 1990851) (lf 1990851))) (node (node (lf 1204243) (lf 3227955) (lf 1062957271447273520) (lf 1204243)) (node (lf 1369121227842879528) (lf 1143997877900525592) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 15772262603) (lf 783718702461075496) (lf 15772262603) (lf 15772262603)) (node (lf 7449960491) (lf 9002758780282980319240) (lf 7449960491) (lf 7449960491))) (node (node (lf 12550627467) (lf 3309923) (lf 12550627467) (lf 12550627467)) (node (lf 66524816023593) (lf 954865385248292922) (lf 66524816023593) (lf 66524816023593)) (node (lf 14027432081) (lf 9150485875051465343020) (lf 14027432081) (lf 14027432081)) (node (lf 16577896691) (lf 1098968476816801804) (lf 16577896691) (lf 16577896691)))) (node (node (node (lf 1597587) (lf 114852675792889672658419772) (lf 747687701318516772) (lf 1597587)) (node (lf 57728185999397) (lf 819744752982736926) (lf 57728185999397) (lf 57728185999397)) (node (lf 106115691307167) (lf 819738703387082776) (lf 106115691307167) (lf 106115691307167)) (node (lf 1826971) (lf 9371864829330008408128) (lf 1826971) (lf 1826971))) (node (node (lf 2885787659) (lf 3211535) (lf 8707745999584586399782) (lf 2885787659)) (node (lf 130303739125925) (lf 105561438314560) (lf 130303739125925) (lf 130303739125925)) (node (lf 5302198343) (lf 6863008537417445982238) (lf 5302198343) (lf 5302198343)) (node (lf 16443580645) (lf 1004407181648838694) (lf 16443580645) (lf 16443580645))) (node (node (lf 1253525) (lf 3244349) (lf 1062950674377441336) (lf 1253525)) (node (lf 133603213631667) (lf 783718703803252776) (lf 133603213631667) (lf 133603213631667)) (node (lf 114912724082885) (lf 1008911880922071080) (lf 114912724082885) (lf 114912724082885)) (node (lf 13429788191944442740780) (lf 1152996279987863560) (lf 13429788191944442740780) (lf 13429788191944442740780))) (node (node (lf 999903581552459918) (lf 3482023) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 16711688377) (lf 123158725263432) (lf 16711688377) (lf 16711688377)) (node (lf 102762974708232082422267924) (lf 1144008871808827436) (lf 102762974708232082422267924) (lf 102762974708232082422267924)) (node (lf 16712114405) (lf 1071950177184858124) (lf 16712114405) (lf 16712114405)))) (node (node (node (lf 11074183301) (lf 140204578824383) (lf 936838887815643172) (lf 11074183301)) (node (lf 128105521160329) (lf 819747502097350696) (lf 128105521160329) (lf 128105521160329)) (node (lf 9371810785588751483038) (lf 7822320290746845429784) (lf 9371810785588751483038) (lf 9371810785588751483038)) (node (lf 1810637) (lf 9371864833728054919240) (lf 1810637) (lf 1810637))) (node (node (lf 9961448981879698046982) (lf 3490079) (lf 1044928579018129450) (lf 9961448981879698046982)) (node (lf 61027123601455) (lf 954876383787122766) (lf 61027123601455) (lf 61027123601455)) (node (lf 57729259986953) (lf 7822284265248361283614) (lf 57729259986953) (lf 57729259986953)) (node (lf 16040927463) (lf 134154579509308) (lf 16040927463) (lf 16040927463))) (node (node (lf 10268893319) (lf 3457353) (lf 1044942872669356092) (lf 10268893319)) (node (lf 134152767963284) (lf 900814493138354220) (lf 134152767963284) (lf 134152767963284)) (node (lf 43435743043599) (lf 6715398563727063498796) (lf 43435743043599) (lf 43435743043599)) (node (lf 13503584176538181550126) (lf 7674701293364533772296) (lf 13503584176538181550126) (lf 13503584176538181550126))) (node (node (lf 10773348923201055662114) (lf 3416479) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 94905178124558541550665754) (lf 1117009265485086804) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 974871) (lf 123156980269102) (lf 974871) (lf 974871)) (node (lf 16577781943) (lf 936849882931986444) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 13355835527) (lf 17249067201) (lf 9445615761434799013924) (lf 13355835527)) (node (lf 129204361732267) (lf 1116999921515298860) (lf 129204361732267) (lf 129204361732267)) (node (lf 70922862567473) (lf 954846692208443416) (lf 70922862567473) (lf 70922862567473)) (node (lf 827427) (lf 1117015866715603022) (lf 827427) (lf 827427))) (node (node (lf 113810124955783) (lf 3457321) (lf 1153022668266995760) (lf 113810124955783)) (node (lf 131403384971407) (lf 139653010710654) (lf 131403384971407) (lf 131403384971407)) (node (lf 119310502109321) (lf 954849990743326750) (lf 119310502109321) (lf 119310502109321)) (node (lf 16712016103) (lf 666607515668217864) (lf 16712016103) (lf 16712016103))) (node (node (lf 828746454143238280) (lf 3490133) (lf 7674728344649111994430) (lf 828746454143238280)) (node (lf 105015642841255) (lf 95667176308782) (lf 105015642841255) (lf 105015642841255)) (node (lf 44535523156041) (lf 9371765739143089799212) (lf 44535523156041) (lf 44535523156041)) (node (lf 16040960209) (lf 78068546912268) (lf 16040960209) (lf 16040960209))) (node (node (lf 88859811120685952419553314) (lf 107213659177000) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 1423172670715281452) (lf 1008893188150378520) (lf 1423172670715281452) (lf 1423172670715281452)) (node (lf 5973385289) (lf 123157517140022) (lf 5973385289) (lf 5973385289)) (node (lf 141303956300009) (lf 1099008059235991564) (lf 141303956300009) (lf 141303956300009))))) (node (node (node (node (lf 77978150488493595035746308) (lf 17114816747) (lf 8781713106670514438158) (lf 77978150488493595035746308)) (node (lf 31338833174565) (lf 878304192119652376) (lf 31338833174565) (lf 31338833174565)) (node (lf 69823216705567) (lf 774702707113295896) (lf 69823216705567) (lf 69823216705567)) (node (lf 680011) (lf 1144037463137697850) (lf 680011) (lf 680011))) (node (node (lf 92919001391241) (lf 3178761) (lf 882796790993616934) (lf 92919001391241)) (node (lf 59927477723179) (lf 900827140743299136) (lf 59927477723179) (lf 59927477723179)) (node (lf 46734412161093) (lf 1008900885134540830) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 78070896001038) (lf 1876069) (lf 1876069))) (node (node (lf 12013707411) (lf 3408183) (lf 1062977062656868400) (lf 12013707411)) (node (lf 1466419) (lf 819742003264143390) (lf 1466419) (lf 1466419)) (node (lf 8634004080183119200394) (lf 7822239234749645635624) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 16040943787) (lf 7231889363602151653384) (lf 16040943787) (lf 16040943787))) (node (node (lf 1802394) (lf 3228009) (lf 1802394) (lf 1802394)) (node (lf 11511308769138242404392) (lf 1144016569598197818) (lf 11511308769138242404392) (lf 11511308769138242404392)) (node (lf 15101206673) (lf 1008918478260371500) (lf 15101206673) (lf 15101206673)) (node (lf 9224480056519836713138) (lf 91263491948556) (lf 9224480056519836713138) (lf 9224480056519836713138)))) (node (node (node (lf 1409359877) (lf 114852675792886373586534460) (lf 8560036937906308562980) (lf 1409359877)) (node (lf 57727649128457) (lf 918841536971112478) (lf 57727649128457) (lf 57727649128457)) (node (lf 105015911309471) (lf 7822257240352062128152) (lf 105015911309471) (lf 105015911309471)) (node (lf 1663131) (lf 9371873836529263165504) (lf 1663131) (lf 1663131))) (node (node (lf 13624500363) (lf 3293461) (lf 93462515286058) (lf 13624500363)) (node (lf 15839109290) (lf 954873085252239432) (lf 15839109290) (lf 15839109290)) (node (lf 13893181639) (lf 9371765731446508404766) (lf 13893181639) (lf 13893181639)) (node (lf 15906676933) (lf 130856849883184) (lf 15906676933) (lf 15906676933))) (node (node (lf 14295441557) (lf 3375425) (lf 7674728341350577111096) (lf 14295441557)) (node (lf 16443187379) (lf 900812294115098664) (lf 16443187379) (lf 16443187379)) (node (lf 130306155323589) (lf 1008918477991936040) (lf 130306155323589) (lf 130306155323589)) (node (lf 15906676909) (lf 7231952413996934955016) (lf 15906676909) (lf 15906676909))) (node (node (lf 19327598616) (lf 3252619) (lf 19327598616) (lf 19327598616)) (node (lf 106115288604825) (lf 927853683088670796) (lf 106115288604825) (lf 106115288604825)) (node (lf 134704470204565) (lf 7084387489496965791790) (lf 134704470204565) (lf 134704470204565)) (node (lf 8523817079) (lf 101158828245004) (lf 8523817079) (lf 8523817079)))) (node (node (node (lf 1006706695) (lf 9445881521099197104318) (lf 1153011673150652452) (lf 1006706695)) (node (lf 1044936279962468488) (lf 123156577935400) (lf 1044936279962468488) (lf 1044936279962468488)) (node (lf 35738356260921) (lf 9371846792941266337816) (lf 35738356260921) (lf 35738356260921)) (node (lf 1843423) (lf 1144037464077221960) (lf 1843423) (lf 1843423))) (node (node (lf 87420906365067) (lf 3293473) (lf 1153014971685634090) (lf 87420906365067)) (node (lf 61027123585067) (lf 113262784905294) (lf 61027123585067) (lf 61027123585067)) (node (lf 57729796874249) (lf 9150485867354883948574) (lf 57729796874249) (lf 57729796874249)) (node (lf 16040911015) (lf 140746079068220) (lf 16040911015) (lf 16040911015))) (node (node (lf 10671546503) (lf 3457357) (lf 1044949469739221052) (lf 10671546503)) (node (lf 34638441930791) (lf 123156846215212) (lf 34638441930791) (lf 34638441930791)) (node (lf 100948774286038799349235726) (lf 7527055302971760164908) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 17114718439) (lf 8707745983091911983112) (lf 17114718439) (lf 17114718439))) (node (node (lf 95119098552453) (lf 3359103) (lf 95119098552453) (lf 95119098552453)) (node (lf 138001528610987) (lf 15033565308) (lf 138001528610987) (lf 138001528610987)) (node (lf 1777863) (lf 1008908583326662710) (lf 1777863) (lf 1777863)) (node (lf 70926621139049) (lf 107756703416332) (lf 70926621139049) (lf 70926621139049)))) (node (node (node (lf 1122313) (lf 141303956119745) (lf 828753594659766310) (lf 1122313)) (node (lf 129205167055019) (lf 954870335063883822) (lf 129205167055019) (lf 129205167055019)) (node (lf 8657575993) (lf 1144037460855996440) (lf 8657575993) (lf 8657575993)) (node (lf 106994141370981130044981282) (lf 1144037464882528340) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 7600770206283894702214) (lf 3309867) (lf 127550328635440) (lf 7600770206283894702214)) (node (lf 131404458745999) (lf 774702708455473176) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107668906121) (lf 1144037461258649630) (lf 128107668906121) (lf 128107668906121)) (node (lf 16712016101) (lf 738665109706276872) (lf 16712016101) (lf 16712016101))) (node (node (lf 972878684850667656) (lf 3473751) (lf 8560226103384309628990) (lf 972878684850667656)) (node (lf 9076653869361651925142) (lf 900819990696493110) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 14027448525) (lf 9150422824656682041388) (lf 14027448525) (lf 14027448525)) (node (lf 17248919785) (lf 1152999578522468364) (lf 17248919785) (lf 17248919785))) (node (node (lf 96218610196615) (lf 107215269789760) (lf 96218610196615) (lf 96218610196615)) (node (lf 1564735) (lf 6715371531134182948888) (lf 1564735) (lf 1564735)) (node (lf 5973286937) (lf 1144014369366966326) (lf 5973286937) (lf 5973286937)) (node (lf 136905641238713) (lf 747675607495917582) (lf 136905641238713) (lf 136905641238713))))) (node (node (node (node (lf 1597573) (lf 1144052310303654074) (lf 765693304540315668) (lf 1597573)) (node (lf 26940786663433) (lf 954870333587488792) (lf 26940786663433) (lf 26940786663433)) (node (lf 69823216607263) (lf 1008901984243531800) (lf 69823216607263) (lf 69823216607263)) (node (lf 1007643) (lf 9150485886046581620800) (lf 1007643) (lf 1007643))) (node (node (lf 6198790635083801870468) (lf 3326217) (lf 1071947978161750054) (lf 6198790635083801870468)) (node (lf 59926672416805) (lf 954868685058244672) (lf 59926672416805) (lf 59926672416805)) (node (lf 117111478853765) (lf 6715398556030482104350) (lf 117111478853765) (lf 117111478853765)) (node (lf 7047258149) (lf 1071979316391034894) (lf 7047258149) (lf 7047258149))) (node (node (lf 46730922074117) (lf 3178809) (lf 1153051255569743920) (lf 46730922074117)) (node (lf 11289920815357227327522) (lf 918821195066474526) (lf 11289920815357227327522) (lf 11289920815357227327522)) (node (lf 59928551710733) (lf 7822257249148155150376) (lf 59928551710733) (lf 59928551710733)) (node (lf 1941613) (lf 828737101985349640) (lf 1941613) (lf 1941613))) (node (node (lf 4228112411) (lf 3195245) (lf 4228112411) (lf 4228112411)) (node (lf 16711622839) (lf 954868683783176256) (lf 16711622839) (lf 16711622839)) (node (lf 1728707) (lf 1008922876306948140) (lf 1728707) (lf 1728707)) (node (lf 68727597867093) (lf 1153012772662198284) (lf 68727597867093) (lf 68727597867093)))) (node (node (node (lf 2483134469) (lf 115457138711704186634616894) (lf 765702100633337892) (lf 2483134469)) (node (lf 92919941079177) (lf 123155905798174) (lf 92919941079177) (lf 92919941079177)) (node (lf 140200551866527) (lf 9371783742546483036184) (lf 140200551866527) (lf 140200551866527)) (node (lf 6241820749) (lf 9371900858127027437632) (lf 6241820749) (lf 6241820749))) (node (node (lf 9887797121270128132100) (lf 3424537) (lf 1062942977795948586) (lf 9887797121270128132100)) (node (lf 26941189349415) (lf 109964250021960) (lf 26941189349415) (lf 26941189349415)) (node (lf 13893165191) (lf 7822257243650597011486) (lf 13893165191) (lf 13893165191)) (node (lf 15369543845) (lf 122609505796156) (lf 15369543845) (lf 15369543845))) (node (node (lf 14295408773) (lf 3227973) (lf 9445669815625443835960) (lf 14295408773)) (node (lf 12416491669) (lf 123156577779752) (lf 12416491669) (lf 12416491669)) (node (lf 990906280989769924) (lf 9150512894450206359592) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1957999) (lf 882780298319200264) (lf 1957999) (lf 1957999))) (node (node (lf 352291) (lf 3449251) (lf 352291) (lf 352291)) (node (lf 9150449853405433495704) (lf 112159850725452) (lf 9150449853405433495704) (lf 9150449853405433495704)) (node (lf 9002984002601856041108) (lf 1008911881324724270) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16712130803) (lf 127550328537100) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 4765048839) (lf 70927023841401) (lf 936838887815741476) (lf 4765048839)) (node (lf 32438747488267) (lf 878301994438541356) (lf 32438747488267) (lf 32438747488267)) (node (lf 35738356228145) (lf 918817895189413912) (lf 35738356228145) (lf 35738356228145)) (node (lf 9445746397716005191888) (lf 9150539935839179931724) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 96216999387271) (lf 3309861) (lf 9445795908718429044778) (lf 96216999387271)) (node (lf 61027123585039) (lf 136354475565176) (lf 61027123585039) (lf 61027123585039)) (node (lf 99135754527527676485861384) (lf 1008918477320847390) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 1908841) (lf 74770012012552) (lf 1908841) (lf 1908841))) (node (node (lf 31337759301653) (lf 3457359) (lf 1071984262045827132) (lf 31337759301653)) (node (lf 93696104730989123407855638) (lf 819750799357165614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 114912858267791) (lf 9150368781461153497132) (lf 114912858267791) (lf 114912858267791)) (node (lf 17114718383) (lf 8781587002582412951560) (lf 17114718383) (lf 17114718383))) (node (node (lf 11611185285) (lf 3473791) (lf 11611185285) (lf 11611185285)) (node (lf 1126004372998078618) (lf 139647641436284) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 1728663) (lf 1008911881861595190) (lf 1728663) (lf 1728663)) (node (lf 70926621024313) (lf 130849266171916) (lf 70926621024313) (lf 70926621024313)))) (node (node (node (lf 9740205152083657170950) (lf 3195139) (lf 1044926379994775590) (lf 9740205152083657170950)) (node (lf 8633859947400709554314) (lf 95665833664558) (lf 8633859947400709554314) (lf 8633859947400709554314)) (node (lf 12953567416) (lf 6346436652957855711262) (lf 12953567416) (lf 12953567416)) (node (lf 1876163) (lf 116007604027400) (lf 1876163) (lf 1876163))) (node (node (lf 7600842271574514024582) (lf 3178801) (lf 140746078781488) (lf 7600842271574514024582)) (node (lf 1071961176664260750) (lf 864774701003046936) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 8560262138234951729288) (lf 7822194198753371848744) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16712016073) (lf 6272640657369000624136) (lf 16712016073) (lf 16712016073))) (node (node (lf 1302683) (lf 3440987) (lf 9002947964452679057476) (lf 1302683)) (node (lf 1515577) (lf 123157517303862) (lf 1515577) (lf 1515577)) (node (lf 15101206735) (lf 7527136367765052981292) (lf 15101206735) (lf 15101206735)) (node (lf 140753462198504) (lf 1062930883167813644) (lf 140753462198504) (lf 140753462198504))) (node (node (lf 127004935774343) (lf 116561319952468) (lf 127004935774343) (lf 127004935774343)) (node (lf 69823350956091) (lf 1008898685708599320) (lf 69823350956091) (lf 69823350956091)) (node (lf 16711885013) (lf 7822284280641524072506) (lf 16711885013) (lf 16711885013)) (node (lf 9445854497302812360920) (lf 765690006005432334) (lf 9445854497302812360920) (lf 9445854497302812360920))))) (node (node (node (node (lf 1597575) (lf 70926889492541) (lf 855765297222090772) (lf 1597575)) (node (lf 57727112241161) (lf 89620399226904) (lf 57727112241161) (lf 57727112241161)) (node (lf 140200686117051) (lf 7527091320773662916632) (lf 140200686117051) (lf 140200686117051)) (node (lf 1810635) (lf 7822338327135587500096) (lf 1810635) (lf 1810635))) (node (node (lf 7379454317793767399558) (lf 3260685) (lf 8560145025396877279270) (lf 7379454317793767399558)) (node (lf 33538124849165) (lf 123158187761728) (lf 33538124849165) (lf 33538124849165)) (node (lf 8412634141899923931268) (lf 7527055295275178770462) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7852564549) (lf 122606552743972) (lf 7852564549) (lf 7852564549))) (node (node (lf 10268876947) (lf 3506491) (lf 855785088431390776) (lf 10268876947)) (node (lf 12282388627) (lf 1116979578671136798) (lf 12282388627) (lf 12282388627)) (node (lf 59928551661581) (lf 7379562412976084877352) (lf 59928551661581) (lf 59928551661581)) (node (lf 68726792233005) (lf 936823494652854280) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 105014032031887) (lf 3342701) (lf 105014032031887) (lf 105014032031887)) (node (lf 136901614297257) (lf 1144019868133081152) (lf 136901614297257) (lf 136901614297257)) (node (lf 64327135043605) (lf 123156846051372) (lf 64327135043605) (lf 64327135043605)) (node (lf 13724936101522781798484) (lf 93462515236876) (lf 13724936101522781798484) (lf 13724936101522781798484)))) (node (node (node (lf 4630814725) (lf 141304358985975) (lf 828752495148138532) (lf 4630814725)) (node (lf 128104447402121) (lf 1116999920575774750) (lf 128104447402121) (lf 128104447402121)) (node (lf 140200551768223) (lf 1008911879848329240) (lf 140200551768223) (lf 140200551768223)) (node (lf 15101305037) (lf 1116998269026631744) (lf 15101305037) (lf 15101305037))) (node (node (lf 1171471) (lf 3359007) (lf 828755793951522858) (lf 1171471)) (node (lf 34637904994343) (lf 123158994116684) (lf 34637904994343) (lf 34637904994343)) (node (lf 57729259987013) (lf 9371783745845017919518) (lf 57729259987013) (lf 57729259987013)) (node (lf 7047274535) (lf 129756532932668) (lf 7047274535) (lf 7047274535))) (node (node (lf 3691241495) (lf 3293511) (lf 1062953972912341052) (lf 3691241495)) (node (lf 101167016476820) (lf 783720902826508332) (lf 101167016476820) (lf 101167016476820)) (node (lf 1062970472298815684) (lf 1144037461929738280) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 69826438094895) (lf 1071931485487333384) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 1400995) (lf 3187075) (lf 1400995) (lf 1400995)) (node (lf 34638710399003) (lf 1117005966950203470) (lf 34638710399003) (lf 34638710399003)) (node (lf 729111) (lf 9150503890549486485550) (lf 729111) (lf 729111)) (node (lf 17114783987) (lf 140746078683148) (lf 17114783987) (lf 17114783987)))) (node (node (node (lf 11208302727) (lf 17249067257) (lf 1153011673150750756) (lf 11208302727)) (node (lf 90068884478223274941366282) (lf 123156845396003) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 35738222010417) (lf 9150512885654113337368) (lf 35738222010417) (lf 35738222010417)) (node (lf 1153045214564909264) (lf 1144037464345657420) (lf 1153045214564909264) (lf 1153045214564909264))) (node (node (lf 113811198713999) (lf 3227943) (lf 882806686598234160) (lf 113811198713999)) (node (lf 96218744414351) (lf 15033720956) (lf 96218744414351) (lf 96218744414351)) (node (lf 128106595147913) (lf 9150512888952648220702) (lf 128106595147913) (lf 128106595147913)) (node (lf 13282196222757368004648) (lf 1062924286097981448) (lf 13282196222757368004648) (lf 13282196222757368004648))) (node (node (lf 84628054252196339615170568) (lf 3375445) (lf 1153051255569743932) (lf 84628054252196339615170568)) (node (lf 105015777091735) (lf 918829991159496750) (lf 105015777091735) (lf 105015777091735)) (node (lf 8781650092566125297806) (lf 7527091331768779194412) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773255855) (lf 9003074032256896827400) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 1368103) (lf 83572547936280) (lf 1368103) (lf 1368103)) (node (lf 35738222026797) (lf 7084261376612771282968) (lf 35738222026797) (lf 35738222026797)) (node (lf 1630359) (lf 1008918478931460150) (lf 1630359) (lf 1630359)) (node (lf 113643749955258445950812216) (lf 936856480001851404) (lf 113643749955258445950812216) (lf 113643749955258445950812216)))) (node (node (node (lf 110510650499207) (lf 3285391) (lf 1153012772662280230) (lf 110510650499207)) (node (lf 26941055131685) (lf 927848737836482614) (lf 26941055131685) (lf 26941055131685)) (node (lf 140750441922744) (lf 9150341752166807830558) (lf 140750441922744) (lf 140750441922744)) (node (lf 1892547) (lf 1004417075240370184) (lf 1892547) (lf 1892547))) (node (node (lf 114358941237384) (lf 3309873) (lf 1098982770468175920) (lf 114358941237384)) (node (lf 35737416622121) (lf 954846693550620696) (lf 35737416622121) (lf 35737416622121)) (node (lf 5302231115) (lf 6715398561528040243240) (lf 5302231115) (lf 5302231115)) (node (lf 9150634525732254580904) (lf 747672308961034248) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10671579283) (lf 3162467) (lf 10671579283) (lf 10671579283)) (node (lf 31339772715033) (lf 864793392700719162) (lf 31339772715033) (lf 31339772715033)) (node (lf 14027432137) (lf 864785694777147436) (lf 14027432137) (lf 14027432137)) (node (lf 140753327947984) (lf 882795691481792524) (lf 140753327947984) (lf 140753327947984))) (node (node (lf 127005875298439) (lf 15033983120) (lf 127005875298439) (lf 127005875298439)) (node (lf 35738356146207) (lf 6862963498122637312024) (lf 35738356146207) (lf 35738356146207)) (node (lf 15101272217) (lf 9371810782835944980538) (lf 15101272217) (lf 15101272217)) (node (lf 9445854497302006923448) (lf 1152999578522746894) (lf 9445854497302006923448) (lf 9445854497302006923448)))))))
set_option maxRecDepth 524288 in
private def p35623 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x240c4cc831b23160ee41dd8f111e8e0b94221499b8cce0cdc79847a185d63d1a333cf3924263d6476e899b0f42198c33386930d3e3d4c7a591d7054e3c444cf80a704be23a443a889919ee3ba419891f5103a485a67bcedd014e227e01a80b28f43266c79c92131eb23c7c73e87a1103a3d6c44f804b008e3d2c774859f19ee1dbc7a94cf7808e012c11687d503ae33da44fcf3913363c7c22f8cfb054e3c444cf81b7113e0cc479583c1240a23a443a892307cd227e76e899b19f60a9c78880a7036e267c7748035113e097c4748875113202ca494c0670bc5227e79c92131eb21e8440e8f5b13361c1c3b28f568f43266c3588edd1e3e3ce422f92131eb247d43d08cfb054e0cc4788899f1dd206dc053803507da248c493892910ea21f443f88e91356227c12f80bb0cda14443cf859d0b3e3d2c90cc48709451e864cd8f1f1e72117c9098f590096011c7a58ee90b3e0fb4493887d13561e843ea87d31ea6485e3b78f5aa3eb0ddc9098f2b23ea33ec0238342a3eb06e44cd8f1f1e72117c1538f11133e47d26c6c06b0bc5266e90c804b090e3c7c79c845f24263d647aa88231b1a076434c899b0a22128c8f9859d0bea48a41988f2b0f06485c3cf52299cfa47724cdcf1f1e72117c9098f591eaa208c34c83ed133624a2393d2131eb23ce47aa88230d321c9a90ccf3924263d647aa88230d323b747a5851f2432266e43f899b0e4d48667aa92131eb23c7c79c845f104648626c6cf3924263d648eb8cfb1e96011c774859f1b1947d61e0920523ea0fa290ec9bf1245486649483eca42f26ac43e892707d933f63918305132f487c4cb4cfb9e3e3ce49098f590376077435586b11ea63d54116882319f933de67b91ef19f5484e79c8edd2432484c78f833d06720ccc7748f311e5600d422f81b902120f9c4918925124e21d443c887d120623e44568315060a0dfc08c5213a42e0ee49098f1f06720ccc7988f2b08be0eec7a382e305ba03fc7808215069a2ca42108b2ca427486490b8f1f037648a4055918f04f63d5c33d922b1e0206d4361833906663cc4795845f042a4874909522b80ca0812914cedd1e3e3b8c052833d06723ba4798803508be02cc913c309244b226c90fc9c111f1486690b8f1f03760ad490c83b924463c0490f8205003201948c78ee305923d5a911c2b51e3e06ec16182c124433d5c77180ab231d487e15a8f1f037619ec367827b1eae02ac1648ee2a43b0d241a68f012437080410180190cf609ea90cc2b51dba3c7c0dd833d06720ccc7748f311e5600d422f81b902120f9c4918925124e21d443c887d120626344568315063604641a4834d0cca19ac1bf83831e021b7c10186cd1ea5471e76e8f4b03760ee41dd827904e63d1c38682e31eaa14e48e352179e3e3c440db899f06720ccc7988f2b1e723b7422f83c123ed267e7888f1f236e0aec4cf80651dc5267e7888f1f03760ad48db82bd040a1b3c7ab4885910a267a909d213060948564df88daa38f147c8e352078eca481c182521391f6079c46fc87d11bd2626908870511e219bc4428988919b268c46652118e0a0972902d2051e3d483e7888f1f236e0ae41b38f46a41b236c4df88f6a4171a3401481ff0d1a00a43e3815306e5482647b8306a40f119c7ad52059dba480e053828304b548064e088eaa3ff0f0479c51fd877a3ce218ac109062947ee0be83d6a3f309dc3878f56a3ef029c14683e704b647d68f68922a3e7121c02586b7093d47c6243804b0d6e12828f7c5f70b6d22be46d887513161b7a441c883115d363676e8f4b1cfa3d5429c851f054a363432285b8a3db26fc47451eb91ba47a64e08904800f001c18c51e78f7a0dc42e987fc8a7f006413b45398a7e187c29c51e58a1214ea8f1d19d032147864ce88a192f622828efc5f523bb19142da51cda39a23a28edc89d23b326bc49b51cd90ea47328ebc1bb00961adc0ee51d586723d628e9c99923a326bc46a51cf8e2602bc13c51cd913202ea4c1c87d130619ba8e5c72511d226fc4ca51c98d761b7a8e3c0ff1691471631e85f30cb1470e0db8055059607a245fc9d1117d03d6317853681e703cc00c80f497df0e1c1be838917dd470602986bf03d146fe0988192a37b02bc31951bb8f161a9c3d5494787461202444c0ab0e1a09ea443c9b91376221c4448947117613542e2815ea373269c4a351b79e023c7c15b8f10a36b193c2fd858b0cb146ce06a9194a36308641068ef2a35f193c8d6c5fd235721ac32d51a98c9e15b4282855ca32b05dc0d144e58ca2465226cc4e509b2178a8d3c71104ed46961ed8815902a204c34651a3830200a227dc4b10966082227ac4fb0b9e13d28d0c4870b5e1acc251519f8c0605b28cec17902f600a28cdc60302dd1b964e389608dc71b9433086e2a3330604058452389fe148a422c6530bc621143194959911225628cbc433085e36b2097c3a9025e05b28cac4af0ac1464e408884ea3233be478b821d1e41463e387827aa31b1f14223495d918e25f44ec417184e609dc0be87110e2618ca0b3c1710ba6059a1eac935138225721e9c3d50c620f4a8c5c7050e4546261768208a30f060c0d251858bba174404a84f6a30717c41c187de8c1338e467581ad18d516ee2c985bb0c1216928c0c177034945fe774815b1e610b3e0db82cf077a09728bec1b30391) (ReplayFast.packedGroup 6 0x1fe218dc41914ba46940c3c187030a00a2005c2bd05763d5c77186cf00ca4622003c00706563cac08d820b001246dc00588e910ea23dc1af83071e3d002e780811b000e090c7a986bf001246dc788835f041647fc0db825d04b619b4002800b03d247ac18d4007801246dc7808f11036e0d7c08d820b1e62001c1f68f2b069a079c46e887911d6241479c83c1077619b412e43ed9e623c7c3f98007001246dc7808f1106be046c1058f3906663d643358f550e0a208c1f6838c8cd7046c12787631eae00248db811b06be082c7888f01000e1c1c335838d836e236c47481e9000a097a0f2c9c11135001e08d81cd1e721e7c08d8f010cd23cc400491b71e2206dc1af820b1e3e117c003825f000a220c0f240079e3e3cc422f879f02363c0400491b71e2206dc10588e911d621d443c891711ba0e340f28005000e3cac198917e87db21d449183ec8f3f00248db8f310236093c33086691e021b0c7ab8f391e3e117c1a78f471e2206dc1af879f10ea23a412f80a91dc60bbc3b484811a951e7e7988f01069a3cac79c83331eb2248c4c58f1f08be0d7c08d820b07da208c3cf8f5490ff3d5c1778ee28cd721d444c833119ee3ba2003c009236e3c0478881b706be046c10586690cd61afc12f8f5311d623b4121887910fa3cc446e8907069a001c0f2430390463d52004cf1f00123cc418187f388be3ce2181c87f06be3c7c0dd83031e8e1fcc78082dd1116006405580ff1dc62cfc5a282c91eae1c3c367827508320822445c3031e8e1fcc78082dd023608e443f81bb04ee1c3438787788fe70c0c7a3887f00123cc41af811b04163c7c0dd87f3069a3cac1e583331e72488c7ac888b04f21c043868f550d32208c67e488b86063d1c0048f310fe60d3479583cb24460d240da887f06be046c1058f1f0376008405583291dc61a0444582748fe70c0c7a3887f06be3c7c3f980ab01fe3b8c1608b3f168a10845a047f3836a0c0c7a380091e620d7c08d820b1e3e1fcc15a82e31dc6222e1a8888391b621de43a88f706091fce1818f4710fe0d7c78f81bb04e609dc3878f570586352c20c8d4686970b7c03282770cf60822181c30310ea236c43f80091e620d7c08d820b1e3e0d2c05580ff1dc60b1459f8b4504da1fcc5a18f01047207b4170877d1682219c2048b5486970c0c43a88db11060fbc08d81d503a621fc0048f3106be082c78f81bb04f209dc1dc82b50fe60c1478088f911f608e40f781ed05c207c443c887d1ea61de4492898f10ee0d2c79583331e723d641f486930f3d21de52b80290d1a0c8c43b488380123cc408d820b1e3e1c343878f570ef20b1c11c8f01036a0d3c36181e6860721fc1af811b04163c7c0dd88f706060c1415a82c723f10c0e1af811b04163c7c0558ee3058a0c0a43fc1cd023521de343881300521e760c283d6877706d41a6831686a30ad43f980551e8e220c0f4400986a21c3c00443518236090c004870d0ef1002679c800906563cac1dd8f47066e3ba4084811b039a0ee41218f53046a3c0435f81b506be082c0dd827504f20d4417180a311ba3b8c07f8edd10f201544f4803507d721dc00740098f3a002408d82351e0206d419c83371eb23ba43c181090635002608d820b046a3c041218f530d7e241443c88dd06a23c7c0dd800905820b0c7718f5701561c3c0e682768013475408d82351e02241443c88dd036a082c1218f530d7e07a402a8ee3015600241a8890910fe2614481887512460d7c0dd86930f0619bc3808277054e3ce47aa882307d50d460da82b503ce07a41a880551e8e0b8c771435f86be3c7a441c6c305ca3d5a3f9c2b5036a0d3c0f381e50d8601547ab82e71dc51e7e40e8f5b0eca1dbc7ab8f530faa472236cc9af1331199e906830a82373c7c08d835f9dba0a6479c411ba4263d643338f310f3e0d7c0238ee924263d640258f4b0b3e3ce401580130cce3cc40eb832b1e5606e4084811b115621d4481831b0782471c78844a3911622f21afc6671e623ce49098f591e3e266c77486d91eaa1a64411835f1eb6119c1958f2b0f0604243f98edd006a0fb4393892b110a128a3f9c6ab0efd1e7e3c1879d86563caa1afc6d906bd1c9e3cf811b110626b2251c6d913363ba49098f590b3a167c7a584870946144439346d993363ba43338f311e72484c7ac81bb0d620774153832b1e22267c79581b707821e0c084831b240a241c4d788ec86bf484c7ac8f391eaa208c34c899b1dd2199c798835f1ea61fcc3b48f5706561c0c795872303721e0c0848995133221d443e8903115a0c6c18c83bb06923d1c23a8edd076e00d40aa811886bf484c7ac8f391eaa208c77486671e623c7c36b877906563cac0dc8783021233ec3ce835f1e8e0eec228831b07d24874481435fa4263d643c18f3910461a643338f311e3e06ec73f8475108626a436c870f13120ee4221844704f60d7c0c080ab0345262608492131eb21e0c0dc8f3910460c6c481887512460faa36cd2131eb21e0c0dc8f3910461a64788899f0782341c53b86d9131126a60dc82b505ca0bac7888f010782086435f8a5313111e769098f590f0606e479c88230d323c7c0dd8d410f3a08644d489ab1e0221d443e86cf1206266418d831923160eec1a48f111e8e0b941014cfb8f0606e441186990f960e9c1cb885f0f3a26a44d5887510fa)) (q (ReplayFast.packedGroup 6 0x98415a82eb08be3c02130c00d1e62001c7788f1f1e2209fc11083ed11a627044c688d1137e23a413086638cc619a43828f55001a3cc40038ef11e3e08843b287631eb63d4c3eb86de84c33c7c0038ef11e2209fc0e081b304c2097405491b7241e1c8a3d0c0ad0c651e360e088008a7f1b3c387853f04111c8e3678ee30cd70194104438d8e0e0e32249cf571dc6114638382d10152097a1f6c0071de206cc22843bd80aa0b2c0d9849303d2198433481c7077a0fb2249c1b311b623744df89c111a223ac0e3866307d9114639181c487db02a4165825e871b0b34361838c87d3120c28f8494877b47b446843bba42a23420e5c1b303950cbe058831b8c3e063a181c4b109f10b3e364868c84b712cc014400d8382001c77881b31cfa39fc78f800d041608341128f011ea60d6c36682070032006c035806904b60ca4196832f0cea1a043c68ee91eb20eec2f1803b0d42072c3fa88d70dfe25ec25e84d912723d2c241859f0925096e78f80071de200341068f0104160d6c0e082251ea61b3410380651dc6007c10182b503660ee4192832d065e3ba479c8f5900761a8412d82931e22072c13788d111aa1a344df89af0d4a23a449383e91ea9096e0d9827f0152096c47689af11aa072a006cf1f060600341dc83ed056a1144788831b059e001c77886cf0d9a3d5c7a986970779114678f8303001a0fb415a887887db0ee41ad81c1000e3bc418d8201041208f43678f531eae1a5c1de8f1107963ce47a38293058e11421dec0071de206cc13f82bd0e0e0ef412e431b8772001c77880651dc63ce433588d111aa26fc4d788e9124e0fb478882bb01520c6a1f6c0071de20a4c1f643bd91da26bc46a81c6801b0c0c1ad8f1f0382001c77881b304b21e841de887d077609ec788888b0cfa1e043c5820904063d64032823d0d423b8c7a980a9038e3ce446888d3137e2704474897f11f2097c00687051eae481c7aa488b8f4207041ad887d04f63c441dd82590652006c79c8201041219ac1d186b90d9e23447ab89bf0e0e268422887411e8e220e418844290fb070433d86810412006c19443bd9e3e0c0c1ad82591116220c0328ee31e7219ac46889bf11d20ef443e8f1091173c7c18187a106b609640e080071de206cc33d86cd07763d4c43e86971e22071c79c845111a23d1c4df82e911d23b8c1dec0a90779220e78f830306b6096443e8f11059f0b3c79c400d8e0e1aec00642cf800e3bc413f835b038219ac46889bf11d20ef40548ee323120ba47ab8f470e0e0b3a43ecf1f06060d6c12c8879800e3bc416e8f471e720a4c228c66b08a221de469921f06091e861ad82590382001c77880190042028c194832d0cfa3ba479c820900760a4c33588d111aa26fc4d788e9113a0ef478882df1dc621d476e43bd800e3bc414981b304be0c6c38383bd0f423d5a12cc1c1056a0964400c0190042082433e832884b30ad40e088010412006c03283291dc61a0415d825890030ad433d86cf04f63d5c15e8f1086073c7c0e08f0106060ad416091b705860afc7718f571e8e02ac38783cb04f50c0e78f8303137e234479c866b800e3bc4149866b065e3d62391c0071de200dc76e466b83661a840e343039e023c7c0e080071de206cc196832f1dd23ce47ac803b0526071446988d5138226bc47c899910020c0c788866b0e463d5c361870707191c8e0038ef10526481a335c0071de21a8478f82931eaa208c8c54303800e3bc40d98f1f1e720a4c01d81c511aa26bc4cc86a10cd61c3c38683030e4519ae0038ef103663c7c79c82930076071446a89af113a234c4e088f91dba21d477180ab04f221dc3358f468e473d547ab87030e4521de0038ef11e3e3ce4149803b056621d477182e3111121d605280b29003001c77881b31e3e0a4c774803b038a23544d789271e020ee422f83ed1e2119ae228830488bf23a446d825d04b619a400281e887db0ee41e58f4708a20f9a1f4c3b9000e3bc40d992111e220f2c7a38f3908a2208c1f443bb800e3bc413e827f04f23c421b4c8d5135e249c1f3431b836609fc12d425984f63c4208dc72b0d19002e0358206801301248d04007823607341b4811b000e08d479880091e223c7c1dd82590572002c7a3920f1e72117c18d43bb9e723c7c08d8007046a3cc422f800700123c441b487071eae1c147aa86690cc6046c11c8f53046a3cc41af820b1e3e0c143b288fb1eb621f43eb898f0dbd0da608d800704723d4c11a8f311e3e21d435d8f571e72117c1dd83ed06663d1c33583670772002c1b447f98ff21744400487590ea3ce2006c25f001a19ba43ac11b000e08e47a982351e620d7c1058f1f08be0eec1998f590d261f541f68f4706ce002c18286df0fe723ec3cfc9af131d19ae00383670016046c11a8f3104723d4c7ac87d506be06ec17586cf1a96355c104801b06521e3443687f88017001c0048f111e3e06ec00543ed80123c4478f82b923fa0da21ddcf1f0236001c11a8f3108be00247888f2b07820da415c831b1e8d0da608d8f1f000e08d4798845f00123c440db835f0416097443b88e88637046c0ea81d3000e08e40048f1106be3c7c0dd82b5057a0aec7ab8ee30d9e01941048369063635a41dd877f10e235b21ddc35f14b2001c367811b03aa08e47a982351e6206ec38487650d1a3d6c3eb8d6f0f4a) (q (ReplayFast.packedGroup 6 0x1ffc3d28882a4d723ac2685223a4461f82934c0cf01aa00a22bec63f0afa1962933c36d105114d631f856d0a69499629a8d76a4c726cc3ed4945936e2512930c071168d497e2b38d8ea4bb1ebc40583f7139f1f8c4d889d10c96273c41b4907935e241a48ec80b0c9610243da8836917b22f448e525b8f7a0e843ff51ad8c9e46b292cc6530eaa212c42785dd0f8a110406f8f54a4af0e0492ac7b10fc50d4632a843d06a1494e32a875501ba212c2ee8f54a4a325444a045a38b26168a32dc64f0cb5493e25384d4a49b06ec1a0524b8f721fea922c341248a0d0a440c00f12f62202924c6a50d190d7e329835ea48f164c08985a4a48b011c0ee4ef1895e3bc24b3c97d12cd490e32785ff0cb5490603380f092a327444a84999837e266291fc413246d48f63fb8e7d110548ee3dd86e70fed1c8e21b86530e453c6e78d90730422410a91cc6550e45461e32a9186a32341dc1189190a46f07841ac52358ae61392919c7df06db0db44e25231a4461f7a917c121245b04c401452218caa05440c181aa86db271c4d9436b86d617841b6520f90ce11ea8f5c6210c460f5a7abc5930f2e169246ac65511a90d7e218835e99f317fc67ac149072a3d5a63bc55901e52fb618e8395068527a6311861b13d12c969078c7723d62fb467c9221164a06b467a92298c9e21c48d652238dca26ca03dc08700f600a2910c64119f1487e3d78876a3bf16548ef521d938e247290bc593091e1682909c641031d48464028938921b2744486520fa3f233e24a1c64512851d6e3ad91fca40f05dc4b15205932a26c28ffc4a712d727444b585c8a3fb1efc3e1868ca3f319044d651dd8b2a47728fac64f0b1217ec32b4931926624c28f7c113031947ae5928cf923ab17fc32786410b1e19628e4c9d712af269c4ab51c78b0e14ea8dbc3a502cd46ce1d28480a35b163c32e51ab8caa10dc8c3492b902a24aa8d0c41908ed462e0bb8a52a2ff1664319492b885a0f5c1ec832712553d6e8ce818e9eb303840144f57824e05aa48bc64f0bfa245a7aac57b0ac13d4e31f85830cad3d2e32a8f4a8bb317642f08f4b883a461a464c93311913cc631f85850cb124464db8910916f26dc45b4f2b8f761edc3464f018c0a193c32091aa9de31d542ad4ee38ca610ac426863103493b76329842b230139fe407880d0d1939f62cc880d0f1d35a62ca91ee9a970b448794d078ca6204421b885299fb165432185b499f716542da45b18b2a16c2050c653087e1d5c428409f813e004405048838dde220a3aec75b0eba1a3267bc7a50f4e1a32679c31d07a52d5640383e1105129de1d3847a94b31d243a7868c94af18140b54a538caa108c4f4c151034921fe302887e935b05dc0c749ab829e46ca0c0c181019e068a4d4c641031924564998914933f180437b87fe933722f44b0486f8c9e17f443749998e1a09da4cac9d1139d263e18e836e93130c741cb836e930b192c3da83fd106d258e093818c928704a40c649398c961ed420a8836925709bc34641258f6a0ff443b411d824a047401449258c9e19048d649178c82196a484c4af09f124164e389c49207258c41489b7139121be320886f0cb523b626b88eb92c223a64e3894291b726dc4b148d5885e05448c348778c96201442c8877106e231e4e288bd938e274a45dc961138e22d2455c8110f72194c431841f1099226e0a2816a91171b1c42548838f72194c373868d101e1d24425487f829205aa43cc97d118d21de42c8801900a20a2391c145230d198e32791c489b31ea4249c5f70ff50fb60c081a4839300fc0e443bd8bea19142d9438d80ea236c4df888e86d31b4c36885e286bf20441a8c7c51099002e0de86d300150ae64be88ba84c323ec184425d8d52136437f425983660f0c1459210801b001c77881b3001a3cc478f822106be098446889bf11b60964780825d05723d1c1b48f1105c60d44771436985723d1c12e82591e020d7c13088d1137e003479880071de23c7c110838d077a21fa12ec00d1e62001c7788f1f04420964124835f04ba46dc1548cf284bb0fb477182591e0209741af826111a226fc4d088db001a3cc40038ef11e3e08840e081b306d202ac7a3827b231e1c047ab82c30d861c8c0f38741089a0d2444143ed84b23c041af826111a226fc46d800d1e62001c7788f1f044206cc160805503d21b0c35f8f571ea61da47ad8edd08da0fb212cc25d06be098446989c1131a23444df88e91e3e00340e080071de206cc15c8f4706ce0964249887d0f1a200413d8ee31e2202a4228825f0cc63d5a249c2b91e8e0d7c13088d1137e23a40038ef103660b7417582e909263c42400c06508be094410042b9801a3cc478f845705720ad476e83ed801a3cc40038ef11e3e088440042b99e3e0da478882b9001a3cc422b80071de209fc11083ec86d300347988f1f08ae001c778822106d23b74400c29507d91c8e12e800d1e62001c7788f1f04420704055827304fa0fb2335d21f11a50da612e8f1f03820b1c162922084bb003479880071de23c7c1dc825d1e8e115c79c829306d2098222fc6cd0cd50fb643b8261801a3cc40038ef11e3e08841f6425d8772003479880071de23c7c11081b307963c4413f83ed11a226fc47482611eae0af4383825c84c3003479880071de23c7c1108f1104fe0fb446889bf0366) (ReplayFast.packedGroup 6 0x17248dc84d4936b17cc4da52b38a161d2c2ad52a98f5e2014458888d13aa27244dd92a8a56320143d78834a55b24e49029182a547060c0d55255808202628dac67d0f55135e26b88eb91d616820a6c14d254536068fe884a9aff0e0c92a4d7d895e15726bcc5090a6d35de253854e9aeb1b7c4b7898c9803011424e40f58a0e18ca003d2ad1aee35ec00385650cc635e431b8c011afe198c6bc92591afa1e5c2f5864124f646d442a88651aea03d46c052af8c8246d24d7c153135d4ab66bd80070aca18fc331857d1e6219746bc8d750bca17f442a8d7d10ca35fc6c086390f2e03d607a87af100a4aae4af86e511b626544d989c9255320d43ed88250e6e1b5c38b877881eb1e5c31c85a50b42044c07a52a78bfa21ac32b52a581260412003c0070b1e35ea2a6d1c90a994a7e24785a30a4249b64a78964a4d715448e48838a04b18dc247926b0b453d6e4b689d89dd304d43d548e989a223a4290410d821a068a6aec14b005129763d78a5b900a20da4b0c1a30306110a003c961180249b41bb8d7b253e057492c8d7d070635743318d7914b6297432091b50cb217442e98ee902624a94003807d1eb53ba652d8a5d1dd201f4044919d20494a96098833506e207cc7ad52a3863e0442950c6b3093d40966ba859d251a35dc24e848f20494a7e936815b180149b66008d7b24b235f494f926c910f221c3f1529f9af6044c94ec641032503d6246848f01ea35da936d26d1afd49be282855aa4db198c6bc85eb0f2e18e42d286e51366190432e88550fbe1ebc4328d80a4b317f4929c6410cb119ae8be866b061948fe25384ff0a9d486e0be818ca40705dc322818aa3ef052c08851c182ee048494651b18b7247cc1a34881910225c2006c80b106d001e00680070681462625689709eab1e5c8c14ef189fe15324e8c31d06d5271e0f6836a938307540e99218937f235c45080bc936f01842f149b58c7a195a4d7c14d0051269e290854d12a2252a4d2c85f24d9268e302926e9343494c92c48878bde221a0dbc1b723ed05c60df817093271ed491f488390be220a4c3c5731de126063288f5483931a8c0e4497f837e486a1a5c1bf06950fa634d83e88a7f06fc29f497d842e46c218ac1b9062925ee10f91c092f306dc901412f8bf204ba499c1bd23110c660dc8318862f06e418b41e9836a07a20f3c1b503cd097e0db825e8923120c2484495890612522d3c5930b4d071e0d981c68a9f19242a745a58b2616922d0c5930b4120de3258836833b19340ce48398c9620e241ac64b106920f6325883c8aa719242a945518c9215422a6c6490a9907160d981c4924324cc490496d92fa25b2446c97d111925264be8948801f26bc00748ad935e22b2449c9af112525be4e0896e87d727041f54935938224d2469c9c111a5253e4d3894e91cf269c47348b1936e22c24bbc9b7136924f64e3893c927f274449f405993a2016248dc9d1123524b649689a492eb24b44c9493b925a24ea256c97b0959233e4bd88ce915325ec454489592f622520a0c9a3028119be4df866e92e726fc4d048a5937e2292337c97f0cdd25c64c3866e92df2604337461992ee18624b6c9790c3124fe4b98618927b25d430c45c992de1722458c96d0b9122364b885c8895b24fc256487b927a12b20a0c8b1028101664468058801f21ec00741eb836a07aa94dc177028a069241dc64b1075460e3d891829117194c4454f318c9e3cc292dc60524b50fb632a83ec90ff0e8443f43bd8b2a0ef222fc1bd08bd11460db8450a45706f491549ab8caa26aa8cac655232922260df888889f706f427d51a7837e469a8c9c6532325463e0df918e8937121c24d44a1890e12823c7c5990f1d04462cd811083bb06ec0ee4207837a081a104c1bd041109ce0df82728cbb193c32e46598c9e196232bc64f0cad08160de8204840706f41014201837a08022dcc5950b7116ce2ca85b28b6f16542db450f8916143a24ec4870939127e243849e8abb19442ae465f8c9e197a25dc489097509ee0df827a84eb06fc13a4279837e09e213bc1bf04ed157e328855e8ab719442ad45618ca215822b1c6510ac5214e32988529097194c425484f8ca6213a194c1c1065106a632a81a8834719540d141a58caa0692426c6531099214632988508afb17ec2be5221885e488273ec7bf1cf9473e0df91ce92c335ec4b08855168a49ee32091aca4cb19048fa51c590aa245a4b0cc01164a24946be896116892716320864f0bf6162432c49618be20e2c320864f236a163c6ba91c50cba1b6c6bc88650b2635fc6c087970c7220143f289b3138e25844e2927b0b422094317848d091e1c5c93240f581ea4a3294cc0450a6d4a5e30086f70ff906ae32a81aaa52b0fbc8c0c655230116d62fb86450b2a04d42da52938c420632948c4b10bc54a3e32389aca51b191c0c545b58f5216d2945c17703154a2637b87f6a50f0604014528581b6060c21981a78caa069a941d2050fbd49f6329927ca50305dc93b49e9887a27a293fc06f02bd49f60a8843d230149ee4b091ef0b4949e609e835891171f0c44552778c8a063a364c6c90dfd49d632884af0bc549ce42a880510521bdc3c887fc830319540c0493789be178a2bec64f0af91b6636c89369ea7259c4e5494d8c9e3d4a474c8e9129949c60f0909aa4df1ee41d6926d8ff6)))) (q (q (ReplayFast.packedGroup 6 0x1afc906c2c1060e48340f446618cc219a4392540b814e0adc12f5409884e4e8aa03c5ff1e61501639f883882c301740b09036a8071d4425a855a94bb215c52e540189d21aa402284a08a4b179c29247e18af61de2096c7b10db61f82043c5f9010e04b40b453ff9f62410415190f0a7fb0acc13a53fb808a1aa4274849ea7b71ebc9ed53f9825216ca9f5c2a916493bae9f58225043208bc77553eba7d608a41098ef8a7d74fac77653f7a09e0a7c7df5039a09a0a7c7de4287850e431c82c827f21dd0a1e1438281052640e2143d049050e42d287ecf8320b23f4c14a90ee9f0743f47db82931f0543f614f82992091418e3aa85910efd40de020809c85170d1c087832885130a2481b8f9f05163df281bc291206d0a267ea905b0512432281dd063051a0a7c81d50639f4a0a1c7c25053842608648205043a08643f4831829b20a543f61498297227d410e82190fd054243a29fac2130432410a9f9c2e104054fc682b8fd1052a43b281bc2a3206d4fbe17093ed8e1e09d2040c08100514fae10f902692671b3c49953e98c7a17cc32d53e7909e21443e18e7e801b1ebc00640e381ce038c01453e58c8a16c2901c7550af61df28d3c17d031d3d668d383d682674ed4901918102ee069c099814f1eb14f8e310862307b14f862c686fb09f14f7e0f886d4a7bb16348f953db8fbe481441a53d98eae214442785d10f8618842d98cfb0d6639fa9ebc50d00514f5613b870f0e1a1dea9e9c86727a310ac23e41938c8a04cc0c9454d8e7e129c27f854d107949a69da9268a79f467493b5269a4d2468e9da81a9034e053c8d153cda3fa21429e5c0d101ae00a29e4c17b02f24f1e044807d005106260c4862303254f164038828a7871604082475b909a1d6c42753c18ae61d543be53bf81ba0402081c09302054ef64ba88d8a777060c0d353b98ba6177c27b53b7896e03642ae538d81264e329dac17f029606929d9c7b506ad4ec62c68104a3ef05fc8fb53af8fbe0db4417466b8d2e19aa9d6c6e100ea4eae44a89908bb320442ec884ca753098c1e953a78c5a213a6aec14f1ab94e9620e847ca747036c0d353978c7e4e5a9cfc5e90bda311a771c869273e196c2e885d31dc54c6e98d87e2a7430acc44482a8a73f188c310842b259e4e76215884ca3ff19248ff539b8eae1dda9b6c63f26d9162e2fd858b0cbd135632484a709a94e668dc85c8a44717a491185a4a72f161432e539581d6069a2a8c5510339149631b848f0a494e4e3d89370a723474444e538f8e3e20aa9c6c6fb2177163427a4def8f621ebc6f75035a06a4e3485d90af053e3e629c6c27f052a0a4c7cf50bb850e0a247d85035a17641047bd828d206942ee85d8f79053240da85dc28305023df2263d0f51f7a0a3485d44bf8b2612fc4af89690dca25ac25189b302be131c3f052d1a5a2243a4dec8bf01f602fc0ce45bb809248622d3c0df020512fe2c985bb0b4e4e340af88b3094625ac4de84bea71b1304266896b13621f829c5c5e90be2318a9c4c5eb0bce31229c3c287052642f29c2c7af0f622df29c1c48f0b454e067a98800a6ff20149418836a6fb1ebc3d88de8a6f71e5c5a253798aee19729bbc26307b14dd6323818ea6e709ac3464915922a276a9b8c5e926df1e5c31c8b44a6db160c32e52938c624a4a9b5d18326d3481448e5201a40223e29b3c17d265d125e24b813307794d369a684f0a6cb221439253638eae21429b0c757109d4d7e3cb87dea6bb180437b84f0a6b7161c07f5359802602629abc42108f14a7e2f3929ea6ab02ac014434b81560d2a9a9c41908f14d460758562a34f02ac8d352bd8e1e0b8413b4551a57a15429a7c80b081a20da9a6c04524314d2e2458632a6931ad43d553478746093a9a2c757232512fe25f87e0a68716842468536a6831d542ad46f58dea1fe299fc48f22894cf62f081aaa67707e401453399cfe212a99bc5d30ba210644c7533583da092a999c6ad0e121a32998c17d063a4cbe40883d6a65b476c248532b8dfa1ffa994c6470c654c9e2128e7f10994c962ff8d7aa6471be43fc529d8d5e127a25dc4bb0bc535ee320865a800f001c6bd526d93862092292c5a124da1492291c6370a4649b42d04d7ba53a35ea990c807127d4c7e2ff931d8c7e160c32c531b911a26ea98cc13f24224c5e3da88b113a94c56359849a924324844e653138752059a988c1290c8a064a987c81110a54c36257855aa617051c0b453098f6e1e3a983c62f0a754c1635984a0a607129c77853018c0a1be41da87fea5ff036401452fd8df20ed43fc52fb89421abc29d52f983564bde07080e5005124ce0328932a5eb1b6c92b52f390be1ee43ff49a58f722692978c08f02cd4bbe0a2818113560472976c7b910954bae193878e94b71ed452d52e98dea1a32973c6b724314b960a29194a3770cfc8dd8346a5c717840b752e1828a05ba003c127000d4b7e02f824aa5bb17742b152db887a0692476c48f0c6e23b42d14b45a4621692003c00716894b6609a818aa5af056c3ef52d5826a16ca969cf5310494b4637285a4a59f17840d252cd82a24652965c1f50f8e1b52964c04501314b1e3e2843d10a54b1602d8098a58710dc960c81110994afe4ea813d11614af64ab88c4a48f1e4492352bb8b8e1f7a95cc5dd0ffd4ade0228538a56b1f04190878e89ab) (ReplayFast.packedGroup 6 0x4ddaa89c1310311544624485970bc5543e0bd818e93832704128550d864654327b9cfbd0b3e3dcaa86c1430221169e2bd85a6aa1307040de8370a28304043b682f6a037406c22d845321ff43ac87a901f8b3e406280dd01f08ca43fc80d859f21f1407e80f91390b3e4502a73d13f2272146489d50e7a1ce118423590f6a1cf439c232912aa1bb4374230845908d643a286ed4e721ba119488f54e788b6114c86d54bd87ea539a990c6a9243123ae21a8757261d1f962c9863712791f762f6863b091e1e5c03cc8eb09a101de03b800100f116f63ee85bd0fc94a860ba9320810f4fe4a84808725414bc62f494bc94530ea49784a27944e28a40144a419482290c014550b828e020c0b4496382fa258a989c0952625542609491dc82d7049c1d4816aaa0f0fdc1f09500aa0b10cc8c355038f5e100c43b52838f2e17a43d784032a0229742309282a5b3044c0c44d7d8c8a05f496c45758aea35f20ccc64d09fe129c268894112a225ac0cc854eaa031ebc31b879710ed53fe2fd85710cb153f631d848f246153ee3c894f38c8253caa7cc63b0f2e123c5aa94f79ea61682a7ac5cf0cb153ce2f9813519f553c60a884392301040e2c681028c23192c4ca896b0c225372a77c5790cb2173c2e9855d0c5e068aa76c637270553ae0a7810b005153a60e6824ca9cf0fc41fb8caea9cb035c03e80faa83f06f4a0f51d38546474a096c3810259503610c940c91db179c47650258bce40924d1c85f1345528e1d194a29d4f0ff4753544b882e512aa05c283281553860a581a28bb310dc2ec51c7a71639aa6bfc5f11afd21ee32391c6890b121443d44ad890a12b2417c85b29c11ace359882e904f201441353f38d9e4fca9cfc5f1273d4cde1c89336a663191c6bc52db88624cc24c3c15125b507263298986836706cc0e443e980720fa229fc2e10a7d538e0a28f4aa5d317cc97454e190160fdca6e54df864a39f2a6ec7af106d4f5e2b0855f096e4f5aa6dc7c30f7e39fc52c884ea4631e5c91885a0a4671ebc9198800934f13fc4d354d9868e0cfc3c587aaa5ab121c32292d4a9af449c7e1851f22414e8e0bb93a2a9ab05dca0454d38bd62b52a68c86d0901533e243848b0c8e161c29b54cd82fa107c99754cb824e21faa64c9d3120a20929fcc64527f114d6243848b0a69531e2078a5c8c7b17cc31e85b0a98b121ca61c5f30c7a4b52a60c48727f152fe40b8632a97b1e5c96954bb8b0214daa58ccf5150552a63d88383097d279e4be89e69dd71634a58497d9dd652a44be902f04463c0a9dcd3b92335070e0e18289054240eaa5cc3cd0c6552de210847ca96b4ff415554b387621202a52c7c529494fe62fc93f8a963121c24480910c0613caa57c57b29594cfe2b3933ea95b122c2449340a957163404b54a99dd63c84824821120ed4d76243848926b9529e302859709121ef4a52c1490bc5528e0e68250a94306b451e549f883611f2a4eca93091e2a62a4dc1cd06811436069850d0ab9526642f92eca5a718e496985a4a5d318f42d9498583da10b41b9482f8b5e1282413c85913091bb637692e88c1b209c306882ea92f2d2c0628b3ea82302ac3879410a92b215424053698be24da46bf5493865a0f5a73cce791d5552463a9874d0d19523e29791f2a91b111c0f683709d930b8c0364e9b9d363b242cf8eb2a9170f8c5c45489971e101c5be54878022004c07b548586620f5a74bcda70e7e36526a2ce971a89520e0e081bf07b552063c7868ca41b0154906497b836a25eaa3fc31d089151f602f8096a8f719ec13b5479a77a1b7aa3bc1ad191d51d60d68c0a9d3f0d74743c6cd04053a0e74f8e871d160a4c7414e9fa8ea3a7c14c8ea2a8eb0a5414f8eaa949f2944527807aa8e71aac122947180860772a2cc23f28b151be20183f71969506614194189cf339e41118ea2920f1b3c1034317924e241c18b546d87de11daa35c8fd061151a62108476a8cf1a84a32c037014a4e440e554638d9a081aa30c05f00b60bd299dc2652675331e663848f1981517e59183f5171d51767488ccaa8b7103c6e654598d9a017c10354578e0a097aa2ac6cf0405514e19583d6a8a30194100544f882e37faa26c7030e49512e20184151b55512642c8dc8a88f215c6e2541f8d9a507a769c05f04093abe02f82009d5b1b341024e979a7a215c69d4e95809e01ca0e2d1d103890b4e74b8e95058e0b4a74ace951d593a5e74b8ed3058a3abaa22c40307fa0fdc6535391a72202caa0fc205003e1a320ffc1ff06e13a9e20a840919613a9602994329d23101c6ff42d3856a0b5c1698e91283e3a9274ac2b505920b0c74a941f1d4d510e3678204a8830d3c0f3543f90ba39d2a1ec4cf0dc150ee383825ea8731aec370543780aa0b54a1954358746092aa19c6c303d148060549200a86301941b9542f87264cd2a16c3a304a150ae055918ea8531ffc3fd86e719ed509e0f486e112ea2392a12c05b01dd508e0938188a8431b3c91541c5806e071230dc6270c36063aa0fc6510caa02ac2e3c06501ed0d5630287fe86a70d542e38352a83b1804302809ca83702ac16f8276a3b700e424891db0169474e34e941723a61c92a0cc0a72401505e01b917ca82b47cc24f804504a1504e27191f2a4031c1c15e83072402097aa06c055281950461738276a81f0c1c91280b6a81b)) (q (ReplayFast.packedGroup 6 0x2026a648a5c8f330e0c1c58d108f27302c1f18c308e771f1494988528d7b193495046178bd217b4724454b831212142a544b3896613e2308c70d04e917161c884768a972f9c2a58ced07061ec40899371026a338a2a5cced195a28f451c8be70226152c20c954d19de1ebc4028135024204c41c8831d19c60f4c1b592f126e21c7c1c58c8f18fa09a4aad454b97ce18ec65685f1022604d41c8955119c611dc6778f5707de266caa34501817e0402242c5c503124dec63681890b8a4dec2808bcf070617c409f87b1022655bc73a8611026a39b431b87930f3212144e989d50dca25dc45b93830b4635fc0af8e4d091a1b5c03790ba890b04d473686370b2655bc73a841515ba2b840be813f0c9a044c49c883b0c2e200c40494930a96371c0ce873b0e7e2304461896f0dca2444458938306b2015c242454b8e6e02fc35e8913111a12942a546bd86ae0d6418782d507ae106c6e34611882a17c409f87b123064ab44d88617117e2654308819d1076129405f87370a97152c4c08e688a0317140c4937b022604d4aa58e751cda1ec41c186370be22d143cc87930b26105409f864d15c22b747068175101624744e989d50dca1f944bb891111624e0c27f85011afe0d6402b86bd2311552e433847d09020fbc21483a31a7a38346e381752acd4dee089863b2a964decab78c6f2422274c37281352aeb4e2c7ab8c62a6f71ec43268113186205d4403813518c64dc4a95837713a648449bd8c6eaa97552c3d8811307064dc42f8813f2ade04d47378415242227544bb88b7122235fc0af83590dae087c03781df268e34e2aa5c7b102260e0c9b8954b026a2f12aa5c7b102260e0c9b885f1027e04d4704840702ea552c1ac95751cde55dc908557590ce251c23e8d39085207846e1554b82ea244c15c9574a6f7219c24052ffaa361f7a7e5c42508f93b560808c5d81a64bfa491c8db0c31171632681891246308c7e58c6f10ce553421287c518624d8c428884d18da05d460b87370eaa200c31d840b18ba3b5427f80c5127a23044a9819d0b8a154a7e5c1131f9630c40be8419026a0c749c58c6307ae0f4c63686371eae200c4af92f1132a1c7c52e8c0b082e098c60b4fcb8c9a05d4207880b29ba274c09a8c632a5631b2491c1891f9655bc0c48fcb124646846f34923831204d47e585f1022618ec9bd954a8d8320143d7863b027617c432685930f2e3d5c9b892f112be1b9446d838b0e3a1c7c38c899512d626cc4e48a5d106a1b043ed8801082e0f9c49389230f3e25cc37084a70e85552e8d084771bd2378c1f7954a9f973f2cabd95611bcd55ee7e58bcf1c1a39d409a813b0be2044c0ba957d101653744e989d910f20674abf957b0722379aabfc0bf0dca19346e38e6d018a18dc9c187e51cd2393427e8574aafb103c73a557ba8d2379a7e5c5f11f9655464338135022655842408dcf1bc60cdc403879725a61c5c38f82b31ac13f2e09a863b0be2044c9bd8fcb28da18ec2f8864d2af605d44038bd114ba274ca958bc49f97044c2f8863b026a4dec7e5864d08ee51a41f78dcf1bd2378c0ba88072aa13f2e09a863b0be2044cab8957b1f964dee1bb839126fa4dec6f1557b9c1e3824aa5ca5d13363d5a7e5c481026a18ec09d85f10c9a044c0ba88071f960e2caa58a5d13a62764482952b10f2550469c819d1b2e073405f95798566557e3b98100aa97201c737955f1a7e1e5c96981cd2a953f2e0ba813b0be2044c7e58a5d2aef27544ec88b72aeb21e40af819d2ae701bc05f80fa9f97201c0ba81350c7619340898e6f2abe164c3cb8f5725a6257c38b893f0566145c19e8fcaaae355c420784171b6155c6707840b1b9155be43393c0aadb15ec2af55298c8a477ca94556b8d5a1eaaab4c3830f6225dc488918306ae1e441878342aacf219c1c1813f0f6207841ac8913121a21e44d8819d1afe031436d8ae315be39a472681c98eaa072281ed0cf217a0a4c81e55658c8a18caab1c75901be157aaafc1751b92102caaf5561884a219c23e555f900e18ec6d089211b9155761f18255217d556e0f98028aab3481452e555781560be29e0c41f08f9360633a83288de319142dc41c983924f04316850b0de23602aaac41f2325554e1bb8480a5bf4b7c1285551aa56274c52e554f89621b52aa6c86706bd552e38b82b2924355041f182551241552648d83c8aa83201caa052dfa5be0262831d0630eed05360bc814ca3430e448d0492192420f22aa3d4dd14ba202c65e52d78f2e4b5c7ab5545881e0032aa1c425241d4cee17c933b05ed55061f1938ea85f0734a17553f839a092aa9ec17d063a47ac0c8553b883e4b02a9cc0dd232954de2e892c0aa6b180c67a51b7824e46daa99c05f013554ae48286e50c7617a43cb85a12a561f92a98d2d926e154be3298811237a0f62a96c71f0c1946c68d88cfaaa57145441251b18bea46c2a94d1f30b71524e0be841b292611da281c2550791045e03f84f8822b168c08b81150fca22c42d085010a0612ac25487990f262202a93d51323c554961b685bca97b544c24e4dd187f60fd46e85445a88a52f465f55238f221e5ca798c20aa43004400980ecaa3f17ec2b8890893a310b44e8551d8be20e243f1551b86da2092a8cc6eb0de639faa8bc5770eb219642e78560aa2b10d44089514a627049c989551582fa) (q (ReplayFast.packedGroup 6 0x4b6c2c7937b142e18ec326817507ea0f8440394f92a0220bc6238c5b13a613fc2b38eb512794a0e96f934c81b318eca8b81150c822a5c9a6939f01b22bfc5838af9091e1e5c201928281b34dec06c528394ba266c2d04a15a9ee183206cc5770c8219642e7850d152e045408080d9142a285e6179283186d2856a7c9507142a285c9178188a9f34e7c62794f918d14d3631d9517022a56fc583840314ba274c48294f3269a1e445aa8af4aa2f04549558af6a69b05f49a652ab822a4abc61c85ed188618ec96d858f188a56fc3d78805187a123c3cb92ab0b414d1621a934484b7122412d54ff8d5e0aaaa63c3e52a594ede19b824c822b4dec08a49d1872607b44e8534d826a26a296fc86527d115c6432835e895f15c425785fb269a547a7efc1e5112104560d681149bab1f1421d885295c31f1421d9362954f037ca8b4aa590ca4d8a289c7590ef104562898dfd154e2a945ce92af1c3256fc71a811525b6390a08ac48f0c6e164c0ba813b0be219343d78114952f21949bc496f8f8a212a28ac93d1181144e31d85f10c82221c57083770716056c0ae8a9716fe2e5c59688070b261e5ca4492f112de257c00386bd2a26073428a8513138a4b7c5c886d709ad2a5e0ad838307164b6c957863b0c82193428895bb276e001c0c495132a1e52f4090818f02e62a5c2c992f12912257c49f85150a2e144c2c78fde952f2a6454b8d251baa559c01453b7ab761c7c9788e371bee103caa088c729b92b86443864115c24b6c5bf8b970f2e56644d985bd23062db4ae38b970a222e44a5e848f0db62cb44328393226525be2c9863b0e3e55044b789cb09fe259c5ca85a129fe123c5c84e1b8af24eda570c8872b762b845bf8b9f2b862e5a570c8870be24abc5708e1b000e06240898641031e544c957813b0be2163c080810500b601bc81b815f039a22d41549599037e2a648ce4ae19bee37fc5708df09c3755041f189c3139626544b38e1b0f2e531c71b4e1b8c7648cc71b92171c35571e43291f4ab8b1bec3bc55c3ab32103c4e994dcab8309fc82f55bf8b1e198aaddc805100e37fa96dc86524f546f68de81708e771cec636873b090a56ec6be8c63187e4a0c0c48c6f02264b6c61187b106fa4dc2adec7b106fa1f7aaddc73b2b7631b2ab3c393039a559aaddc73b1862121461f863b07c2201c0c495b9822604d463195750f2e240aad6c4ff0fc9550631d9540ab57100c1fd8de8ab4b25ec029838c8e7706b439d547f8f2e20a2491cd0305fa2c92490c40307fe372239dc48512460e0c6eb838b1a4e0ddc71d873b063a4b6c71e892107de105c1b581ed1b6d248628895ab0c76297440489d30e3e1b940038d7d039a38c419f811329111cee49184851c7624846fc88070706375c0ad947f000e56e438f89d325e238c409a95a508761ceaad2d5ad14ba38f2490c4851bf2201c0ba95a51b6e2484003947f8716349c0e6815b031204d41598e310e2e4bc297fc3db28fe0f62491c4851c76248c6eb92ff1bf21ec46be95311c614bfe20395ba9247121471d863b0be21444491831d25b638f43d788052b561f7c97f89b10e3e26540038a5d07de105c1e982631b6d56ae3c887971c6204d4a9483449247121471d95bd090a38ec6fc880702ea18ec3268b992b760624ad78113026a56acadf859312465222adfc4fd09fe38a406f956cab7b12146fc95a52b7705d409d8485173256e446088b5033a02fc0c481132afa01bc07d4921900e18ec49055b9890a56644438e30ab6f0ffc1fd8dac9eb7202c7ad882eab6b463cabd95b382f618caad8c95712c956bead68df90806383aad6c3f5081e38f2ab6c7552ad91cee3ab873aab5738c41fa8e08ab5306b461855a5ab4a0ffc1fa8db0ab4b56946fc55a7a8ea001aad2c40b1b6d568e10484b50d9e158aad0c67f0d0e1f24a88559f8d0e1a0c24594beab3b092422f8250ab3713dc3b884f2968b17a45a24485a8461212accc64d02ea201ca95558f80b603b22a5c42926c5024604893b0890b152c443958f0909565e27184e113814b9e02592e6ab2b1c3413d5593893a126c8f980450d520942ac7d58f2b1a2c12ac8c7671095563eac692a1074621c44e2809f167614445e494bd1756123c0388f508c3322c430c558d8c8248a208ac80b081e53744e989d50dca0452ac5c33b0311562619b82a8ab0f0b8c444428b85160d02ac2c6a504a1560e09a91dea363191409a91b0ab0319c43e4557f8402080c0348368aafb17c409d815eaaf702bc13d55778e1a09e2ab3c07d03e60922aadc1bb037e0aa2aa8d551081e101c6f455519c1e10546e7554d839a0aa2aa5c5d10ba60dc2a9bc869083e54dc32d5547aa8e0e2c1c18d0ea953073415954898bd23d5a9bdc641234d152e2a58188a0d3201c9784b2998c60e2c69c4887826a06222a5c13526f60e8c1bb9489032a152c320811310e22714914865d273e1594594879707222bfc5ba87b1174a2cd436d8071110d2ca61d1809f273e044c3268f6322320cdc1c8906904462ca459a8b2f15da04fca54554797ea0e0461054c98ba2174c1b754938ba617441b895092ab5522619d937b832a152c950c871090149b63c48816a3135224207841516d542ee02d8096901320144044e698ce61a043d54ae18f5e53f256ec7c510a125be40386bd24d924e640388051c1d) (ReplayFast.packedGroup 6 0x96c9ba81730c5e22fc4b2858710f614dc08286af012612824b2c80716522c94681934307c60954205954912bd22fea679375151234648ce807d18391e4e72a946d2686257c4ca954314ba397a2c0c38b07060f1c2c08df91c42375c54e8aa11c62349c40386390f2e559c00383e31052272c4b3815b268516061c583c7026a388454e8aa112c903f61e380fd0f2656c46be8485187631448d085808f2703f430bc48518a630c440381892b72096c3c945818aea307a12dd375022f18bc8a040fd878e03f4ad88d7d090a38848d08c0881fb17c407e83c7090a394c4438a1f0312044c0908131182a30ac40393750c5e05ec08b879726bd045e60a81750276378c2038117136226ec45f82b9033a55ccabe411795aa2b4c0148de31afe1b5c7048d390c2e160412d81169c130e8c03e94a329ca3822729c5f1078e221c72983910312044c8df93710f5e4bd49ba862f0f2e4c2c403935fa5a64cde38b887aa617550c70752f5aa86397a8dfd4691caa4dd4317817b1c124506398887a9c13370c7048d9704e65572729c5f11bf2388471888070b2618e43cb818902264d0c9698c4792be1c5c35e84fd10f530be3239375237e467403f93c298134b6461540fd81fa1f2c4438607090a06240898c091857377c9c98e54982b373c9c98e08943f375c71885758f6254c207ec3c701fa15d499b8c3e8aeb03f43e588870c0e17942428c6318a630c440386470b021e5c0c4811325a61c5c983937481fb0f1c07e95b1266e121471040fd82761f2c44386070bca174c2e883c7090a287c1c894690312044c09880fd0aea3026323858126ea18bc29b84e7278515d60ba8dbd1caa102c2c986392686257c45f86bd033a13f405f80c50aea394a07ed5091c122a2c70193710b024dd43d7919d1c1e01fc212943101f9287e0c481131c4237e471886470b02201c2c986390f2e4d0c969895f0e2e1af427e853a92cb575c69343c7835a03041e387e3160a17fc32084850cb2160c5db47e3a8460f1c95784850c8203040d68a21143e259462b8c350b0a05d41fa8733181e0f7ca79812102621f8c63a880b105e274c90e83c904aa306c5fac101020a034402d80288fc74b6c1e3c0c101b306b4a118c6c8183508c24283c725ea030406c89d512ee1ebc0d68afb188e15f4985939f15fe1f7c31c84612a0512662f4935e878f1134060883125ea56fc06c89d910f227544bb89d30dca487440284030f5e06b40ca8641255e47549cf8189022653f4ad88585272e1ccca679343185e30240ba83c707c20f24222849904a6095409f8c15033a02fc8a043c7ab6247540d68c2f02ea4abc32085850e663024798813102421f8c1bb838708c22fd41e383c9061e0954080949301a230523f1d2af0c821614ad8939f1856044c3f193710db657945fa54fd890a576462886390b4953ce95786412b7e1614946862f10f614dc39684a1008a041297ac0c101b2274c37281ad0312044c093813518c618e4aba4c698bda53f2610c5ed25e90306a1180c08c2f185c6f192f51c9130762c38104818357a40d6844d018253ccaf48641035a57acad885851e62198c2f292db18d2575461b44998c823074a918499184157aeaf481ad25b63162af4c1ad090a314cad895eaa9e757a45834c478f221e5ca798afe985730acaea8c46abb31e443cb94f32bb157ae61883e1100e0624adcc1352b7218e463155e9a5762bea399c1892a26063c09a862f0a7614dc39984a0aacf559ca89919d26e9309e09d813f184d259622689652b62315aaf3cbc91756123c5db550d8f22526a0c2c1852a1957962be86411e6216149ba85f3020a18bc04492fba5f614daaf1c5850cc52d563cb8b5492c7191c4b1548da91a0dbaaf0c1cd296936a61ff8da8abaf161caeb55df8b0e0402aeec64112c5576e13483daabb3121462855d7a51a4f2408255d58f2e1262ae9c6412435574621693a8ab9f044c9b855cd80ca03b2a7cc48f29f24c0aae5ca970eaa15dc30f86210ab657262ee884aa607159c981548982264d0e31c9488a617160c33144998c72164c5aa89c313961af44b384fd268501ee4a185f902524fe40bd8179093200a403d930aab87161c29c54f58c722d520b4c12902d149be31f856d29ea49baad8c17d26e95666398853a9bab1d5c6ea52bb90ca4db22dfc5bf2575145e28b882aaa5f16343bf552d8b1e219432f551784c64f8aa85c765261d516e20a945aa9f356c4a7c5501891e53e2a7fc865264953e62f486370b41253e4a78632a9ef123c6f14bed824e2fb29d7c7c725214b7e357849a892f180c09484972a164fe424392dea71f07846e353838f624eba9a6c301166d4b7e8ce8942a50718ec1f2938e890b508c24250258c762d527adc0771126232a39dc17d1285121624289650e753ad646f889c9c37129c8124c6783da09324b2c115018225945824c5b8eb2157a50bd1f329fe127a4b2c0c1022a545cadf8c6726f630d431b859325b631d49578c4d0bda287c51086410c9a05d44178f5b13a613f427f86e518c24e0c70d81132a4d253e408952f07b2148e389850e8183271406040d988062972061c94509a1030631d9517022a0364941939f142e2bfc57c8afd091e1e5c27f84a70ace148c2d087dd12be259436d89512372253c2a784d30a420304061802d0e3e02cc7ef8072942f))))) (q (q (q (ReplayFast.packedGroup 6 0x1cca594c58516524dd40c4862f009214daa70d58d1a752ca6af18b288af31b94adc449782fe068a043c57929c101ee2fc849700f6021aaf2caef035a2c2a08cc109023141fe108822320fd57667a184cd2299142e2858562abaf0aa4aca82b28a2b564427f8514abab02ac13d55d184a2092c02f82089247248c17f83011aa956fe21b81832582464c2f09411035556ee0558272ab7347bc9e1559182ea04fc203819caaf7191c282856f2b3155d60279573805a01d27bdc05b0132004c07842a185423dea4a7c8110ca6253aaabc2752aae09e2ab3c1831022341ca0883d8a8830854a20555d8e2209e2aa4c65502ee48daaa1d127069a446a4c2c7bd073e26123efc5f107121f7aa91c86927d1540e2fe865e896f156c2af84b701d94ffe30287faa6170894a0b40b7814a02da828c055058207a2825c05f046e027281fd03f20a208648144f8582ee069a150c2a11f0a0a4c14a8fd49f0b0a847dc829f27fd0a8615082a3052e3ec27bdcf8520963dec15293fea0970a6c9854f85a0963e1414c905a89770da425d54fd8f6a0d62a79c71104e953be3d883810d8153b63e28852a9cb0d7c3e2827b0e22212aa70c0dd29de187c311855d0bbe068aa6dc6a50dfd184e309819ca79f20ec8e48552a14705140d44d51882607848514d4f9022212a6a6c4cd092135261e5918e9a8f2cfc6a7858f0cc6354c6ac87971a8e356c432952d0cba49942e785d10c3e18846a68e191096354439b94f89a8f198c6a98d472b1a001a6a3cd5910ae1e5c2f480c12a0e320c6a488d5279e351aa36c58f24b151162fe88610cb550c63dc885f2601461e1f783f7230e3522a03c71304ed46fe8df8342a79f56f4717d205104d381e2fe88611af537d66fa840f07ea38ba6facdf50806381a50fca1f288904b62f6812ca55710a495552eb8f824baa9e1c5e729d94c9e0bf94e090fb1c4cabd478d86ce0b741e5878d10fa09ea25fc5ef097d293e0478a4e8a9b159c2a6419383264f3a98cc64b2631135e2f384d690c71f14993454b8f72218c2a552dda5ba21429b0c8231e494ae62e792b8a6bf0f5c1ed82e308914d2e398853ca6931dd43b78538a6831cc42bf853aa61f10d4987530d8eae5262985c29d1ef94bd613182aea5c720144154839900a20e296bc37f13254aae4339360a4e7267c300927299fb17dc67e52a98f2a1e6c4b84a7790da29da94cc13103212fce1c4838717e549be0e6833e9b9b102c6e652378b2e4d2a916c28d217946fe9a4833ea37b1dccac851b18a0a157a8d4c5050ade14ea8bfc6fb09e14506136922c9eaf03145e04f318dc2124449a898c9d4b26bc1b9414d82420532748c3912361394e4b281908ad714142b5930c9c871a3440a917e9c6f1f1421288509c6b14142b793409c3315ec9a04e098dd213d26d4cda913a525764ae819c825304a40b34df79cfa29626f8c5d125c537464aa894509a536e620b8db69b6b536c4264da9a43a0f2268cc6af2431340e0be9482988f516c7488dda96534abc5944c45a37a02b413b4c4385c60aa261ec37d0712308a615c48f18c53056037824e965316149ba862f25f51ace02486b287f70fec6d44ad3925a23924e7c4851a5d06662478198830b1ebc4e7411f823e0612514c0fb020a02fc2b2854e943f100c6e849c1863a574249fc2171d49240e0e081bf07a521ee0d68c48878f049c514419781be1d644c040fd832e0f1c07e8c4310f6501c2428e2490f70f1c71d80fd9206270449f8903032e0f1c07e92db188a53cc402811325e21c5c43d862f26e924fe481893f1383501c07e49bd8e620aca49fc903032e0f1c61e95e301f9240e0cb83c701fa12148ea8c3a89a7129c2b384d2906b019410346c1827e104491b457d8d5e1ab42d84197878e065c71d86c1272e21940cb83c71c761b0479885f31c6a164c2be8e190b9e17c409d8e43106a56c46fe48358f5e19340ba840f101653744ea89d9116221e4253819d1c5a02fc8d446c1878e065c71d8155255638922a2c9031ead14062f883830f624c6a0cbc5012b62065a280c0fd032e4aec2be858f0be204ec1e3864d2b7614042c986390f2e15143d78c2b106e20d420787371be249bc56945458c72164c95d83c72b7637fca7981131eae311c9784501a576163c3318e371bee1ebc0ba840f106e276443c85010339065e07e858f0cc60f1c60a8797032e4b6c4e08805255a2ca20cbc3c701fa163c3318c150f2e17c409d864d137a0ee42b889c1100a1ebc6158a5d106a065c20b85450fbe0e2c0ad8a1f0d8236d22a2c7370c72164c4d889b312d624fca9584a509fa15142ad8e1c985718e42f88c2a937b0f1c07e858f0cc6305431c85f102aa26f440392db13821ebc20788371857274c4ea86e512ee4b5a60ac4851c3d3026426884b0eae1102594c4851ba52b4e95484a71be9287e24289d11a4127060aa81151c4d26f69558df29377102c6dc40fda84603f24cdca5d13364d0a4b2c6470c5e4a648ce48bf8c5e21ea2c0c62f031d03f607e85812b621e662428c528c2f024c37d89c12719160630b80fd81fa0e0c2c095b1090a1e648d08dde8f3356c43c9c3c71c41160607e813b07060ddc2428581110e1e4c6ef8dcf0f3206246f18a8115064dd40ba811302624d0c8ce847712be01f41f789bc8f270e2c1bb94690312044c09887930c8e) (ReplayFast.packedGroup 6 0x3032995c4bd25be4cfa96ec04f099a01d49d586e2a3870b2c02a91c3018e4b1e45488e2896f12dc07951ef8aba1d820f5c0530d7e087c0f5472184261afc02a94268db31b643904e658d7e22ba723c045253938162ee87f69bc304d4a944d338d021cd25a2c59f007a1c9e08487830e4d16f6732885d1a663964af68cdd168a16f472f4b45abda33740bb8c590712397c32091ef1a663964af68cdd0c721e5c42e8b4526861ec446d8de113922354a7a8e049a67397c331858f1771226e0bb89428b7b17fc09395dd1136397c7328e0506ee4b1c73185e90f2e53d448289b32b7a16f46f083931a661b6c4e28e46a58f0eb462c81ad23f2337293fc6010f7a0e7c995495192a24f0a23fc86d08fd261e4c38631258d49d66ae85e2a4d7222c37f4a29894e13fc514520f8852483a921c73f24d548f63dc923c8467078411952418f2e1ebc9bf523f8c824a2a4a8c95f12a24c0a90fc7b9258147769d392dc99fb1ea467e456d8c7e15b429b46fd8dfa355a046c08d02d9461e40385930f2e25b44e594f4a1a30a7479e50a3891e134a839c48f22053c4609a91dc9d7318043ff4dab8c0249d26adc40d0e7e202c41e4d578c0213e26aac6470b0214f26a9c1c1037a0daa6a6c6951a990f660c18811086e0f62457c8af03d1351e86884cd1e2133d621f80eb10a618b431885630bbe06aa653c6390f2e487a64bc86715c1320e03282df04012fee8e7870d0f4209e25e5c3ab26450f760e081bf07b92f263d895ce94d305140d14a6794ce29a4af68a22978f10fc94d4bc5962612145c943f587ea2f1465383f3192d2f161f883f919312eee26691da9763194ca524ba5a7ea41ca5cbc147136d0fee2428b3087eb0fd41fd4b87837a06fc17a4b759b5e326c2038daa967f35545ba863f167e2fec98e936d117a4aec8d785d30be621540038d5b1aae354c6ac95ed07121ebc6418499230e55625bacd47124a355a59fc5ff0c8219642c78b3e96c30d7ca7993ed10952cd62428dbc96370cc40c444d7891e135a57fc76b0c150a8e34e82a3282d2a5e0a4836e81832f149bd80c0905b060c0d28f85026253ac0c780ab27c503060608b97178a428c67a882d1796215c5e449f790e24992416cbc50c822f140608b9710d220b45b089f5885211f2416c0c1172e2f14434847d178a03045cb8ee3163621a49218aff084a2dd44168631288a47d44a38bc7166a551cafe94ef12260ae48f7957c905b03045cb8425178a21a4921882d0cb62dd415a8bc901822e5c5e288690ba217ec4258947166a5154afe809f03c23c14784881f1dfd20b64168731178a03045cb8ee316362e1c205886924862bfc09d8175105a27dc4fa8bb12b8e2a5c397872b174a2eec8fe84a70ace031442587370aa120b64168bc8969b109c23e482d99ea21545a68bc5170e03045cb880707c6585c5e3885717963b8c58d864d02ea19046bd89c526da4de432e85d1174a2ec45dd85650e3e18ec27f923f12a6241449e882d1d7a1f443b88eb8a47f13fc25380c1172e4c0c2a78737018a21442148b6099eb2f140608b9719ea428e4378bc699eb2f140608b9719ea2c6c2428bb1117b21c49b64503881a140c45e934e99eb47e45e2495b884e11da281c80707c6140a464c3510c62261a2e1c5c30aa503065e280c110aa47e4b068b1a81832f2406088c9179503064ad91f9163620c406090a3178e17f40d68cf515fd428e8fc95ed1635256e5c391f9163606b4aee8afe91932f248fc8b1b1c0e57b45e34613863a54322abc64d12aa256c45888c90c250fb62ff81510c9e1f1421e898713d2428c1f6862b0cb2178c2ab924093131ef44c44d3780d60812305c883101a5262060cb752c2e2f1c5e283f11796296c4eb80c112ae2c6c3058aff028a58548ca85650b0615dc05f89c517622eec91f8ba48c170f845ba83f12c2e2f1c1be8a5b13b624c423980c11636275448888b712ee274c48289d90c961ec45e2813d0be235fca7e86d70432077c3208177166a49fc5a682fd2a822d845d889c5263a160c5d285d32302465417780eb0ef22eec38b84a71a6e182c446527f839a0634126811324fd585e4928bc4ac2b17fc9295613828a049c52bc3ad14ad5846177877cac1f10bc94d519b82a24602041c1470106466ab06d325035a2bfa99ed33d10a5582e396868cac131e9c35287f8ac0f05440d25605860a23ec46f9436ac0709dc20d8278ac031ee442855ff85be1b3491555fd95fe2cd40388ba4abf71aa4250465f8bfe197aafcc5d306c6002a9d7c1490c064eba49bc4ef126d57de39885388017002c10380690bc557d65508ae310ba2b6aaf9c4e91a6157c66e38dc510ba36da4b0c961089157be361820d241957b642e80c0abd70064009809aabd30a9ca3955e397a2215c5e755b98032004c04b503b82c606227bcc28920760a941478f78a9c343ac82a820d211d4e561b29458a3930064009820504ca0772478c8e511e207a4002825e9a8718c40d54d3790b24b8a698c6a90dfd34b643893789a0b109c9ca4585967234eca118bf929c234a49578d2d035a31fc0438d370b0a34c42b384ff094e190493d858f10ca350442a86591a86174c4029195230202fc06d83ef0a9e472468245859a76508c5fc94e11a5206b463f92af135605dc2c2928d206e04128e4d1c928091cce2c292af0c82)) (q (ReplayFast.packedGroup 6 0x1ef46cdc65502a25442312c6290c4a178a045c08b02091d1e386941a8e8b37241f98e0e8cd31d1433487469b2b39cca1f8e3c82371cbc08d4d91899e01da6c6c70528150fb62f383ed2785362e3208d2c9b130aac3b1897c9b0f0ce43fb4d838f0e56043d54d71a3f22502269c4a7091e13fc26992510a9d305e253939909a52506a118d590846109c21583ef1b5a37246e28c171b8e17c41c1885724824a046e147b38c9217262538593091e25ac2e4894112ae1eca6b2d24d248935661d394d09a9b056c4cd4c9390ae4902645ceef042e40aa644c3a70901303e0ac8f429807010c04e42f1837e06f406d842705e12d4e4eb895726052d1e1bd837d1819298e10790e092931ef437c839f0ffd021e6cf89491b4622d425e80871aca298c64988d51ae2054401d8177231653c493e8641230246540038d591b4e0fbc05f87af105e2d4c4eb953912ae365474b84a726064f3c2c78d9109fa198c94692fb00820412531d42314c6303a043d423181e021c6498a63835a367c003958d16a5297e43295ca810f508c607813d1b3e25246d187b107062d4c4a48da3116a17b401d80871b2a192425392811b36164c98d888d0db62764592858f14be001c43888bd074636442b3913694bf25246d192db26f6369c4178d70945317fc4388d7a93031904a9b49598756093a4a4d46d16a523d62428b50916b271445a48f381b6110a45ac8b52c2a163c5a348b5938a22d496d8b46916b271460188b5000e00ec6c581ad19122d1c320946d0b1e361c33186591b120e242f88d830ba64a5492048e7887e4e8a45dc5e90f2e4e0a45ac9c50c8222d245cc15b248122d69148b468f67134c0378a2883331ed4209854c807700ec42a927b0332001c3d98b5110ba2d4a459c96b12be5402440cda51802059a28ac1750a29218e0de81bb04951ece8e2803a8977363425d473d88de436a03cc5e7091e159c25380788e731eec37387fe8b87108476945a38bc2461404a8009233d152e3bf93330ef908ce09e92d6807700ec9bf8232818725543e880c284af00cc6a6403b9b3e00ec9d3823280b3109456e874f10c500ee01d885504ae1fe437c8b250076215412b924b0c021fe43dc84932846302c02c8b3f14ca298430587550dde2bfc37387631b26152c17f800710c63584a2a837f03c2422c40d908c8a97302c6c28b2500e2365c2a594010a72363c92f90728a973c9440d8f2286eb17dc3ff425784ae21543a7831125d90d4e3be85870e690c4631882db8c42063a16cd089044a41ba12bca6514c221543d38e7f25da1d2467b4233800e066601d949480b3016401d885514c229943ab81990f72182c1aa405984660164647423390aa1d5c21f80a106ea213a02cc03b00b206669d3920f000d01662a595a6807721540cc8c8b0f7200ec02c88bb000e028464783ad28e901668e28198807f41c47fc82cb215d00ee0cc8c8b1c0e066401d83a10736001c605885519162324a3b403b8332170c3028c0b2a1a2c942e18b3f10aa066464583a7000e0bfc2fb86010fea17942e985cf0f720ddc6cf8d611b0a365c1fc813d00e218e40d68b4f191e4b0c0bb919501ba35b405f94511b2600ec47a82b91292057c089928d2146363a01dc4a70c9201c409e81e114be298c5328a610f720b6c16c87370e7a1ce412b92ed0daa39fc347803b02be044c949403b8b26078445988b51172243402c896b0dca239c1a987b304660c44440803f0076168a2e1c1991916543442a86150b862cfa30ac65328aa55fc31492ec8b87066464587b92a1a2c941bb8855205a0fbc8d6953b1a9e10dc003873705fe1d546b08c8f1b26078409f898105b623d4479887912b224440ce83590c2a170a8d6c199074e5434592800705fe35840f080071b3e35b41f09070a05b322c0cc88550f722134406960114c229944418a590f4e1fda7fdc22520593dee17594549e370d74a2a4da580921272645c8551916245c0cc4c8b91764dfc0034c07884e04ca45dc3a703310dd631892ce83330664a13819906ea3584aac88bb2a1a2c9442a8d9d167e4f4464794ef122621e44c095912ade35b24c0c0bf018a2d3c6c987552ada260431695c8968721e4ac848bb8332556421495dc834f06a40d385e10c624e720ccc3752a1a21540cc844d264a0eda0ccc3752a1a001c42a86410cba15946bd85e523ea4c949f488bd245234b44d68b41164a22ec6cc8d83191a1ec40cc48bb964a164c5a887b11176300c0cc8bd891771ec4592813d24c222ec5a387b1164a066636d81989177322464586db09a90666592813f0182164c45d8c050332301a45dc59300e213545a5437586ea0e4400343ed9176057a1bad3f510aa36941ba843d29d64c94af24375aa1a2c9442a8da515c22cfc17f87c515ba21343aa862106ea573c1ff91ad01e6525c7fd43758f8a213431091f50c622b743aa8b2515c22cfc17f835f02a246b40d583ed1ef650841ba832b1e360fcc5a14da59b4a216442d8da2ac1b06b40034da59b4a21746d355cf99222174649550daa1a4714ae7550dab9e2154a8683a3000e217493d8b52aa1b5434ae755dd90aa11f2ae7c3ab1b3a367c42e83a3000d55666ce8da110ae367aaa3d1bd0cb954365a894eb90aa49eaa52c6410cb9509e00393f59b3e4e9e42e8d9ca6ff367c42c8da0a4bf497c6c2534f835a) (q (ReplayFast.packedGroup 6 0x6b44f243df90ca008c00f8d7b0ba2174c0508a1282e70b440b98855298a0f7c50186410d0e0ee434188172a92005c0138023003e153c56184851481153e320868707721a0c40b95492bda28bc522950714690f7e320868707721a0c40b9549298a160c6cd961514ce0f7c5108a1d2bda28321efc3df140606b45218a45128a28d20b9d36d0c82193c16883b9065219242cb89b90a9e183c501885d298a567c0d68a3502e628bc31b84ff230d26e699289e08c1f27cc2a7c64105a20ca453f8d7b0cba174c2b29195017e280c2f784a70c9226e42a7860f09fe2b1453e885b139926e64ab89d7105e282a4c3d2db0b1e193c1dc8597130e190493d96152b3e21543318177137228740d68a3e937303f451a8a432a0e29124c3c3b90c9e165c320927b299e567c42a8ac101fa05dc517494587ee329a415c0db14d11f961688ab50272197c4f8858f25b6533c3318ab915562adca838aae827304e455946f189a203022e4d0cf21ee0a148af44d1826a1bc209cc139159905a62c395f682730b4419487e50cbe27fc56d85ed027229441c386db01fa28f426893030e6e05a492e8ae682d32b6c52886db0ace17b425385c9130e2b545418c21137246e4927806f00e2286c2fc814502d1134656d86db0ace17b4253895512ae25dc4a289d724ae493c268882f150601c42478ae713d2286ca608ad48b931b6c3ee8ae282732b6c07e8a3d02722414571880707c218ec415871729524a0c532413982ee159c27f8adb0bda129c324895313a64c0c2a7882f0e6e02fc573898703462a0c2e9813925aa1ec42e48ad48fcb0b44afa465f8cbe27ba279c09709e5197e3f282d115422a1c4328a4b1546121c00b867f0cee007c32f858b272e4fa45088a8f0dfe0274a4e86db00e23d32543c2d115462a846d283b90d061a1c5434da5945a2aa6a7580fc953317d496a465f8b1e197a3f2c9ef05a20ca4243938d151e2a843f2858f1546121c34386770a22159c5548663153252743d5879722ed367e414890524c5366e323848709164d2a567c487091217ec2c4917e86a310f41a881511a852aee42f8ae0897f121c245864729750b4625f82d11527356455048f3a30223cc8ca447f8736108423f41c383863de23f2d4cf152512fe168886f28da27ba168c4bf05a21f94a3689e08fcb3c0425fcabb097e0b4419484870b2e122450d8605159a13fc3f28ae717622a0c57189ff1dd6217ca188ab314a2159c1bc8acf0d7a4fe456a46bd8c76164c24785e70d7a252c4af852115a3206c2d04acf890e4fe456a848f075a44ca3f2c4ff0c0a05d4324848710164fe456a87e513a62b8c41394b0959b2afc565d4cf13fd2aee16883b92c26286c54ac5fd0caa165c32081771af62184acf4a87902e1904aa444bf947a0b447808a0c85a312fc8e282d10b6a2b52168c4bf238a0b445714a7f82a2008c00f94f1142703c48ca42d1897e1a0c33f8329142647140bb88550772121c011801f10b22b9c3dc80a104f649f4539820913fe533c55f82d10af328c455942d189fe129c2b3848f149a1cdca4c86210af2254c2a782d105aa41b2526c48f0bd6254498181591ba1284e25f8855035a245c51e49f3835a290a25fc4bf035a2794a368a3c929b17f4435894c897f1a1c25f83b90d06205caa4864115ce0ca425f868707721a0c50988172a92191432094d30c8e201c1fb8ad5157e164c5268a8302a2367c3008ab3094e159c4f99195017e490a526c649139a129c55989ff146316349ae4a13897e0ee43418687035a290c40b95490c822b8a4f9ca7329e22a0a4e6c13d262e247225fc1ad097e381c51e44bf897e381c4e648b98f7222e24e6d27d150512fe70383b906f60fc425f83e113fe273453281890f721a0c011885f014244ac13d9588939b0f843dc94cf157e55044e6893108e60bf453988b990be028225fce0715c50ca64f98ad115960ca47038acc865327cc5688acb149a22e45098329152a121c1c48abb1462366c5438acf24fa29fc3d894c3097d366e4f98ad115962044563c64f0c8205f491b49f393e62b3a55dc8b914260ca40d68a9493e72b2c52688b914260ca454a8d9b158e36944e189c9132a25dc4138abb14fe2b343de85fd13e536961948a95159636941f0937b150d36966cd8ac70c7229344008797159a24945654da3891e3d426cdc48729862b2a4f9cd9b13e52aee1c487af09312ab64118520949b2b2c1948a950c822934568885b235e2b32526c329152a381c566885d159d27ce0d68a3091732b2cb0a858f13e518f60be8444897f2b1c24c879713662414a7a44258caa060c91b4329959e2b2c1948da3159a121c34386770c8254dc90d8ad102263ba43d788570c7a2b1c9b8899b06ee0fbc23d4329959e368c566842514fe1ec40138687065222e45098383149a12fc51892812a622b1a25fc4bf159529365678da3159a215c5658ad1097e3b8c51848b9890e1a1c1d293f9024e46fa25fcacf1b462b3425f8ad110ae121445e8aba897f2b3c6d18acd090e530c56387970d0e19dc3d58641084a29fc09f864d0f62009c19480170cfe007ca7f8869142647d41c18aad097e044c8df83a3149a1bfc04e86db00e23d72212cacb19f20e442438a1329862b1c567842508f721c423d44259b462b342f883ef084a2b4442b88b91335368e4378aca9b3f) (ReplayFast.packedGroup 6 0x24144bb85a1104a1f6c38b86d70a6a12bc4624a699ae24a6a533c5e12bf1298e1fa8b7494a710dcab34a138c72284a528c02d1d291a7e34f8b4480f318dc03c41a78856069a525c7c516c1291643694b294870a5498549e5850a2792520c2eb1e3528fe42b92b0946b010c8254a2f847a3a7a291c2e51a9102be0578522945b02bca034a2ba95a0262513d4af013114d629a8098944b2e1c99d4a23827a55a2510cd532415287638795b4942717a49184a11ab2e564a507c5972b3d202642b8808941b18dc94f4a0b81264f82503c40328b5170e366823f0b865162501c7bb0d9a0d524f9c81325d527c63238645243127ae2218d71089527a6176942093cf1a748be49e5857602a4a2b46d981b656ea16cc2d90db24644116822b1e051b6616c8efd20de08bc84442d985b21b6410b82191e651b6616c8f17043e438216cc215043a086c7904227844e1b6481f8215043a4122113c9e505b20884113907693cb40a4813822d205d1b66106821314c5125634d86d9092927364e690a905923fc24e6c2c30582403a460c29d116722cc16182c11ed922ce7c982c91ec920fe7c58fbb05aa3d9a41dd07922260b547fe47c985ce50aa3afcce319da1e5c67545d9883a03749dd45b98ebe33d22a6c43f0ebe03ac8ee8cf5107e4cf2212c5ff2a590ca6571885715cd06960e691ba813302640d242d1867611da0d1c5e90b26192425388b281330ca456583290132068c1688ae307be215cab78ae687bf121455f4329a6f602620d2c1a305a206945508aa913dd06960d182d1034a57b457141a58132068c1688ac71022069407e95ed140d026604c832907be21c454543df865221540d182d101fa2302194c0990652068c5458a85264a1532194c0991516563446041a3865202640d191f91515068e0d1832905a21f2450d8ae307be462c7a58a830ba61ec41c192d515aa0624089937110aa215c2ec8ae687bf1f241948ae305a2068c50d85f10f962a84afa838910762a0c3d8813d139a109456a8797093226c44d9890d132a24144138ae7086e4d9c1ef830f157e0d5ca6383f914ca5454539442595c6121c32285b9084a1e4440895bd1c5e2b9a4e6ca1b15061ec455083890f9657d4571811326e204d456a483b91aa0ca23e4c3290306484a0d2c85d10b62ba20d1c3290caa0b443e58145034606943e485ff10751f260d283290346538c0a2865505a21f2c5508ae710b6235491c8a832b420fbc1be85e50bf22b549208ae2834b0ca439181a38652026454594ff0c8219fc16887cb028a19542ff95110d0e1f2432c8177028a19542ff95110046007c0d281a308720d8407880f925c126e63d8813d12d516ce2d8833d0b6520ee46a95a09053044c90d48038e7e100441d447b88f6341a2bcd2c308f717848d54329947a290ca6282d108f628b404c8a2b065228d43cb86390bd21a1c3e586770f56217400b80270046007c5638803102229143d7857909324f6c92089b30e7e0ff44828a25144e20a41f289c1144515e600b80270046007c1be8389144e2fb4506447b813228ac16894c50c8228d490d9537148617a40898a4513361ebc42b83ef26de0ddc23d454d835a283a168c2d1124a15341688099151626e45738a3d115615e455049b9939a26e45508099151620c42a68a3d05a20ca434180230cfe007c43689e50836106453980f70ec22a0c10480c51fe60784a598a5093cb0b444dc8a77154127364dc8aa101322a2c16883290e7e251453949b98a9a28f42bcc1ad2846286a2a6c54d13fe2494168454d85a2026419486830cfe007c2a6946d15162a840c1841d1156294ca048ae7150629cc3b082090e7e354452883b108ed1536168946d0652026416889b9139a2a2c46a9285150629cc3da83fd15c620142a68578939b51b4a678abe93730b4404c89b9139a2a5454549cd89e60b424dcc2d128da2b9a4c3c41b08ed2516436949e92831ee442f8d4e918b29b42478a6a918302644f5465f932a209a279c7b910be4b0a1efc8110ca6122c2cb817d26510b4604c8a8d26f62b6a09cc59f2041026604c82d115b604e404c82d110e249ec501409982720b44a1183df10e219dc279927b0cfe007c240818907460cdc37f8391040e02622e0c3370311026600b801f0132279a203c42915490f7ea1183df02ea04e41dc832914362b8c09d880715962afc27f84850c76215442b8ae7080e27d40ca83290c921a0c011801f04f603dc53980c5033a2304462893d12ae17047468e8f057a154a203c40b080e29cc64b8a8287bf0f7c09c89e52b1a28f21efc1390652508c8fc93d3231605dc32a83b90b2e567c322938b07be250423b847d06ee21545738ae315062b54204924087bf2b8c57387af10ae356c4ea89771506286c7aa8ad48273261c1ef81390cbe26e42798a1b139a533c55f81ad147a19540bb927d128a2b9a4e6c9b9027213cc4ff49b9937204e24c3c3df0272197c16889871373271477589fe930f13cc5418c3d0f6227fca678abf2bea2b8c31d860f15322b52307c60f16a9251657183b90b2e20c4a83959f0c8a2b52279d2af09e51f961f086390bd2201c42e87971b3d13ce24380170912007c2fd8acf0b1213ca307c36d093114063018bb087bf0b4456d82d102724abc5014173827a140209cc65f05a204e43f2898702e60f7ca7f89e10a9f)))) (q (q (ReplayFast.packedGroup 6 0x34da8dcc18308664dda8dad4051eaa274a8d6c4392c0d197e32f89c282a7054c4d781872bb516969c085a4931f1ef421681490742263a8d5c7552469467e5b28b1f10ca297c0798bbf018a402a8c9c48f199d464633886f32ba146366f283f11c1504ae8a1845722550236095808ca30f1b949e1518584ee004c0ee517f80b603c22dcc43f0b724ed404c8f028b7310fc2dc80eb0bc206a28a0cfab21ed352e7fc8d4b215d398e21b91929a87398c7fc484f90a2213c2f08d42a26f4b0c21b85e12545071e35c9479038d44ce8998c228b63122c2d8513386f22fda889ce7f25d9438639786f30efd43362c195989f8f07b41c9942f138e1bac37983210d1a099c7e35057841a415a3e0c7c106dd42de2bd9562a15312c43b04db58c5a18bc1eb46a78d4e36d2851d4f325d942361d087bd27fd42262c3873102d250043bf46fd8e52582a04ac57f012a1bf283bc563013141ce2bf95c4a0df099c1574e598e621dda72bc5e10ba60eac37c87fc9cab093ca29824c99ab56fc1ec44259caa10948fc8cd49c3f077ca9f4c518eae10fc4274425884a387cac680c0884b10944928e56884b41bc72c80c1035a1094628506f889a216c07e80c09ac710b41cb814d1ac654f48a08cf2a0db02bc51f45b3a3e616ca826c417018a490a825d03527d5412628e8a74a073188c1ed4f879f0e40e414982951fb140e681c90f49f0f417482682991f0d40fe13f90cca07b514475780fa958f08641608667158d40be02986bf275940b634987d1115d40a62e785d10da9409e86582c91fed403e01992dc9e37122c78d4ff38c3e188c0584ff1a1d63ecc14690b08fe71fcc1854fc984723f227d5cff1219e0a647d54ff185060a047ed4fc98d9a20d27e3cf5705e53f1645488fe9f7340f47dc95c121ed3ee69c38281209d3ea6244848b0ab602627d2cfa51f523ebc14d8fc89f530a9414c90e29f4b436c7e1829d224d1e76191879c9f3355446568cb9081233ba7c9cf930ab538162e78e049f2750443ac8a2d0ab93de605581009ee71bac3464a998c6e2a627b6c1bf1eae463a7b2c77b0d8e1dfa78dc4891e3602627aecf5d27ee0a4c14c8f889ebb3f6c82f829521ed3d5e3ac809929213c5e78b9571194610346774f558c9256b2263c4c71eaa3f6414190cc9eab0a641408fa89ea30b048354f4d81f63d2e00c80131e67163404e4f1b8af6157278bd57119713c0e97b91a286e71ef41b94eb98ce246d26e6c7b91d712036406878710a5342e1b48ed29a1304f41f64d018f72213267fcd0b19fe34042048d089a17342c20684051a29342e68584131a39358e18e81f906d5352631688470ac53096192878e87670ecc2404bef902236d2531c639100a21641c487af0f2e499c24c43f587ea298c5f78405082232c25f7cdcd19512ae655c8bef18492d1e6a48b471ac530961c28379184902361d4808c9e0318043dc885f2511295e2bb9258828b051452b4d2996022e640d68b1c904b10dc4124d0d85ce016c2ac80f901e12fe634d803909212fc635d907a81e302ac0784ab995722fc45f78bf895732ae468683831a512ae61bd8bef1a25224655c88909dfb1a5c114917c9dd700b4ad24523837e148ca40411d823a0622552c33d03110aae8e3938b0bd631aa144c2ab051200ea3aec80d101e1d749e64a599e823d0c40d8f3c8787450c1e1911c8d5306f40df82f28d4f20344078a5927990f0e1e190ce8b63122404c8a27154a1d542b1457d8afa1ddc35486a70b613a7e2ee88509d2f005404d4e95855240d401d48af80aa1afc16088ae9d1f1ad473f4e8d9266426a731d07105aa43ca717cf19043e43ba6e8c15101b606aa6d6c85501f9369e21992f89b4b0b8cadd416d872a05b26cfc2df2b75366e2718c009b2b0b241834d51a44a0c1a6a4c389168e2ff20f3c2c303cd33d6381851f0e49165e0df85990b2e33d2683cea1044a3aea67ac70d2491325e36782e11da52fb610c8ac6948308d4520490b9142242a5d8c2bf28812e1e34887248ad31aec349822d0ad12dd61ae82e928a12d8636782eb04112d1611b8ed283cf08541a686c303cd2ba610a834d03cd2b3e15e943a959b0af438391cd04bd24ee49d88a301792b2e90a893e958f1afc8284045808a3462109c69704261afc3704aa3800a02ca49fc2c3127d2a1e5518a871c712b1621b88729587013c03a4ac18c5618740c745698faa1b7a1eac49107aa15a255cc1e501691d0e361943715a61d0a55bc543156b50dc557c8e311520322148c4cb0a362cc437d8ba0850b0a445578ab505360a147cf4ab59f4a0a047ea4aaf85220a74141829921910a4655782911f320a3c7d84291854a0a448574aaf9f7242dc14690f095572a147134aa98b2a5592551c7cb15452a9600f802301d92a8e6ca8a8710ae38ea54cc5e7242d2a5632392fa951f1774424855a951b1f0c3df811a950f365442d88591ce12a162de8e6294ff02ac0764a7d97a621645ea4a759f8e29d47e44a7b9cba21747104a79888225bc2234a758a323f12539c4bd253929be8c6844094db28fc3e44a6b8f7a1ee42244a3f879e52e2167c7c1059d23167b98fb2904b060c99747db9eae2d9a257c4af14e514d63cb9500895f0264244848b0aee156c39b8a5f14f619dc92c866314ea29e453787af10ae201451f85e90f2e18e44e989d50dca) (ReplayFast.packedGroup 6 0x1f1e9278c471991002603d87c700f61ee47668ed1269621fc0c48ca124fe0e7c4a4932321ce17dc00492419c424e0470a4ca1a1ee32848cfc39721cd32866938c3f072e44ac4cf815d042a303e7a1909b00be40da56bcdb704aa001a43fc7b9286218148468149074221fc19a8cb48f8f0c44986407b981e1f1cad78793228618245e68ad715b611140a4807b01224e7464ed4bd22991f1e6078cc919de33ac65c924f07ee20bc3d7914313aa25dc87b90e706ba2c7484d87c717ce547410c839318f9303e607879318f3508c3044c0f999233ac51e8a3919722c7463c8ae1195a439c3d8837d19da183c6718645026a508c0c6902317ce0edc9e48c0e98f32c7465c8ceb19924d2c65183f322861f1c5f3838922560d7484d92eb21ed2f8617f90f68f8f335c51c8a3d029201ec6719535199a52f43e343fb99120fea28bc6f70b1a584408044fd9cde123c72743fb8a2e13f4992926524f62f8487b84810746027c7a1938302b2408c19b905f04460fec2c24be1a4ca35ec2f994bd229a179493d932523264d9c659880b21ee120423e837707460fbc04f81851e8657641178c7889fb145c5f08c9d26fe3b2c767848108fa10849cc84fd1cbe0e8c72d954513aa24442108ddf07de0ddc87b83a526de04ec6979369043253f227ec175090a39cc6f28e711016247431d89d3127a13f427f90b71ccd3276675851719de335c65c8be121ee0ad4226847d07de00344e98905036233b4466954128d5273e4e7858497c33c5c8a1844b07221202526c717266633b228bcc890a2d25b65d38071166d246e3e38ce28a2f145c48d8a5f24f635ec2e8840701e6402c48f8485233d247e5af80c5175d246e52f932524ca49ec6bd9523297a17448a6840717c203cc80590f701822c5458c8b1712360b24526491b993a123c65045179d963b3c9d3937f02ea3f2c23e90f709020fbc21492411b8a396c7388e8d0c76201c1e4891f123625b44e185171fb549062428dbd1d1a0e8c867924112fe426a9d3d42317ce33ac7e58cad275a0e0c666912b074631f40388f4313ea4e9a9d6ccad070644ac1d18b1d08fa16342148105274f31f46568ca31d5e49c29cece5b1cd6123c7255399979a4e2e2428bb2988f111462391428b1706b42c5533da7164cf45cd538b890a03f45c9519399b2464c6724cb3996632da9c3cb170182123c58a4c4198761214620458ba70603f42c553839606121457d53818f8e38c29bfce03090a382a9bbc0fd0c114dbe629848518d54d9e66e8ce9091e334a9aec48517713a3615b82bb057a3a329abc70d10fa1e8413d5351aa1e09ea9a5c3f50882450a3c9c4850f252f865f18be5091e2f822fec7972a49162e2c593e91af652f42fe914d189631542478c64a67b162c9f48d7b297a17f48a68e171c46123c719533b87ee2c42999c63b25c54cbe2238f172285205e3888816998f331c6614f6d9eda1c3c05694bea657141c8e796031b6940ce10b90329a6719d469953298826296a98bc39b26ad4c2e4ea891113254bae16082b70586402c970d0cf0f92458a96ec40d0826373a95bd2b701aa027296bc40d24854b5643893e8a44b133c87649219242489467752cf9da603fa958c1d123213a368b18e8d20154a8e78c90ed099643aa94fc2390ef1037604c80dd1e35369e0c18da6a52b1c1c02986c3059a2b4e0f48ad30e814a2617e8b6297df004c5f740c3a9f2030c981528396c60bfc59b52678eda03fa870c7b10c1d2fbe28492fa87bb20449618e63226e0d7c21b818317de0f643df87491266438468683dca4c71ec41be860f8c72183a77ecfa927ad324e348944c9573113455c4b558c722d52533c5e91925175e2eb8a668d0f12243434dd180623bf25fcc51f17f130964098c24887310e46e84a438d2e290a930c74f0e921d5404c868ca47b1444995482d920620b2307c85d0c1d22ee31c88baa38f217c91e51c38582581208ac155022926e62f889b88e8b471c3a24b5590ba2d52054c0a923851c8634b872080b3219c02c520f960a35deaf68aea8e870b543a145578aae35da0b6c14902d9479621f875a826f10fc3ab93d9026e213a5a9c58f14f9200e39f8b5310053dce19191f69cab161c8f24a8d8eaa15ec6a78a8d0ef535de27f8d768d0f19dc343920e8de710fc3ab80db109d0f761ee8e550de63dca92fd1fd23790ab639782ac826f04dc09192f68ebb122424590768eb71d743ad525da7d2030292cc2b3055e0764134826b0a45495e3b88104a4a302642bd8fa8a267161cacc4d778ace35da688cd112265493e2228a1f22850ab60ec82aca49733dc5e552499cde2164736524785c21d82922c755293103d63dd8f2b102a03d2921c73f16a65012920cdbd1bbe078469752398aba0262688c37b070a3442269c5e70ace134a866c63f2199184e1c98612a46f02649e547c7891e45320ffc26b04d21a3401487c703fd48d61fb84031975447e236911ea4633caca1447b78f761edc08d52258802100c65145a387fa100c65640958bba1be404a85a2a42f0ff41fb8dcea41f3d5c24593510131482e6f48d3f03c237228eec5d30bc21fda8e6c39f2645471e20083f71b6147166f488591bcd2a5e3de8a96a37700641044cb586d20dc2659ccb3091e32d224bc0fb233202249e38d5d092d34de0e6949b248e0cfa1b4c5e306d2)) (q (ReplayFast.packedGroup 6 0x19c032807d21360b0c8b188490bc6059430386fb29d105960b2818887f301ec7668ed10fc637142c2909b28aa0fe2135c1a719ae328c664826b087233ac3e38c7d072e44ac1c294cb17cd10e61af8cef07de1ebc5f08c7d21ee0bf46478ced0c76184c43b426b9992328c66b8a39147a069c04a817d1da2112421c8cad102233b487b82fd1d1a323c867826904d62a347ed850f1552338c35c8ceb28621c765f3837b242d1ae61be87b11176147c50941b18012113423e956f293e43dc20c81b11ab211f420c8481293e55bc2c583a302b60ddc1f789cf1afa1ae4242842514ce397235cc7b51b8a39c43608915242106c61f78009147628dc66b8ca3036233bc6768cad1d1a2334467863b14b6433c47e89d30796241488e933310021e0c38f871d0e3225c418686b903c6082c101909a812b05f476887e5268a213c6948b1d012a10b48a1890310560e84302925b294e1ce4377892a812b2c744278d2902fa4e6443f83b525fa4c0404a89432b26453487386d89243377ca7b8ddc90ff213c58e93991a522ddc5cc8b3706f20eb489547e59d9a3b444278d29034e2c743f2844902924e6453583a10c0a4c0418e8cb48fcb2c743f2900b01e61d544a09398909f2c7424083a7273120ae03d84030b151f965b180c527322ef43aa89408f5b1b9454c45858b0a07840ad4721a29a21fc0d686d99c4217be718848f1c2910e663e8ca31d9a3b442248cad03c2426c7bd83f9aafe17446a742cbab5638f420a8dd6834f450c0d382cb06be24846dc8e3c859756dca25807b243e38f20d3cca3199224841fc835f195902861968188801300240bb92130141033690a92088143002405080cd29aa036c0d390e705960fc680590f701f60904123823b1eba4564179d40d21350b2ea6a80db034e05dc21c882b274626ac48d95130a2e027407d41a793563284081c58d0201033600480a1019a040c06e90f721ce0e4c0a881811356248caad814d2a2600a2081c0090142033422689ab188e289c08180cf21ee053c07282cb219e3a340d342cb8db22224a54414f9356248c0c495130242556c01441378ace2b22081ca271356465480592e51f0a053c08190f7026e069e5388193297a1f920a7c5d3144e113448d8d11040244ac84d95130b6a053c50c809d093a3d0c8a6815925d6408c165832d0676433c0df91c6829f177c2e9858d0dee3c0427887a7243103364d580cd02a2462c4649539230246546db8e3d1c422a745508df91c520fbc0c9880b0e7e5014718916313a618dc3e48905219e2b5c1578e3b0e2e4b8a066c0cd188e11f487b848113d63a3409b90cf0db222240c4811d866e0aca066c9ab019a4f4465092c701cb163495240cd935646540d385d30bbe36dc6508dd7141649c469340a180120bcca7882f3014200247658ecf21ee039408e83f12286033407582e3219e11ac5d98b8916ee2f445808bbd101624743da813d09fe274c4ea891106ae2f3c1e2863b1279033608e83f121ee0ad40ca8ecb1d9e402c5c48b7717a22c0448e87b5027a0dec4ea8911232a53f40a78721174e15342f7820b1162129c066472183be2c045bb837b225643dc3908f43042e056459b90230df64eda390c4bd036a1bec12091590e42417a0dad513012d04765a68b9881cb002405082f302ee06540aa929b25ca250c17482ef05c6426c8b190cf036a1b0c38380e513fa2ecc5bb8bd1018206bc31b88cf179e4aa409240e580120bcc97280eb0132039407082b514d22a7408e454d9602027c4b68f4285e7028400482f321ee15343d687452286439c1ae8b6321360b0c15b92e08fcb4bac8a647ad85e6462c5cc454da59a0bce62390f708fa35c474690cf026e22243e4877722c6117c96e4137a0162d848ca40a1801202848c58ae1087a30ac8a140a1801205dc3d680a111721d5c5e3843f18a215342e885e10bba450c42780991dba038409b891b231a30f4354912b23ca54643bb877d0e5e1abc2c8955d09ee08ec179413798a21d5c45c8c3f153a375c71c8e3b070644ac1db81372a3238c43bb871711751eb600481771da24f445cc90f72506116c8a1932f267a2d8c7468b89219e21f444487c90e222f3c831949910962aa436b8bcd0f5a1f94060533da1ee1bec5b18e8d219e22243e48776a65f402c8ca8b6316c3053c16482c122c62d8484d52eb9b7a36ec2478dc29a931d546a4884aa4e3080493852dd8586426a963cdd71b6e51449388d26a49f57648ac4f5b829a00a2388c7112ba912ae1328ff289533d6c0d740cd8f6a24744ea8911116253f425484ab20a24b1c0665217875644aa50cca1b1432064c663d4bd10fe453227ecae709f932867108a9d154238540c994bd27010fc690b8e0f07e237a2623c44322861d141fd92dd1b6d30ae5cc8b8907e62d8a27ecae51cbe064ca5e84fd22990fee7078de9080a3722004c3fb0011303e57880c515f92ae65898b5b018a2e5248dcab9076e44aa43fcc53185631223e3d27f073e25249918ccd0bee4c5448d458b9cbe1214739415b9bbe12146f2407b9c42121471c40098012190493d89c527d246bca5e914d00f64cf4663407ba7d252f48a693250b164e1a004c07b00121f1ca65919f0f8e43dc3de932f02b61be41cf894926464cd42e983332919056e61f87bd1a4e0e5c895899f02b608ac10a8c0f2045) (q (ReplayFast.packedGroup 6 0x456411784cf04c2402ca08941b22c6426c1618eea84c300b405288912ae907167a1800921ee071412e807704fa06c48a98fab04c2426c192876322c50c9610b805300123f6c0168511127e0b0c46e88e3242a079444a88f7016a55cc18580a3014a132c4cc900b229a0b8c8eb82430255098638686b103761b3411c87632392475c8c28fa92aee0b7434683251b6a095e8f58536836312a40048fdb0a5e45340d8852680ef09740e28f4321ee0024288825722a63f6c01680bd113a2264450879f11be224c8f688ff04c214b48ac822f099e1b8c186957309fa01dc1c48053201644ac84d823513d114b612e8009038a3d0c12b8fdb005a144405e889d11be22648f6876304c33f6c7a190f722c624fc84d826122c6454c1538747201603fc8d88543169507a60f482b7219d095e00485110a5e45347ed8033017a22748ec82570a4f1dc48ac425d838a3d0c87b80090a22457c7ed802d053a02f444e8899114622843cf88df23b2224c8f6888511fe14b4867852722a614e4330877b04ba4564348822f287909767ed829d005a002428880bd1146221444c889d11be224c8f6852d219e19847668ed104ba426c029821720a201d480584bd0f9235f48f8425d83761adc243870f0d8e1a3402582e104723a1c8e489af059e09ec1b4825d0fda3092296c29d0e0a097c5c391588a4f144414e865f22c63b34768876b22b21a4411782570cc20c1c186914d0dbe149c29685592136414415f900b14da450a2acc2b50ab2402c52882c50712450c520912a8ab31b3c38785590f9224cc1af87608cbf513449f8c930d361a6484d9159229a459436682390096138469887a92609184e87b812b08f2001a0e2cf4321ee0024288905f0062088c7ed8f5d017a071444e45a780624e446e845a389c247ca2c2d0f7219e3ee490045818d2e1afc109898b131a485446981e9000245f228bc0330d2a2b0c9d5943886cb0d942f1450f85760adc805909b046e27a227ec02d10ea3f7c56144598d621162279c4bd07e1056e052815a898300e428d932d017912a63b3916288b31c3421cc2a70e69097e053940b04be426c15a82bb0d9a08e4915900a87e300e414e851f12762fe21eec1dd073b011c0c443878e1a1cd21c2c0a517da015455742cb81f2026a130d0cf014e2b3a0f1d05f0d4600e40e541d1866e1fe20d8c22f2832433c386802d099a1a54a1c902f131a264484d88d3112a290caba905f20160a9ca0d41af8c3e16020adc4c902b5059605e91e12899056e28d869523b50256348851f17750246271914c80f71fac0054051a2c63434805400980124dec004807b012226ac46a928500a2080484d8095274a053e6eb8db703c2349a04ad28501ba43dc0a789232a1e09a4039c0cf1fe5014603d8091001215e446a89ab032a05f47658ecf04164e9487b80e5194213f4873846b012a05544a1808f076a06bca5e8f431196453401984a9112624849ce85ed2bb2130403987b500a24c6a04ac8d5250a15e406e90f713564e940728ca108b6450c0d384fd143202540ad8164834f15ec9df4165a32e0bf46b0415b8f6a04f40ad8dbd14e237046dd819304d6370a0adc2fd1b1e364c4018d84812b26ac06e80e5274a328487381892ab60fc4067922e812301ec00488d500f600240488b4d173210cc8a1934517a20ff45bb409180f600249d28b9900f600240488095250643da04ac4f32c260eac89593230f2211645bb837b18de314c63687b50c7621da048c07b0012069c04890f725122d3a048d0f7012210dc73189030eaa02641ee40919afa2f3422d8bd1179e329c060407b801206c40b290f700f6024404a842d072e04aa04ac09100f602540b2815b268a0b2c8a181d10b6a145c1ce41d1875a439a0adc09521ee335c656815b191e0c0463e81d118fa1c7465641d1811e0ed46f8930082b74d1467792f519da197c526409180f6059404a8cc90122056c69389490ba626120adc7bd02fa0e12048c17d01224d1471e8e210f9643dc15a82cb02b6082c37c830b22b223ec3cf88df0dc612f465080d703de402c5f6909a82b7375c09f8c3f15362a7c693837f0b6a38ec718863b2422274c4ea89051222200499994fd0f2a1e6c38c871f03c6260c13040919286024436c8c9c80f7059487b807b02b610b422d914282b702540b2807b034e4d140be81d10b16056c09f87b526ee1e4c4a1808f1cb639ac2d380911cce392c135c5e70f6507469a28cef19d6168c6be8ce3194e33b20d3d423123501ee03d8cc882cb069c135816503a229ac1c3927f1292473498085f7262a1c821c3c17d233e0e1a1cec1ad198d0e1e6938385872e267c70a8385187e01c47a185b5180249021c2c943110249020e8c16504d6025403d81d121ce0e749bb41d1939e01ec0e8912b070a0e1ca118c6a83a30e549bb416584d6069c04a8449144e2044681816514d625043a4874f03a2492c4088d03144e43dc49183f992821d3c3a4881119ee537c08d925883a311244a0875514d6289c7668ed11b6e375c71480c520164b1c49986f9213643dc15b90cf07965044134911d01ee0d34031806700fa44ac2f1824d0fe207446fb416584d601ec873809504d601ec3f1809504d6069c22483f921ee01ec4088d03144e3b347688dc505fa3a346ce90cf151a09a4733906d018a191480580f700c6) (ReplayFast.packedGroup 6 0xeee2388b9880f71fbc3fa85b701820eec1cb807a8e0b1ae476d8f3d1e5a3cdc236851f17251ae6382846d0a5a535c34f82dd16620bfc5af46998ab20a8c00486130ef61ae434c871d0b120d3e1a78b988e3b0cdc36b91f30b224ba4060847117362e445c98b95173a1e5c03c46998d561a6235cc6b9097a13842c480090e0e11b45cc47079f86449c1f891208e0b2cb45c9822b29ad1ae6355800923e61bfc366865f0d3e08ac2368b2c8d3f420ca6b821716611a765998afd00e22e8a34cc1bb0aee15cc37f86c90cfe1b2c330ca870d4e212c6a48d4f05c61c4232fcedb1e7a3bfc7968f37042a11b428f8d208c270abc142803a8ab3002415182430df61be424085588b0b578c5e645558ca20b8c2aa8a3f2ba915660e991f30ef6073401d82851f4a11b45cc85770c82530c04c85590a661f4c5cd455983760cf473491e32436006413c45339fb20a748ae452d88ba447a295d32524ca027a293c7ff0b9e1b5228bc09b013e18145cb450f91be07a227ec22f042e424a279c06301dd12a62548eff1e6e08547968339066e0cac1928f411dce1a7c79444a9842e08ac84a908f210600cc34d8339066e0cac84c9013210212462cf881b0e4d0f0e6e494471b8d0b2e1658d3a87773b1c758859f1d310d3e5e7885d17990c9679e881b1e8107e60fc8f5a85e70bcc79d822b22490bce117822d1e5901ee36687f500f50b2e42e8d3c857b409c15e82bb20110a8e05d800884c30b7423e422384463bbc1179058844708941118f3a84bf0b74517425d9916088c1068efe84b308ec24041e9858650ca0f1c2c305923fba0e5d437077606ca0e2c64702e1059624490768257133428b40cb85be573205dc2a1056600ea053c1bf102a5572048cb3d165a216459d4077815a4dd2028c04f0191002600485111d9a3b4487b807700a202ec8a9809102ca010c35880cb22b2029c13e81dd041608dc120909b038a4534299852b1f5650448058bed0582485447b830b02560b9451f8610838b1afc34a84c90dc2262c4c69215126a2fb4248900b000250440f440a7a1ee032c8ac81650122014403b80090a223f6c0e290cf0a1e029c05c8899114247b447f8979060e082c10c822d213644ac02f890714820d6c1e141c58d62010c153941103ba402c11b82f282cb3d7482f90f70196456400485110395032e048876300a1024605d8077012209f47ae94730ef9024605d916301221df4028807721ee002428895e9219e1c1c7ed825f014e09744774091a1ee0024288905f04b2417c87b91630122402c06595ef2135032e87b905f0122402c8b180770d9a516411f8ed30196161417b822106ba44aa065d16321ee402c16480bb22a6150c004851105ba450c7ed80a50172226445088a512e623fc065866908060c22048d0f722c600242888091213608341618fdb006e354405e4091a2c601dc87b80090a2202448678fdb006e059205dc05100ee43dc00485110a5e45347ed80390176010c35881c504fa3eaca3981dd22b208dc84d81e322c6504480580a504c22fb20f1c077017601443588043038a09f40ee82372136082c0048fdb0a5e453401c851103c6402c052943704c33ad405a41e380ee02ec02886b10086071413e81dd048244ac11b909b21ee3eac07c80ab09022664abb82e313a2450c095834f16d9071602884a900a202ec3588077008600247ed852f229a00e4298852921ee14447668ed102ca433c38682a703ba082c11b82412136184c1618a3f04f2028ca074165814e2b3205dc05100123d747ed852f229a00e428889bf03c5024611f95fe80a301dc87b80090a22457c02881bb008609848ac869101223f6c29c829d090e05948b180bb2136086435f940d038a402c867805b0f92061c9ba41658d22324c0b2899d0006097645080b88177457c87b823713d21b3c8058ed305c2433c2e480ba8123457c13091590d2243dc0288077001214447ed829d01220a8c8b1825d2136086435f81c5219e3434a06900a84bb010c02f823704b90a8e8af800900ee01441308fdb012243dc14e91590a22324c4ce888511422404151909b04320b0c18342a3808600242888237052e402c05280b8812301dc87b84f30121098602881bb00ee00243559473048a0abc13086c70ed61c3c29c8487280257cc34687a319fa17dc79583370ff509868b1877b22be43dc7ed807700a251cc13e82450086002428884ed04c2426c36182972016029490680b9042a228c89588850672513434c9164852f016c165426189da017c12ec587013501468af90f70012144482f829700a209668ac81cb9fb600dc4df8a42838b1c1415b936511e101468af90f700a2417c14b869d00ee00242888fdb056614e401b9401017a0594321889d1146458c29d91d1110a14241518725041a1c1484d92bd219d02ee38291cb13c901468af90f720be0a5c00485111fb60acc01b8051213607148ac82251486474c46b87030e0a22848b190cf0176028c95e4051806e43dc14b869d00ee0024288820d13ce234446b88d923da22844428d8d00a1071603b905f006e43dc14b869d0012144402f86cd28b208fc1028b25056a0884895835d06b6450c88e81cb11a2235c46c91ed1142221412c805190ea513402890ce8363058c81b4077a1ee00242888f4304ba01dc13e81b122a63f6c7d5870d038a)))))) (q (q (q (q (ReplayFast.packedGroup 6 0xa8a165c6472352184c38782a3117a1d847b285870b090a8e9b68a86812b0b2c01e80950e921d5c15180090c260fc424081d90656533413a43f18eaa02640dd86b909010b2e01e80950eae0a8c0048721059649ecaf887b300760abc1f8877f2a5e16f4021829703120cf40b0919503b21d5404c874f0e9206ec93091fd1cfe1f1c35345bd81f649ec3ab95f10f6600ec0dd87c901560624408833d03b2148e3aa80990e9e1d248fe85230d4d0fc61658009007a0a8c04a872124f61d5caf887b300760abc3a781bb0d561ba42de84bd0c8a4b9c32f8ed30e261c1c2368d27042a3e3c84a83f1211d1f1e3aa80990e9e496495a8c088cbf197c01e47b385fa0bec69342cb801200f415180950e421d5c0dd82cb0c824c94ae391f3013e184c2de8705076e076452542cb859657c2390c18903aa1c763aa809903760cf41988df68e271d5404c81bb0d730cac19c8df68cbf1dac08245bd8eaa02643a787570ca6498473f86a70b3216f232bca4b0a7d16f68368a1c812b0a8c25480948147028c7fb82b71fdd0aee190837081470aec7a84095854600f40048a8724f619048fa91f30cae1ba43bf80950b7a184a04ac009150e00f4151864123ea195c374877f0aee4c9493d809f23e6193c309870f015e13843b086710cfa197c13d8f6d01463a2475f8ebb1d62025473b465f8c262a1c320921b066e1ae432f46e98d8e1aac37f46578546002401e8613150e19048fa91f324f61ba432b877f0e2616f61728a87077a11745a98fcd227e44e442d851f0b790ef65cf83bd17391c4e0e693ec8caf47d48f986c70ed6090c4da86570b9e030438982e50eb214b45ca8b93267e2e42389c7c90e1e21f48f746e9a6f62a1a34cc2e508f9168e51f847c8aab092c36795d08a6740ac7f59059205a4172270c70f0d9e491a165cb9905fe0b2a248c04328f901ee4d78370807b0024151877b0eee00f403d8583064b1bdc37c84a90e3901ee3bb803d05461dec03d90f121e61c0c00485a321d612443f7833721ea40647d8881b0649124649284810ef61ddc2d190eb1d5243c40dd8fb10c26147c0b7860b25da5804341848b02ca18842aa809882df1a64710403d854612a43bb877b00f643c4879870300120a8c01e85830ade15fc2c3871d0132191c35590f31d5206ec105824504723c648388a8700a620c43539519017a4a5442582b505aa42bc2e885e10bba47f47fc871301e605dc422403d85461ddc3bd807b21e200240b78243066e406401e927b0b124c948f9809f21d64ba419c8f192bfa167c87a403d8d56090c19b80090a660cdc80c800909c243ac34d803d06720cac87a849121b114ce949872082df1ddc355877b21e2436c0b7927b0b124c948f990eb0a661bfc04f86cd1e3241c410d8fb10a3e2cc2299c77b02de16248f990eb0aee0264320932524f6436c3bb86ab21e243cc3818ea91d5606ec105824504723c6483880531f62184c28f80af0dd214cc55580bd0d4e546415a906d0c6605dc53c46e99c4a39841c48c568a6721641dec857173505be86d816f0eee1aac3bd90f1150e57d41de86ff0d9a41c42998f19043618a61658d268a671aac0dd94730a660aba1dec6ab03761ba42708e7f109625bc3df862921ea0cf41de87aa8c531f4c40d8e3f1a820de46f5416f8eee43c41228f190df647cc87590db03762a1cafa9519109617442f0816f1f620574237851f187502f63618ad2817323e40f280038172000c05e44f381de13cc49444958baa18a442541f59022203c73f93cd03ea07c4220407b8546170400486130ef601ec2b780990afe160c3bb82a30902002438e824509291c76355871d0e4235543c9c04b0b6a1282390d26b150d1c76323862d252614f402381350941125635586470376002411c86f9092a2a1c3299519109625bc2f085d50bba47f4283853d0c6628fc0258177233a3b2422046cba5da1894949469f9fae0b0c7c74661846a1202312c33d0ff101ee03d8776887710ec56e45b38b9e1744285c6d52671032e05580ca80f70a8c03d8009095209143bd804309da0a5c3ae856500de1aac36b8613037614cc2ac850b0b1e062408984711c4238c44768e148a170a5c3ae809b013e01849928605075a164428592308a6713b437f86c90d9614cc2c794230312058409a8a870c0e18944454533813e4c94330859080f70a8c03d84a98b82120203dc2a300f61dec2c691f30b1e14cc00484a90b8216ca34cce5f10b239722d9cfc31f4a3cb4894912729ae448401680bd0d36228c4428cf4895347cc309846d01f657fc2548d268ab317dc32285b28a671bec1518243090214ca0f1c1e3212e0b0480445338df20a8c11c824323e614cc2ac8f2c8a671dec2b2807b0b1e15ec92882a323e608e435580090c2606ec0c4811308da1b5c5439519109617448fe87bf1dd24f9429987d31c66388c7158e1b1c2d14ce2999161213200ec16182672be115667e18fa52252535c841802d127e3ad405e449580121a9c543407b8546170403d43258a3e00e42cf849480f7120403d409181223cb410a8efe812308ac34f407b8d321bdc38e80990d3215641518009037647cc39087ef0fea0cdc2db80c1064a3a6c03d8727042e182c0484727a132423c2cf90128e430a8c8f9855900121c14309471d80121c743bd43259e6e0c94af3471d8aee) (ReplayFast.packedGroup 6 0x3a541ee800894071cac44cd1fd0622212a166c2cd11320a0c50143dd8d620f72501d06b0586432a4f5ce150ace38a24f3c03f05ea57c2285d1fd0a15279685790f3252a3c624a1d1fd128509261d18248937f2f444dbc859179d0b3683890af059a43ca401d0ed20ae424212ec80320e2414c877421184220974838499786225262184c69b05920a7467a89970611268e1ae847c920f241c427497f85ee146247ed45505790bce17995551c6e25fa179c2e111f90af615e8d4a84631b4441a422985e643bc86d82311e31088e11190411e3208a4877453f8a7e10649f7499d847a12024c8cf191ff2436c87590ef0fae403a4c6d0eb099a43ba0b6c6ab04720774008804702da518a4c2c23909da010ca994983abfe1d7436681bd1cfe1a9c4b782dd1d0d1ece3d9893292f3010c02f8491275e026a4b9d41d012925c692d8a030411199e1618667127d25b6123848092a3580c23e4943aa32212a05ec053017924ee54387572be124d616a8e64814701744db403f814600fa1d9c6f70766027a495cd451a76215c69f49299c5e086410b8f3a9247248c10b82151e59248e78c821b21b5084612e8211208124860299572923717dc30091f08fd7188c98345178ca6010c3f58516921318046ab8909215123668d388d8920f1b448dd827291fb1b3c9f988fd040923fe3ff8601013d23f600c835f231d23c635587f891df47ac8d348d9aa1e463a078c06501e1235e34b96010c5121164228e14910306ec44048d39c96217472645b98b7234a2468c8b91a5123368ab845120091f1e3e38f3e917722ec46648cf8f4a4982466d147099e3cda465d147211e087489048bb8992132c79d48a59ed23fbc802887f1fd51a5e69e8d2710b234fa0e3c6970f96071c67b420384060804338801103b9228e55287f891333f5c7c782cd1f3d1fc63f88a86912304d4973488ba49238c2442d4231a5122063dc92ed0ff24ae436a8e8e90ff1afc34b86df277a505a388c9410e224bb243ecee9051521de1008203003251ea427c84b1a9e53ca424c94121451ce639c8208908b393442c8e4e8f8f3c342288ee08f7f0eb439c47618f7a0d743ff47139b6e51246e34519892a194c56e88510ba255fa24dc5ef091e4922237c4b50b210ef653d8e5a864b397c2378e5a859739a475c876081770ef453e885d10b62f5a01ed00f1e31002600482cb007a1fc405d42898d7e1b7a048c0551cc900f600480bb0952024401e876b21da43c4165800901761bdc24d90eb0a320a243df83250ab210943b58a2b0e921bbc363871321ea37dc198901e8f7f0c940b7421184223c62309d0db20e20d3486c42cb8596002425480ba85970b2c04890f1007a002405d834f0f7e43bc3bf952f0b0e47cc87586130c521a444228fb11ff2147c05291db0db6396a3dfc613051202ec3558a8724c21efc3b587c7069d21164f48d0d20e2087c78c471d8eae2a1a165c947059511be42b8e5c85970244004803d108a0b2c05d846f21ea1ad438e818888df43bc87887d1103638fc1a7877f21de54bc2c38e5123e643ac23784cd21b6090478c42cba1e21dac37d90ed0176091478c88490596184a424d1f321d614642658e44908b2a1c0044289837606fc144482b8032004c04e48158f46124a407c2691ab9200e401820d04324162401d02b044a424a3fdd0c5056e42423d9c35f0f911e4e20f87c88e0b09f413a40959b0e1ffa048c009012a02444a680bb064a1dfc2bf8d5509371adc3c94091812a00f400480bb0c26126c3ab874f0f661c1443788ab0766463c3e48019002608143f5809d01f6024483147eb8f723c0419c899e81231d543b586f70fd647cc2ac809101822cbc599933f16611c163d9803d0936002405d80950e0a1fc60c481d1867a0742382c75501321ee430980bb03761dac44187c70fd61bdc8f98755013206ec38289a3013d1fae3aa809903761bbc3f7832b1bed1ece01e8095001202ec309849b03761d3c38787550132492a24dc009017612a424d4707947e287224dc0090c2602ec04a803d09361dfc383952f0b1205bc3d985730b121c3c32f876105ca1fec22e8b988cbf180432f47b38b6a4b9a383c009007a025424d877f0c2602ec8f987070ab21ecc93d857b02de13843f587f105ca1fec22e85ef22923f3c14e87e48ff744e489f851f1f991fc6270870f0ec219c48c2827d0fca17bc924848f1a560bfc6dd47e58fca451a3d9c49b124a1dfc2c8875925062e62383c009017647cc01e809509361dfc30987370f6649ec2bd816f09c21c1c12080fb0fd71cdc3e48189234e044c32284711c2a38c44a88e288e0f148c2b280bb0376093ca6b806f00fa03e42368193031238547188113091e23b438387e5a002503484747b3924a0eea24dc6130e1e02ec0dd86c70ed61be437786f72a06156424d816f0a461a3479587c70f651f8e6fa8cc48f8f0624080833d184a1f223d9cb9908ba539c17292828e4350c46944713837633da383c48f12a2452438f8e2c8dd31ef41cb899e8cbf197c39c46998caa49d232fc339247516f66ae91948a472b9c571885915410fc66ae81aa85474eec6944095807a002404a82a30176184c16583f10e921d5c323847d083e4d421f8c5830b0e0d3a165c1bb0c8e1dfc29d86ab0c5a18bc2848191067a148a151c095007a002416586130d32)) (q (ReplayFast.packedGroup 6 0x149c269836f01b60f4c50f87e288df02f43ac80990ea60e1417382b500121c2421c8e9503761ac402181dd249624ea21cc0bd0eb202643a980090ec61c2427e846f037610e438e80bc8a6728647d84527a2763f3428d913888df002405e876309fa093434b4385801202f43b387630e1206cc08581bb0d6211bc1538731150e00fc0b78f2b0e263d5c1d992e7070a18046c3899e870b21141c2849b200111be004810b0d6206ec05e876703661d8c3848a870e6a11bc389803f04ee461400c83ab1796093c238c33d114511be543800902161ac40dd80bd0ece06cc384875308de010c92581dc88df02f40048763150e042c0dd87090ece06cc3a984fd0873492c34b410b801202f43b1810b04960eac54343b5a1d60b0484743859116211424d923d21d63f3c8478385228d0ece2fb87a30fed090e0bb863c839709fc86141b38912122c91c410b817a00243b1825d0d2d02f605e8009021606ccaaa81cb13ea22220e5c009017a1c3408581b32aaa072c39781bf0eba22620e5d557085209d20d9c0bd001206cc15386b102161c340df835303c61cd43ae801303ba0ebc3be8587069e0eac44041b3821602f400481b301560d4c39781e28367072c1058009017a042c38681bf0eba0ebc3be82430b0e06cc3978898836700ec39a81b321f9090e00480bd037e1c34085875d075e09343be83b30e5e1cc48fe884b048639fa1d9c1bf0e1a1d741d7820b0076078c05690fd076606ce35681b30fa23e1a1d9d3750e690ebe3528942839700240e5872f021602f41a9875d037e1c3444c435384ae57d417ac71105c6580212bc70d037e47f49f38d4f2b0d072e00480bd02161c340df803b03c6008c05581cb04ae18a43e5860b03660d4a12bc25d04231dc408041e393324d14abb41cb8eba02f408581bf069e182c12e8b36836743f434786ad1f0e11bc0d9907121e63fe402a893483670a54299410b801202f4108810b03661df42c384588367072c4a381cb042202f4004810b0d621c340df8a870a463cac0f182410365078e4ac8a868397084408580bd00120a9c35881dd008613f459b41b38a4e492a085c211001202f4386810b0e5a1cc401d877d0b0e15fc2b785290a623a0c12482f5049a092c0d983af021a25420d9c0990e1a06fc5438f2b076a04344cc9577147e0be4a1281831c8654142ef86d4821b00649ac410b842202f40df80090efa097417a824d049610e413e825724a2163407c8e470396078c3f283b308e20c143e583b1073e24a447d88f9114a1c4c8e881e5014a099413182f90366227c9e384452022042c08641cba0e241048798ff9039643aa12bc43904fa084417a824b0efa16141d883b50f96095c1dd856b84ba41c4820887f21dd095e7d8869f04ae1c4c25e8d2908e2164407589288873002405e870d0e6a1ab417a8bcb087111be7d88f8f205a3da221cc21104960ece1d18a8685eb084412e892b19121a5a12bc25d1f623e3c7be8fd30d3e1602121c6d509ba11ba108c0bd04220bd400495e9054e1c343b88fa9064a2a1c2c2935b0156580cabb84790486475c195932b04ad0c9615386a50e1a06fc37c86e71e5607743468cf700263094abb42f58012084405e870d0d4a10e2108c2f5042225b405e81bf00121c343b88fa90d4a084417a856b0e624fec1d983250dce1a3479584810fde11f40808c4311120f3c1e5878e864b24ac393880329c2146c19243b384220bd41d9858492533ec47eb8f8f0e4e470c7b4456b85ea08444b680090ee20bd405e856b1ef224a24dfc419084209d2494c70d12a115ae004892905ea084405e8647135a15ac0c48163090115ae38695b9013e580c4cc856b284a0be2494c0090d4a0e1c05e473d88e21cf217aca870422002405e877105ea200c49489bf0e624fec0b794e10a361c9a4dfc0090e1a1a9439a87711f5206fc4b9c10126ea016c4b24929937e2e62451c6471ca51c9e7d88f8f041a3df2124cea11d520a547444211849208440048771020a1be459b42f58df21a5a124ca870492084449540bd924602f20e8cfb11f1e08547e14165808625ca05ece9503a202f400486b103760bd43dc816524a2182c4f34165a5da18b43dc84950086145c1228241286222046e692c502c90bd674a81d1008602f40dd80090a460bd402d872701f21df437c86f70dce51cc04e811b0f6e0eb43d293fe8e4f016c2918043059a0254021805b059a0904451409580861ac40dd81dd283a1edc04a42cd8df21bdc04d41d1817a3a5416684fd12b2074217ac03f05ea1c4a0e8c69725da074494942cd817a002474a86b103761be43b886f70dce3ea48898697108a0b3419b87ef0fea24a4398816f23e64a8c2db888b09361c9c10b8f3692530cdc34b803b23ae4a8c2db83ad0602222c61f83dd00e2279227ec92909fa41c250cd0eb0a3643b24f3c5b31b0e220227ec92909f927961418f0c88a33f5c7cf84511ed113f627e8efe817b02f4491c4a91d290f767ba8fcf0b3e3f62166c9231dfe420c1159070817b002474a86b103762a1c41883dd0416279c1a79251143a1df407c8587140628644f2803b0e6a0b3414187010179287610588310d6206ec122894313ca1c04395803b059a286414180bda0d6432c05e8f0c94333f5c7c78f9f252a3b6a4f2c9e520e10f7654380091d2a1ac40dd95f51406) (q (ReplayFast.packedGroup 6 0xdc10882031d2a292c43b42038d62080c39a870b12dd078e1c3875d017a02e40de8009006e2b8410881e30d4e0b7474a81dd0022010c103935b044319ec39a41e38ce21ac41038e950032078a108c38701720024397875d037a280c01bc037070e02f405c800904420844112877d0b0e1634543869707aa1ac40ee8735072e11421aac9e51db508461108037070e02f405c80090d2e08443be858d06aa0f56111805f09a50d5600480b9017a0e1c3ae8037150e08440de87b701f6017c0b24221806e0e1c05e8009044208943be858706aa3a543868a872c121cd21aac0090d62077402182290d2d08961088008844300dc1c3875d017a02e40de80090e622a1c34b816f0f6e267c422822106aa08a43ff8a351c8e17dc24d822521d508860048037150e0e1c3ae80b9037a1edc4cf88450e6205bc05e86970e561cbc3668771023603fc40a93fb093614cc890822120aa28d43029230806f02e405e80370902268c81e42618d9a1dc49674037806e00ec1c380bd0172002424083d50efa161c13086b103ba1cd41c88451802219ec10343d58d9a1a943b8845101fe0bdca399459272a165c7418363073624dc37f4037870e02f405c8009090200dc3be858d07aa09861308e9487ab46cc51a80fa806f1cc4395872f0eba06f4366877108a21a3407f82f70b324feca2c93952bd24c5c1b186ff097a13bc26f85e31d463b147498e8b1d6e3acc01b85430a361a8c1ea44518ee2170c07f43bd8e1a0a9c3589184876b02e41308922844b451c1129054870f02f405c80090d9e3c6c3b1876701fe017c76982070eae0b8474a8095296e2a1a186d0f5207e417201ec03d1ff102f618680bd017109fe786827f1ddd072e82a81cb21d50c36186803b076a02e40048481070e08dc11f90350efa1c342c387350cea1ab4b048a87077a292c8c843bd83da4d14145438780120ed4186803b041603fc9ad87710b1a09448f986b1070e0ade4c882bd056e10ac1de87d708da1fcc34a86e30dbe133435d8f3e885710ac7e7430d876a3c6c10580b9037a002413e872f0e561cc41868237047e024c72384810e7a0ecc44c83758e622a1c0b787b706ea17ba1d9cfcf20aa451c1d990ea861b00241da80b90e6209f410580ff0ee2163412891f3054e2644186846d077b44a47e19419217d0c361058e9501fe08e42c691f313220c3447d88f70f3e224c8f684510f8e0ef42158695099a50e4aba90088857452ca0c90c2877b233486343b58e0e00221d9c0370cd50dc6b04911284eb0b8474a425d846a3a520e8c6610171042e3309034817b08ec07d40b98172042c05e87550eae07441b88e9522fe002405e83711d2a1d8c12e80b902161d5c38483bd076609d466a93c10e420d3a1d9c0bd00121d8c1b8825d1d2a1d9c1de81bf03a202e40858a2b0e9e1d5c384827d0e5e1cc408d869f23fa50d45b1834f0bbe1f2c1d98471114a011431e856b07690dc60e880b90216002405e876714561d543ab870903761ac493091fd0d4e166425480f308560dc428b834e8953042c05e80090d62074402180b90eae0dc40ee82a7007e2d8a1b8c009017a1d9c08581bb0e9e28ac0e880b90e120904240837083a3002405e876309fa074412683bd81722cda0e8c009017a1d8c27e80b9166e042c05e81bb00121d3c3b38a2b01721c240e88371a4960d3a0e8c0bd00121d8c9a340b98e4e042c05e87550eae1c4402d80b906e23a5205cc10b001202f43b38a2b03761ac435c84a900121ac405c872700860774398810b017a1d9c51587630e22016c04a82a71276160431483bd0376074428d88cb03264b9a2b5c15b1f1d12a60858009017a1d9c515856b090206ec35886b88173042c05e87550eae00243b187110172093474a807d06e31f24055857901ed02e6254810b001202f43b38a2b0e1206ec35887270126090405c89730e6902e600480bd0e7a042c3aa87670e620a9c05c893b1c4227ac2c040b9817a00243b186b10e625054153827d0e7a042c0dd876714561c248fe820b0eaa4bcc99185d306660dc43c985810172184c2998dd2817327ac05c4793817a1cf408587571b6d1c9e00480bd0e3b1d9c08244a98216002405e8767090212a42b54711801202f4383c76702011a7e8769003229e503484845a7814a169a31ec2c11149177e8779093058240122c0c7fb21d915ae74a847d0f26040221cc653108e1c1a05cc43901720c32269c1b1031111be0df91a312c2203c2214385a29e3ce426691448217042c2378a4508de002408580bd0ece16141c28481095309040824385801202f4085838508dd11c62b58fb088df11bc644810a88df002408580bd0ec624ac254825c870b1d8ca1a436f85063f4215bd0c705063f4a085c009017a1d9c3b1838506de11bc3978731150e148c389816f08e2016c08581bb054e02543db8241133e1ffca0a88450bee14cc24d908f056e430a238c73102de2a1c3b387630e1213f44848697049a47cc2998105077511be1c28009017a1d9c384941108de016c74a81bb0d62010c0ee8a870a461cd42388bca88df02f4004876309fa2a1c4ac869688733e3c15b8f9e86df0e1405f8009017a1d9c3b182ef05ce1d6404c846f0e5e1cc4543816f087201bc02d810b0376010c04a8f570f6e09041d993010ffe267c3fc92191116174c42292c50666) (ReplayFast.packedGroup 6 0x2e401b8017007b12045ba847c802f02e401b8009002e00f411b823b090203da01ec017017200dc004804501ee01a4022803d017200dc0048e9511124e940654069808a005c01e80370172002403480f79d2a02f63a3872f150e1ecc1a940699d2a019444480ab274a03dc2bd8069047a0e64499877c80d34d4cace4045802e01140e8834e808b02e411c80090d62005c01e803700ca074454395f5017a1df42c380450e6a19ec385896f041101160de86b10d4e1cac0da91fd033e0b6c8de4017801202e401b806904764c8c032803d040617dc30085d10df225c411b8481041606f474a870d0e8e222413e8731008a089496280cb002e4b0c0e79147038e4152112c0370172002474a874704fa06f407c877d0e7a1ecc1d9852306e901a61d58068839f073c0b7420392921ce20e5c8bb0709042e1538746817b1c740044069a6461be4552825080b30d5478c403d806e02e416f8069017200dc17482ed05be06f400483b5007a016411e8235150e57d4428875b0ba2177435786ad0e5e13dc01d828703960c3446987d11c2d016601b80b905da0ba41da803d037a002402c82510d4a1dc47d4875b150d016605c81bd00121ac454395f50d4d00f61d580b9006e0ba41da803d21ba2e6201ec0b9006e0b7c12e80b9006e0b7c03480df01320ba40de8009007a1d6c3589584807b02e401b803d05be01a402c8a8680d308dc74a4059817200dc17482ed2c0200f406f809905be082c03281bd00d20164128877d0b0e16340b791f321ba02f40c985ee817b10ac8754069817200dc16f825c80b307b416f8fc91d2900f6174847c806f00f405e8037017201647698eaf0d9e1b4c034810b2be22a1c15e849529ca56e428095ea821701a405c803d017a016476986d10da61b3c02f8ead1d5e00dc92d8165013e56e43008e9529ca1d843ff86970e260b4c101821080d302e401e80bd00b23b4c3678eaf006e38dc2c28ed30da2017c7568eaf073625c447f4059806e016401e80b9046e3a5400480b9006e02f401e80690eba042c02f823b047e25c4b0481bd0e1a078c79592c9021a1ffc13d89990bee353c398888b0e2621140b7848f2002452c16490ea821708ec11b84791d2a017c11d823f12e208dc0de870d0f1a078c92a833e80d300dc034805980b20d3a034c0090ece06cc05c803d047e02f411b823b0aaa1b3c3848037037a47344a492b900d2152c74a835f064e1384a64855d079a0c6a034c55524b649fc086827b1d29016601e8259017100f601b80bd00b201a42c2803d0172042c1a742218ce20882034c0590172002401b80bd007a01a2085c2f3057a2d8a034c75d037a2cdc5b182bd0e1a0ef473c82230d9a1a947568e87283e165c167801900d20da413d87ed13e5016601e80bd006e02e40de80090d9e5154102801f02161d8c2c28b37069e088c3588058821702e405e803d28aa00dc004876324b6042c13083511a51042e1cd8229166d00f605e803701720024085803d069e16145b18e372aaa0af41128907054e50b201ec7cb02161d7410580bd006e02e40de800916c61be415e877d04ea09fc1dd8611133228b47558ea91ff243cc877803d00260b5c87590e90d5e27c451f427f8df209f415383bb1ff23c647d890ef0b4e410213ac70d0762582423c82511e560a9c3ff8611145a1cd42e585cd0a6228fa085c037017206f400487090d9e042c1a787670366492a130c0090ece1d8c38480bd006e242442283bb1e324894877410b817a00dc05c800929661614130803b0cae042a130c76329450896366823904123a5400c959484230d8c1b242039a0e3aa20dac72f0e56080a05ec0bd036a00dc1a74203837a07d492f41b5817a00dc4fa8584819317442be40bd817a02e40648203036a017c92d86050f7e081a0dac0b9006e0324101805f0369078eb048f2b133d072e0f18287099a072a101c0c9017a00dc59b82230b8208a20f8c16f25ce14cc22e85268193002405c81bd006e02f406482030eba08ec0f8837104b21fe4b04823703de3a5438682dd0d1a3cac3d19301133e2114445810d25920844247816f0e620a8cabb4211877643aa101c23704e9073e24d8844819302e401b8203296607b40e796010191073e00480b9037a02f40f882030efa1d74a5981ed04160b7474a86b1046a444c3fc8243039e00ec19e82b7032214bc2d58a10839f02e411a820b006e06f400487310f6e073c4cf8a1707762642101d4b3017207b401b875705d603265cc83bb238a43a41fe8bd0817b00dc101834f00121d8c3ae80bd0d4a02e43668037037a1bdc064805f013e516416683a1211a010c74a870d05ba1a343c58a96819300dc00487710ec61d7405c81bd0406182c5cc86f7108a02f459b86a5056a084401d83011ff243cc78c92a321da3ec40528543009e00b48eb80c91d2a229c38681e50e6a144405a421180121dc405c81bd0ec61d743058203006e2e6437b8845017a2cdc366873102361edc2cc8211044a0b741538e7904c21fbc3fa835b06c61e3c25d862d18b5098640a852d25be4a8a112c16f108a0bdc74a835d23e61564951849b08da4482108c84528c6004494e83bb2545080e0048763017a1a9405c8037191216144c1842912fd02f601b80bd0df20d3a0f1c27f1e3102f64ce80b8806f0e1c05e80b90012078c130877d0b0e)))) (q (q (ReplayFast.packedGroup 6 0x41fc827441f960a158458143dba3fa4b0215cc2b90ad602642ec89fe857315cc1c883a7083e0e8c81e91a70c8a18d43108189022605f49ba83b906ee11342ae85a7074a0cb419b833b055647ac1ed82b307de1c5c2d58597078615246f38e5d1ce239b4a77890f12261b9415c93c32afa393403793b08a9309f42a48479103a0f9c49391d10abe215c6f28e6b25a208ca2afcde91ce6482c73787b12446157c83e8a431f29107e1d385b10832107c1f791a70c8e19141d183770b4e16ac1e18bcf0b0a15222d5cceb19de33b45338ce28b2f31ac636859718c515262c585490b5516ce635879917cd16c68d380a123d516ae6f28a671bc5169e495857c8b4b15242cc8de4878737141e18b348b334df424293710849165e5338c6e8b0333b472e84851ce115f64e78c7c8ae7106c13193e307a60cb490d456b883a20b40c4456195e62c1c57880c10826299a2afd0ab054e40c22aec0a1299915663d7880510ae1e5ca8d84988aab08cc209891514b5152609f930b242114ce11984131222275452e452d961e12145b84527a6ba2c8a291d0d11e3102de05b890b0631148614e90ec825f04bc159451980363a5a097c1d920de1a32046cb1f161e2c845848381093102062fc812f011a020228bd1f10d660d020e0c1c12499141608991be84ff109c13f4503838219e40dd86890f560d02280c7bb252113de21784f6850f10dc143403f91fa00fa27bc18319e6488418e8f5885e30bc427b432186421f0227bc4df084e13dc5a644fd8ce6076439794b489f72d9c59d823316f5135e26b8bd489ef09fc06d81d72af111ee33e86812ba21dbca5a428788f60a1c1ec44d7971624745bc423f8c6e135a061c5670185080e11f820288730b9421c44ef8a124caa1b1c56706c509861c18260806f215c01b41b590ae06d2095c22f0255124611b849089c3176c2eb44df8d161a1a0ffc1bf03fd03d62ea80f489b31d74512421f843e40ba269c21f1dd512ee10c88ae8953309437687fc893703ac04c92f6892b40d4abb82a08013002487b447990aa002217bc30105ed11c60ba8502811716340458bf488bb06b466b44518e623074aef8587256d10ee367877c885721b45e542d787ee0b5a045c58d01150fb609f859302ea179c25388b10c32230c2a49590845346541148f84876b0eac3d386f483eb217c3dc83ab076a0ecc37c8c090f4e4bcc353884703e90ed637c83b487ab4074883859f22290f3642f93ed10910de62828378876b0e4c42f8bcb10c64bcc55d87a50f4e16c41da43bb8f4a4ad21dad26103ea4bb21d9c85f17950e862fa809314161bec27d94e88733164c31c893c870f1e5c06040d78c8e035a186c1352519062e3d8838326e1035e2c395df020a035c4b2818b02620c321c2c0c10f22560a1bcc75506f22a3c6a740c98eae10a435488670eae4aac21493630eb6188406443798eaa3a7c71a437590ba12121b8c35b0909030e24785e7094e030a1b1c48f0c6e0d8a1b6c4ff094e159c4b5894b0a410da60d68b1686cb4fa42124363894e269a1adc4ff0ace1af20fac1f50b650d4e1a98c7310ba31d21a9c85b10b231c21a8c7970c7212641b693c484eb287c13a41d18c7207421a7c13501810bce1798c70867f2a9c223432780be027218dc1ad18a90c3609093ca85ef0de423942f597d6121462c42f397d2121462b42ed890a1092174c5fd01790b6e40592d685af103c2068c9a833f067c72042d381560b7c2e342cf80e20fb2166cbc517350af64058da8856f231c971427584ea51746ed42a3973e080e1018b1284eb281c13a4287a8224eea13fd3b51e0509d67538ca884c31ec493c425da9f6030212cc7b10c1e094693b80c0847f100c99d423da41e2c0a11dcc0d2bda2f62118cb4911ea2c2a114c151088508960d68b2284471d947d44203881e2dfa0fdc64b0f6a4afc41341f1a40a1f7a0e8c63b0849071e0d68b20836b17a43cb86390b49067e66584851c4d05b66208bde82cb53ec65b40f78c8246042e9865881e32c840d68b04817b18e4a3f40b9960602560d68b1e80b301642b04069900a105c92140598abe173c30f8658808b2ea40388b02807b4e0c57540378c721e5c2f49232802f198c0604009817200dc0328009002e27a4022805928a23ab401e80690efa03e474a80bd01e2496c2b9809e80d348ac36880651d5a51444f481650c362a1c24a877d01f225e202cc0b9006e0b7c74a80b9006e005c022803d05d2002402c8ae104624d8a02cc6b128e21cac0218065037a2a1c2918095283a3f241cb9230808b02e401b801713d2019402280591d5a01a411186290d2e0bd474a4069817200dc00b89e900ca01647569451008a01a428c835d04521b2c3144069817200dc00b806500b23ab4a288045150e1a5c1cb822880b302e401b82e905be011400b89e900123a54034843b150e235c3de8059072e1ba426c8229108a1dc48f892a30a5a2e6202cc069008a02e401b801713d210ec16f8e9503f62a1c3de82e911ae002406f83970dd2136411488450ee247c4951852d01ee00ec02c8071187e18140b640f7808a148c05c81bd00121cac398811b008a05bc2918017017200dc4f488d7150e06f4004822903c620543b881cf03e227ac8a24069801200dc05c82df1d2a1ac41748045002e01940de883528c619fc3ad87f0808b) (ReplayFast.packedGroup 6 0xae40d2c855011a12020cccd4d14cd06160d283650556023413f8383027a06640c28e751b8e3834006936913aa1b5c488899304c2387c69e41a5811a256a0c2c383011a06640d2880514ce29740c28dc313aa1b5c2aa89111a72387c13041a5833204f41c1937d011a39bc9c98499022626c4486826106b2077c0e681a504950d96046841d08ed09fea89808d0a06286c2b5827f0332165c1c0836517ed0ae65e68b77179e0ae4a118b0086cb251c167c4fd039a11ec43e94d8857303041c1857484af0214259423f88423f1a0e8c6010a0106661fd855d081236c2096c58b19dd04769c58b1c811b0ae4046811d29aa06244d583a50746544c19b93a102023ccc07d411d87460e9c08e8b3b023a023415c928f074a544c0968b8d17a6462c5bd93d3231637bc1d2928106ee0b3c0e8880b03322f3c5b384fb0c8234b44888bc113aa356a0cccc1b0b2e315c3208d2d138a31840cc8c4c83a347e473a411d811a462c15c951325024f4c1bb811d03a208fc5238a491a263454687827f19fe299a11fd18b04ae08fc59c425799fe102426f8a5504fd08fe0608a671679074615c808d074a544c08e928127a60ddc09681d123162de48c580c116fa2d5c2068a6683a30ae404693d3251e0e94a89811d025a0744403823f10aa11f46b882570b0a2ed45ea86411a5a27145df81991751095e04682b9251e0e94a89811d025a4f4c0e8823f10aa11f46b881e1059e4a04130890f0dca215c0608585177214d44e28bac847f4f4c940823f27a605dc1bb8256859f0fbc202840908fa21c46e44257818217349c98a67022626a45e841d1a3164a040e8423f97aa15545b241d186ee107a096c4df084e09fc7c281bd037606fc35490bb1b1104768c583a525024f4c0bb811d0c8221c40c68b4d08fa044c1f785c71a3634744cd8d16823b2cac5458a8904fe14ca046c3a707460744ac6808d025a04742d3412d83a202341d18189074a028419b833b056604b482541d1811a0ec41d181d1011a2cea0e8c08d05720ddc1d181d1166e190469689f710e222f49f4847d07de08fc63f8c8114ce31ea0e8c3a3057207443208d2d13ee22f4a918b09047f2cac59c8b3116662cbc1b880c083a30e8c59b408d872202341d2820b074e08fc0c481132ab6563415c8377023a04d40508121066e0cec15982a9025a33b4ac68c271ce231b457185df1cda397442a82cf08fa0744726423f872202340c481132b1a082c1bb83a5026a028419b833b05660aa4096823f19d633bc2af8ce2847f082c04683a50142062419d833705660aa4096811d026a563409081132ab60ae41bb95510b2e04ec11f836510aa215c23e8adb1cd6396c12b844a86cb04ec2d2859907862b6c7358e5b04af022c1678e4a847f04ecac68e6f0b162b9c72f82cf10aa393c23e81d18116112a096c72b0e5e556c15c8a2710ce1a9c6fb82570852040407d8f4b04f502361d3808d17a60234590864d025a02341058bd70f5e074442a85850c8234b44fb8a29117a196c29593e917822eac5828bb70bca579ca5e8071027639ec60b41d185722e340e8839116f50746207880b0f5e20dc4ea897718422eac4e28bce825b0234590886708fa10a4ab0808d0572170c5bd8b8d122621e4ac887db14be2f3a046c5f9074a0e4408e808d025a074458f85f9074a04740468391025a18f40e8c85510ae074466e8cef0c8234b44fb865d27d2338466985650bee33a20e8c8570c3104b60968b1f176a2f343208d2d13ee548c30f412d90aa04b458b8b1d0c8234b44fb865d2a462c6458a85650bf904b642a847d08520fbc42a880706ca04b43208d2d13ee1974a91856503a203043cb823f16e22dbc1ad8b72847f164c09d87b1070a08fc3268ba30a2a2d721c2c1750c9a2ebc48f8ba1094e0fb42a8412d88f22d8c5bb881d29de244c48688791362564409680bf018a2e9c8d58bbc86cb2c0457d86411a5a27dca918afd0c262be2046c11d072217e415c808d06ca2c7c4038175176a135c4e98bcd0c8234b443893e9177e3d54060436587220e941bb8365161e2bac591936b08124da453387910db6030478885f516290d961c8837723120e14293848514ce0d945d9438590e24e2a046c11d07220e942fc837710ce11f4214808d163e082c5b28bcd0c8234b44fb852b177e03cc02280c51dc90236433847d08520fbc330820b161e2bac58687b103c2098448689b11842460c046838516291986433847d085214b424287b116be2ecc36086411a5a244c48f8b428caf221c060411d83121cc408e463d90aa16145da86411a5a27dc9f4861f977e184c5d4461990aa16145dc86411a5a27dc9f48bc3175a184e1ad80c08bf30ae42fc8b8b10aa2e243208d2d13ee22f49f4865d0aca2e045c28b830bfb17dc06045f985722e2c5888485171222f45c145f7894e1b6c3ee45ef9c1632e42428e02876321bc1d88b368bbf33b42428e5c847f1b6c038823e8bb710545334515818a14521accde907f6482c1ac45d988f24562299ce0b1c1e30c46e785331b61175e00981d72bad175657c8afd00f22bea2e6c409080a2da22e3caf516d62e3c5c5853316b1170e5b38b7b29de2f4a2b9c81f1ebd157620983fa8a9315742a4907f206515862428c128abf1ebc42b937085eb0bd463942b9a6f60ae22aec5491dea083478445499e4e)) (q (ReplayFast.packedGroup 6 0x459c44681e1098a293c7a242e981da0374a504261900a2b8a076c0ed28462782076c9ff0c8251144ff8641013219440768177234e283a076c0ed0a9e27ba0d9c4c91e9103b60468683004603b4142960314ed03b604680990ca21a0c24480230cee007c39a86471c6a098443681b301da05dc9d28a0e857b3eac9168fbe8563119c23c4285850a0a3e1578006850f0264243848b0ad9098604c856f0eb23ea211dc3590b9242f41479116846311a423c41c395061ed457341b3813215bc0d941a78562070c003418d831a32646d984031b5d06360c683ff289d063665f84011961062e09a84d123be3a44a94849f1b020d120b0c1f91529022e06f80fa810f05dc6828099180d00ee653846114cd001e0458087000e190491481610116021c003886f0c8200ec4d6823082c3022c04388bd000d021e045808702c2062c5a8858f2c2a4d3a0c5c9250115058604580870c8226b432091af1921021e0b0818b0712069c11d8d73035a05f4045837902c21904043803b192a23540c68bc91acd08ee0d3818b01160de40b08641010e06b45aa8c95139605dc4b394890319069e0c58389010e0de4531845314cd062e0c5937b0115062e045808706f21e5c3e5816100760dc445a81a70bfe4c740c58a851ae614d47a99024831719040c59207190d062e0c58086834f05840438c1117fe062e1fb83e1071505860458865011619044d6818b02c2001c04580870076069c11d8c9106f20e241308c850f624e4c30781132ba6321a130c08706f200ec1af8c8707c2201c174912b07262c9436d88b48477381c04541a783160584b06418b82c2001c045818b29fe190404394450475062ea7f8641010e0a1c4648bff17fa4fa4a2282ed181a2d1c8704161811621a4771886f29fe00ec0b08bd9181a1214602939715dd058604588692aa6022c43781612b1a2d420b0c08b10d23f2c771803b02c232142428d5f272e2d020b0c08b010e548c176879702c221a46bd85d10b96190401d813d0f62460c9c983511362044c486818d0c5e18c4425884d08720fbc214826106ae2cfc0f083c1164a0e8c860416181161904a9b8ee310de00ec6b78c87090a22f46b5408b8316508c6058b4f14c229940d385b51ada0bb40438639057a001ca3a83e1191e544c93483b51b420efc6b088f3088604940a581a10f22395c0c480fb011605821dfd513135605440a69286876b021ca118c0b169e0af40039475191e062c0d38d6d07c200ec93e88e710be2cfc1e690cf1d1a43da15ecd5903172d3c01d8d9d0316323c2428d8f2b6235b40c4813505da0af4043418b8312044c5a789ab2846302c5308a65007604d4917808705da06040a8818b1ac10af60c48113035e00ec403933725e1069e0d38c8f007656c46c78485076a36720d3ca6114ca069c15e8d60834f2984532803b027a2d3c94295b12a2635f459f8d8f24d2021c17683ef086e10746d080070f6a15541bd8b2514ce36741d586171b0a09ac0d38d92876b0554a3a8d59000d0ec642f8bcb12820ed446742bd863a05340be815109ee10bc6d383d702624a4a006c40f057a00321d2ccf3063a0e5c170836a8743288c1308d7f0226077c36b8c1502bd0e661d584a88717021c6538378870b26ac0c94379910e0bb21b8d5ed010d0bb61768d97010e19041b88c8d2bda46bc6cc4371a3f2365a176cd97000e0bb48fc8c8c85db030401d8d9710de0d941768d9886cb190459443598b920a0414d90d6868f136c27385e285e315bc1bc4289843a0a22167c1bf26e50ae61408f710b3e3e8208ec299051a40542cf90b0817b0a9488b408d811a04741a3848110aa21b412d80bd030a462c2c04185817a047412d808d0902219c4368855031204d4a1183471ce2379c0c285de833b033c08040bd823a023423b83ef068e12044368189026a556c12d886710aa0484a89819d28d2462c20c812d0bde201405e8ceb15b639ac6e28e5b02ea46d4733857b1da902f61a3811d284606748c5808d090221b412d8855031204d4433811308ee0fbc20c85b3025a02f44cd82ec833b0474046847707de508c1a3848110da062409a82ab022606bcaad825b10ce2154090951306ca0ae4178898701be42dc09685ef1e3609fc07d837100de4f1c6758de51cd605d40ce42b986ca0474046847707de0624089955b04b61204433886d10aa04d4a118347059e04b41b88de51cd6371472d855514b634ec4e9835905710dc64cd8de319c60e0c2cc4365823a096c046848110ce21b442a8189026a508c1a385b31846061463542cf93560d9406e922f059e033c7a6810086b307344de83a10c2d0d1e04692a08573461c725427f8956543a0cec5930276201432592112632274c4ea89d9073222dc43c815f033a0dfc2a38d348497377c6de85551a5d08fe00a8027021e01ea06fc0df246d07e625f8c2e823b0234950808d29a204720d2cd530349047608e8bcc834b07e4752411d834a047205ec7cb231617bc66b863b147a28e409687af100a192c0468ce3049608fc2be838b0932299c05e89b28497338c3e58f17057216ac4cd8e690716044c1a381cd18f902f6482952b077e02f208ec27f0496462c08e42b98f961d7c2d5880907161c5caf08c7c84ff062413f87310566355409a91f084ff4dd431786472681092e04692a104960234a68424b910e) (q (ReplayFast.packedGroup 6 0x104a559036836301040d881632955166e1a2930e8b1721746f24507960649149868c0e88a3217c68043f18c7220021a3d30306c6254c40d87ac83870444014417f8bc2070c8c0414b8b160f62091c27903060fc208fc70f04ed00562c38015020103d63558778802b191c06d81bb0caa19d433b80150b3605fc0a5867f0d16023430981690c5a141c35b82852baa1e7408f8f73086e114409185df183a17241a380f510e51a2e33a8677002a1a1e33f86838b0e13ec29c467f8d62077426f4677819e03540dd8029008e4a2a33ac0cf01aa06ec0e991c1005119ae19e833323ed19864398a8701d9196e34a84c90d763cc2326c695099a087a325c855150e4e6caf844af99e609a41c5427d93aa2444257420784fa081a15ec27d1a6509fe13e82bc800f09fc003425b84b6001a24ac27d09290b3e1678006830b0614003463da562001a30fd3a9000d175e2eb80068c334e840034613a266001a046c08d000d088613e822089fb13f4003445188a2001a08bc117000d184613e884e8c1709f44df45fd84fa51c229fc27d0a7d11be237800689df09f427740a784fa029a1fcc3f9000d17e672c80068bef49bc00342ad855a001a238c471000d07fe0ff80068beb5534003446788ce001a0a9c153000d17be8dc80068bbf1ccc00345cd84fa26622e5d0cd000d172684480068b8f09f462245c584fa2fea2e1c27d1b4916f613e8d9e8b6709f4abb411b8236001a2d5d4b5000d05a60b480068b4f52a400345a584fa292a2ccc27d2c05165e13e8a528b1709f4adf457d84fa55722bac27d29e515b6abd80068ad709f4aab455d84fa56ea2a8c27d1459153e4de80068a97545c00345479382001a2a2c27d0c21136626c80068a67526c003452784fa51ca28ac27d27d9142e13e94108a0709f49ea450184fa35921a5c27d069513ee13e91d689ef09f48e741d783ae001a153c2a7000d099e133800684cb099400341cd839a001a0eec27d03b909ce13e827289cf1cac00344df8e62001a26dc27d0e6909e613e827884ef09f413b42b38566001a26bc72f000d07660ec800685530aa4003417184fa05c2131c263000d09a61348006898b34dc003412f825e001a25fc479225512ce1998331023912be1fe93b2895710543fe44a985363f921eec3dd1f5a0a047cd43dd85320a348564045808a2ce21ead1270faa455215cc4a905720a6414d8fe11fce167c7bb411d898e047487f83dd0506405c2cf90c285730f5415288c4823b047415c88c4895343fc1ee829d204245242cf915c877f11e48af400d82ea00320c5c70f02c1035e06b818a803f007c1df4385803e0e12167c01f059d069600f81a4825f007c09740e3803e038a1edc01f07b5020600f808083eb007c0fa4399803e0e62064c01f01910c9600f8324875f007c1d7449f803e142a0f1c01f03c511be00f846e8933007c91740a7803e029a03dc01f00f5125e00f86988917007c2de43f1803e0fc2244c01f2225121e00f923087f3007c1fc447b803e492a238c01f151907fe00f81fe88cf007c3db4453803e125a0a9c01f02a503d600f80f48873007ca14442f803e37da213c01f0df9107e00f8d62882b007c795440d803e4be2204c01f0d4d046e00f811a880b007c9e343ff803e152a1fdc01f18b90fb600f8d5c87bf007c30543d7803e2bfa1e6c01f10590f0e00f93c88393007c0e443b5803e524a1d0c01f2a4d0e2e00f89ae830f007c0c34193803e064a1bcc01f24d104ce00f813286e3007c9774359803e26921abc01f19ed0d4600f8882868b007c8fe4329803e39fa125c01f144107e600f919c838b007c8d24161803e1a32014c01f0051035e12587cb2b1a544c44381af01ae215c2c38adf02c1035e046800701ae4dd40c4862b0c4e05ec0e281f9066e40d20fcc08d26ea18ac31380d702f607144439513000e140c0d7864703f203b4142877325f5035e00f809901ad092eac68e752846563463785f12b6224e404680071c1e0f8c443818908f239bc08987970c7215120c5d58d1cbe563472e83450be2563442b818b19ae462ca6a8ddf1b7a092c09e841326520ca44ea418b803e2af440288570f5e544c1a88ddf070610549568a670f22062c2124351811a001c2e291a10842380c2388dbc86530e8c1944345a8465634629418b8326006c6be818a8653244445b897707060e82130d10f04c2438a174d0e305d2443a176d10f21de0a947db42e9843a41e2102c2dd04090af611094da840f19c433982790032081a150c08d05410abe15982a18542001a143c2d71376332a111d0b51f460a6486341c38f721ef422140dd9022340a04cc1bf0376556c81a8006804f007c0df9354803f026400f8577294a007c04c80270aee088a013c0270132007c2bb8fa90eb2190446c82ae804f007c33b809909161a0c24480270e6a15dc0e14027850e007e00f89ff299e037401342618faa44520e1cf930509007e00f80990916122456d83291c3227fa076c2bd2281009e00f8adb07be28f2011c02308ca11ac8934023a1e21184871401f8132295c54980ed14622acc0768a2715ce0ba42268489013203b40cb84af0802192c244809901da065c25792510e6e289c06e857b0ca2121c01380230cfe007c50d8a3d294e4fe4a6782611506070c104844915aa2afc09f883d0b26123c2f389d9213a) (ReplayFast.packedGroup 6 0x17fea1195b88bef44b48b8821d2141172e32085cb2425177e7f287d51fcd175632393750b97469c0bd82728b57016c2c14599873a07722bec57d0c65160e0c493750aeb01040fc45738a560622165c647059514ae358804703b913562a88a3f0a7500fe438803f0901101e79181c7854a3b5a01fc871294a159496a89f714524e7cac683a30a56362c8fc8017011a03042ba84d50e2e1dc40e38bab011a005c96a89f7074656346c58a2910e214aca52856523f24e7c060857509aa1c5c3b881c70ece35ec2e8837707622eb44c084072ac218445c080f316ba0f8c01f41c7a73e1b6c2b980c100e21a7457d81c709fe129c31b88e88ae73cec79082930b823bca26ac08d002e21c44fb92d50746562cac691f91b1628a49cf94a50aca03042ba852b297a13542c18573160a579c0388f4e8ae71b6c3cb857300e217522c1c08d002e21c44fb958b2b1a47e46c58a2925aa0e8c295939f294a1594060857509aa0ddc5d58797076245745d683e313022e0226ac4d517561c7c5d044d589aa2bec5db80710ae5135636d85930e3e2c145e08b2100e201e409d84850f9a13522bac59315da2cbc5998b311612123c31b813b090a15d438f8b3a8aeb129c27f856d91d21f3c159455f8e1a156635884da8a8f3e747d782811f8514fe1408fb68a7715442ba87a104e51416386831a89e7002405e8fbe89df1dc415744b59eae1dda255c0ab0b9911be0c093270809118e2318478889f1a2435c41c1838212aa11fc021047d100e9fe81a687ef00cc32643a5885a0e921d8c6390ab10ea6277808c831706fc0c5436d8c16023219fc53f01190c6e2cc808c85e740d415442cb83f2063a159c64906d906160c2846e83eb0ec40fa41f1891e252c4af8aad153102563a884b4801700f442d800b24f64c944928094838f030457d848f15f100f60cb800b24f647e40e3864124f647e49928017235e00f20cbc641235e0596005927b23f24c9405c8859001619048fa927b23f24c9400b87af007a0e240d68b17162a31a492e40e9977e2c7c0628b64812b47e405c400ba6f647e4005886b10aa005c0f8858f255e198c04a840307ee48d45ee8cbd196632dc3d78389142502560f8800b012a21540b28485032e03a45ee419790aa0254242858f0cc64abc41789d30dca065c6688ce703334b649e1419790aa0254242858f0cc61904a838a3303120404082950f00b612620b2c1f10b1e494c2e780170cc64abca5e809510d620c42268165197633c46678ce523260f8489c933f088e065c66f4165802e002c4358855033220c44358095001607c42c792af0cc6005ca5e81650c8211341f081ad18ca312c99f848f18be0cfc89c4165835a30ca074c389090a32f40748a6702c907c6005844d0406215404a886b0172121459081f1110e0e242308ca717c907c604a886b10aa02e424288871642299c060400b90d620c422680172c2a27148ea876d0aee1dcc8fc800b19f211141d490dc80174c44a5e85ff1062113467c8275088a437409389a90c5605ec005901b0181002e3278e691d72360c19c800b09e6410c17c85aa836b046c09740f78c4240e2074c7af03e2297204ad42323f2005c443842510d620c404a8cd919b62f8c1c48a6314ce0f9420083fd28de03a42a38caa812b005c443842510d6215407b81b5012a066420181ad194e0f8461641b5880606640d68a6706fa307a04ac403063a02540ccc1ad05e5025604a8a67194e044c1bb8bf307ca17da07bc01710d60c6a074c0e9035a327a04ac99b036a113c2af40178b06253495d8095117a0d945ce8b9b173e005c91f80f70cc6044c1f7899b0181005e1b28583002e22f404a836516264aec5cf894d17362e7440280bb0bbe18fc2c1859d0f2e4ab45b6839303320c744e885050a66137c159856d059641ca0cccb9f05460662282c5df0c7e0d9445e809525762e7c4a68b9b01762e744028b130f2e4ab45b683930b3a05f418e89d10a762d6c97f8417102614144cd409586ca47e44a685cb012a177a2e5c67f0bbe172c2c191f90d8e06b45908a63002d1b1e1f281c68cff4aec226894d0176172c2ef858317aa2f5c1c483e50cfe48fc331811301821e5c9a1937111b64e144e488d50d8d19fe95d82250bbf1b3c2ef931f117a19fc4a68b05160647e46bb46cfa63e0d944a692bb117a19fc2c18b07160a2c0c1f2823d247e198c08981b5018119fe98f836515ed0ace26f867f23e20aca33fc4df0a7110ee366843a8c7f4c742fd85f30c7e160c2e591a717de19fc24a45cb835e172a365c7871dd119fe27d85390a6e19fc31792988d8f03041f894f5171d14ee2a8863f0b0614ec2e6931d0bf617cc5f7457394b21b1c2b98f628d8f20744118f608d83016c01345198ed21972272c4e50a323bf235cc35718490eb61d68dca8ac31ae42ad43ad994a12145424353822a2f52074cbdb18320d4c2b040598aee1d64074805887430eb424340e981d219041d046bd824204c401343a1837e544c35e83a0896b12d437592ca8d7b048401346b98b9e494a359c5b3054d1aa67f1829b1f6903d635880f48d4f014c1c6893e81231a44048418b8d8e062a34fc50b02011a661a2868daa161022345c2191ff519de0608b91091e2e4a260c4c90d2a130233ac24d12fa1a5a1d7c7630ede0eba32ac2870319184e0468d288b93))))) (q (q (q (ReplayFast.packedGroup 6 0xf7423b82dd011a106413980ad08461354436886701f60fbc42a8635179a2f3c93b83870259135604685c308320d2a1eec1f7050904b65c48611179e4f1440389c3132a537409643b5979e0e1c5e643839e460574871425787ba0e0c5bb41f780424dd40be808d0c56189c32386310b8a07dc3b7822283ef0624010937502fa02340bd8495073a026431586270c8e18c42e282cb066e15cc3588177035e221c36b88670ee61d9497d825703ed088e111853e84af07bc26a40d790ce035a0fbc12105e60cc41d181bb08ee0b2c00c8257010a0ed4127844b03ee05f40e244d5a8c2093a1e8cb1b05e6023415783d1098f4dd401043d18c62189c315862307a2171223fc69f0ef10ece421844887330e7c8f3438d968a48ac07d432fa13e083487d41eb94ea146c824913083a71d643f041ab8e3e335a0bac053071a07aa06ac1750376074c0d5832f01aa033c014866b076506ae0e681bb0f7210dc0c18597104a0f640d583330e1e174c1cc417582ea0eac42f86f90e9e218c23d432f91ce07340dd81d30a2a05dc197848a849321a4124447d814a031a23ac69b0a3e1c948f08002887f10fc14e829922bd10fe7f4829b1fb51086675885d19d9103630480fd18f9100e1f6840c875b1ab41a286530b8a10d434642d78c82193c8d3818f0c5618c4143839d0c82063c04c81f90b1e041402d810085530fbca7683f4850f0aa49ab82ae831b063414383f305ae0eb21e6c1bb037e069a1e4c67f1f690df61be8b990792005c32091af05990f268fc8b98876316d41be803d17310e9e39d8d28873705fc6d543738ce609e2151c59f0181080e1cb83728267080ca2f82a2807b47e400b8037073600f40998b228743002c112439b859a0df605d8b9e843b0874732436fa52647ea1adc3570ff10d4e316940306510bee30087f72a9e0d5a12ec6050741004e00981dc84ab1a54349869122f1092624085c1047b0abc00b8020836306c41248299053e3a720cbc40302eb1c3c38481a682670d4c5dc4087835a00de1ee8af7160a021c5818037160e065c4ee823d24fa10fc579813323020df43d880c10bc2183c4758af4810f0f7401b8b07032e234401b8e07160d00de01b817515d500de0cb825d15ee0234582803707c62bd420d89dd251e021c57d847701821c7c1bb83a707622c0a0bac19704ba2bdc0468b05006e0f8c57a841b08ee46846be8377074e2bcc06085db160500de12e8af7032e2c140ba841b293e11dc4368377160600dc1b74175960a097457b808d04aa1c7c57d8175251e2baa0bacb0504aa2bd417d89d3243a1c5c402840f02ea0f24129828485f7097457b80bb032e2474579847f23162c0caa28aea84ab097457b80bb032e2c144ee82551386265417d8af5123a2bcc210847706ee0e6c5819545006e2bac04380c085f7097457b8475032e09744a28af684ab2c1405d92e30c1a0954580425d81760d6a12ac63904b9065e5828255160e0f7457b819716010af621b83cd0311095615e8255011a2bdc11e8e070c260956578825505fa0bec57b8aed10ce251a12acaeb0ca62bc4582847d15ea102c12a83e321d242bc7548b010c82135223ec47d15ee22ac23ac475160511f64088aeb160a0f9411e87cb08fa215423c92ed2a0631dc2838ff888fb2c141f290f710c22c0223ac03f16010f76580886f007e2c0a1b7cd7d01810db693e8d2886b700f458042bda3f22c02159c37d14cd02ee05d89b705162e6405dc85527d202ec42a95030182002c1458b9d002e2e4c05d85770b122e545c88677068e20cc39f8b5b05660af48fc8b12857b03045ce835b057a2dfa159c5e70b2618ec8ff82b312be2b4215ec13f02762db44c78af681770a2c41880ba851b1c3c3bb428b85160e9ca4a428ba846023442a88310b0a49946bd80170c8247e49bc803f0bca17cc5da8b1f177e2c0c5d48bd3018218ec38f848f02760d1c2c988330565081e0ba8d5b018a25720b2c165140224944fe416582ca277c10389ed13fa47e41454165940a1f2c10389ed13fa53fc0b28a08851706b44f1420793fa21bc01f8a0083631a24124402180420a34386808d057a136c35886ad08ee0db4145402187460082064c595011a15142e280c9102d0086010847d004202341ee828d0e1a136c3b2856b0722081a010c08d051a0f742d9817b0042004c00c85450e1a136c352818906de06fc23a82e524263d743be84790362022c32643dd811a0dbc146870d09b61ab47c3818902fa0f7400c80ab0b6211d49098f5d08f220745e7942301f610ae2e4810087bb0a3428285b086df0a34386855901190a361798aa5011a0bcc0c4852b0416378497383dd0d72251c01c87730ede1d94146842b05320dbc863865b219510ae01c90b3216a196c85c428d80720a34141836f21e6196c877422384460a3414190ee87bb023417981890a5610ac10583370662131c35883dd0a8e06e43c186c7090221c43b7876509b614fc34e87010d261aec56c8d748d8f1f4c3ea80ed0ede14fa35ccff105060a6486144b389660bca1eec3dd1f811a7634e8fa68a7f3e8c29f8fd28d3b3eec1408fd68d0b1a1426d46899d0a0a4c740467fa1da0a7c823428b86820f2c145465b8a36196a331c2931efd0dbe862836f21d91936308808c8c7f4e3c6f3463380fe181c0514611a9162f3a305c7db1641) (ReplayFast.packedGroup 6 0xc4893821508da3482018c339066e04e48ae402f805e085c878402f802a00bc02984bd00624524019d1f3055d00c61fb84cb22aa05a48a8402f806600c4017914920b62244810405380a601d444b8975019a4554109821f02ea416c349915d06720cccaa140cd819a1da48ad86a721e104ae4da83be81230244157411788b644fa048d0f1002a0a140e6812b1e7a06448aa8091046a425408b82c10586401c285915a832304ac79e81cd050a3f54878820b002a1bec11c91f3212a45240b4915101fe132c285892122b62b2c44741698b1e1dd41df409182563cf40e6828521e2005436b824f02d2401c07f858f0b1a0efc8f98255012105a6285834b0b7a1de446a857b05a504ae0e6828521e208dc1228241212a45540118ac7200e142c07c8778822f01bc8aa820b03be1afc1fb897b049e452447291f312ea12f419c86e10d264572066d27b077d02468a4812b22b5005615780150d06033400b83bf0b0e3afc76182852b861fac12a935b00961de483980ab2bf6190c6be8090819b06ec02180cd00fa07e432381911caa1262066c0430d0d005600a8169022e073406682bf22aa0c34a0042bf802a033487882850b0e1b5c3bc82bf200e503464b9094857f06ec2d540cda1e20a147ea808d0b0e454400b83bf1e7a4d6c0168335019a45543bc84cf05ce27a484a84d302ea0afc1a483b3227d033619a87692bfe456c84a82c3019a24fa19ac217045e4254aff915485a3092443383be85271d5c28a428985264fc2064c6ad067a0bcc74181b10e1a136c1d680c9066a0ea41448a3f05a10a2619e82f30e1a1ab432384da819303241d6833d05e61c3435684db03623a0c04c864705110ca6035848085131c3438286ad06520a24214840881930eb419e82f303623a0c2d683c901921e242e243c9867a0bcc38686ad09b60eb41e885290b5e16b41e481b11d06168a1e8c5ad0b5e1c3435684db0a6e0cd41d443c98ee60f441d4853686531c3435685c505120ca442f8eb8875b0cf4179870d0d5a136c2ea833d05e61c3435684db0c8e0b2c7ae81b11d0602641d6885f2b620a221d6c70d0d5a136c32380171dd20eb443942cb867a0bcc38686ad09b6005c0d880990c8e0f241658ee9150e0eb63c483ac85970f2442a833d05e61c3435684db01321054098833b090e0d5c2e787ed0ea61b540fe82ca87930cf4179870d0d5a175426d429387920a4c14c8f80876b332407e8c7881d303a430543a383ba0cdc47840d990da21ac71d886b01b233b2074c85d01d10e3e311862b02fa14ea024c0492bf50e1e79a8f2f0a3e3b621c1cf8d210e147c84542c5a26e24cc731419b9f7e3dbc7ee82c50336116c64d4343811a0404694433f987e31bc42c8c6c865f1c3c1ed431b9eae10549ef8160851b47146eb428984f249b427b87a084c30a341424257984a058212ac50b24cd082621f84f283ef088426d83290e92212a0e3c32f20c106cea898378825b04b47a39167099a45ba096c12d1e8a133c8b4412d899606ca06bc2410bf9024627b857c80d707dc06b81f7055e01ac04680910bfa19cc09683dd0bfe0c6a096c09100d60f740fb808d28460abc2fe867301ae0c6c00c80ab0856062206bc2af0b8211da048c3a3041601ac1ee8477038e08dc06b82b505c60824049808d00d6149c0fb844d1f4a04b4176825503120cf404887d51f7a0a9487a409184ae0a947b380911f150956046806b0a4e07dc226812d05da04047fe907900aa161c8f991070d2a39945528260841311dc1ee80d705c6106c15a806b038e08dc0468527041607dc7d28209011a113409682ed10e2193412a4257a0e23fe404890f084ab43d48388ff921e21f540484209954a071a096c12d053a0a6c7e98f8f158e3da206bc1c7154a035a096c12d053242548aa8ac7200d04b67b58f91158e3f9206bc06b038e08dc23b83dd03ee023410485150aba035c6b8810d821a23046a182a5107d04364e6883a81af02341ee820904e602b40c78635038e49dc2ea92e70b96508c03582370a4e11dc1f7820b01ae024c046885510ce21b41da812d1799035e04683dd04e6172c2ea855d0a2a11dc03581f7021a095443680d71b8a23044e640d790da215406b4255811a0bb412a808d05da3e94226885510ce21b4225834904ae035e06b858084af0e3c48c89750dbe0a245f8420987ba11dc0e3806b00860f2c1a18121083a02342a8852703ee0f342ea85cb0412047c20280292b1e021403085630b221de2104c3dd015602342e585d503ee3e9423b81c700d6508c20c841d046e149c42a886d041211fc3b6858110da023406b8dc504ae20ec38f8e5a84af273438f829d116636fa06bc08d1f4a035c38f85df04c20a641ea915c8413095c5e641c783ee0aba035c1f7055e170403540838b320232035c3dd08ee01ac04180fb020a02ac18d86730eea02341278598810702340fb82091f4a05740e38082841346dc01b41c782ba04a41c1816785323b7a094c29b038d020e2918eda80d7023403586ab04721662035c3dd08ee0b7404685d507ba11dc16e808d0b960f7423b81f7067e1de41ee847709aa03ec04681f71f4a0b742a8833f10da0e1c094831b0cf6082403585630b222f3404182568253006410495a30ce216445e6825702ce4ee409485ba870f0f7423b808d05ba106413980ad031e)) (q (ReplayFast.packedGroup 6 0x297c7038249002e194c2b8817d129e0edc83681cd034d00aea7f8086802b00148fc8e070492005c16640058492297c32095c7000a00044328b9d002e2e4c40d8b951722159c253801512aa3bc439b87770dae01e432b401591b62a6492e400d9c0e02e2002d4ff23f2381c05c885d01e1000600a800122b600148fc802f001a21947038a5f0eae457c079802a806b21ac01e400d800a00bc0058015001900be0028015005e0df4438886f007e457c05d8bd4805f005400291f90002456c1688a5f0eae00ba018d1f9163d00be0798ab9200d00ae0749006801f0df4005800da84647e41128036800b0efc03583bf0002456c00a8005001a44fc00782ef05d60b948788023200e425486481a70eda1da48a8915517da086435f940d11c602a444a81ad1b224d341208f3c801f00048ad83bf000a003489f8843002a43c4011887307564a0a006c45b21e1001600a8b988003003c000800d22a200141578737002a1de43bd852704723cf427d8fd526920a448a4400f800a4254878802b1e7a199c08b802f001a4254878800500563cf4333844d001e000439b80151d7e3b0c14280ab05c6170c2a88171096e1de437c877b0c822b12017d095001a4544002900700ea02947ea402b801a000415787370a4e1de2007c2af000213ec8a4800d22a243c400287370ef203d429381dd1e7a00ac26586a680030004007909480033f5400290f105860c1c47d88f911be07940f480011545003e878800f011a003400282af0e6e005414282df005e0b1c89f80bf0ef100be94f8b26801f3f540069151000a0abc39b8015200e02942a18091212a003c79e90f105920c1c7e28050801f06ec0218237016d00360068f3d002a003c893815d005b508c01b400f801a3cf41578015284600dc0ac802e801b43c41578015001a1134046852722aa003c803802d09222b1c84a402d80d64c941df400f855e003402181bb00b607e4909806b077d003614290f1000a0abc0068fd500624254361802d006a401c82880a511ba079400740358086090419c915d002a0a5c85d84eb09c6058c8a490210b6e0a8a018c2af008643c400280151d7e3b0c11b805f092254cc4c28603097a138c8aa91490d2a50e44ba89011b2a401c0138143019900b60068fd5006223740f2802d200e0294007402d801a00c490a88f721e20b0c8938005005a44fc22b8304805b00540164031a1e20b0c3619127000a00545d89437227e401c016c2e300462d6a006c253055e43c429391550d7600b41208237224e42540069007006245742b4898b242a2ec40f3913f22360f2c2e14031855e010c129852722aa09048938237212a003480380ab00b6009c16186bb002a0cf48108333223647dc574834d14fe509446e88e505c615048f4892d227e271c334831508ae103c654400d85861aec00282af1d7a3b045f6805511ba2384472921523d225d449688f70ad2457419e90210666446c1a68109062a0c64332866d0f0a12eca1c87430e821f5c3ec84a7001a00c444689d9105e0c2a018c157028100b6157804303ba1ad427d9149000a0abc00a8b2d004600c4378400f855e02cc00180390a22504c8a44005a1e2082c15781bb002a0a140168f3d000a449c116821522aa4254293805f0922516436682051da60524190812e800b0abc0168f3d008600148038fd50416005402783370656408488d8109037200d40b280a510ea2274456800f023201340aa8096809f0ce41058015066e13ec15c86f0805b001480390f11faa0a14164820b055e1cdc00a804f045608bc10b802d224e455484a86ab0d9a097c8e483370136077427d83010672029c00882b928c603041c894ed072a0ec204dd021227e082c2708005200e3f5405282af03761cdc00a808d0136098c1338161065644fc00a8165223606e408483eb114e031c0ca8133101a39f204dc32b06de4a4c0d482a90265001610580051e7a43c419a8284800b0abc0658fd5002a082c02190bb00b6026c3018ebf1d8643c414280270286033484a821922aa13a48a485390009033616f8d0a8197005410582af008642ec02d809b0c063afc76184ed09ba45548788285045a086489390950422320a05fc2df002a032c22f80bf087a0df205fd0f10046116c12f913e816f1394599409180aa0b5455a407580aa0b5455b40538b3609e2019c7970c722852017c33720410056029801501fe0054029802f012227a40198778802b00548a480531e7a02442c7858d02d2455426690f1045e34aa00ac053005e024400a807522aa00ce14295ff01fd005600a858d006501d636b802f012201d480389e90ef101d602980bf01fd014e017805f0122014c2c682af2846300a029c053005e017c0de8091002a45443bc86cd27f63ab4a2c914906923f5415782850a3600e402180f50a4e0814aff826702c2136418f90070f02041c05b911a80a700bc02f809128860b84142402f802a00bc8a482af110e4b9a017d09500a645540178f3d21e201d480380f91faa0a1423f84c122a101d610c86950d7e01541608bed158e12ec47188e5089a22a44ba86e1099245442c784791faa03f423e4053855e05a484a802f1e7a024400a90f11faa0016293808d22a2123428d803900a61da48ad8005042a449c19c803109a21092002c2c3281e0c1c002850f11f5014e8af812b084a) (q (ReplayFast.packedGroup 6 0x35c042824f02ee00840be81f903de07cc220408585e6012c313862b03f2021405181890b5247c206bc52f26ea188c19b80d7046a0cac19c8e7d084e40a40ac8cfb23e1056e01083a682b340a41814157908e10220a9c6f9075607020a4c021067e222c684828c828311e492740b18052061c13480b0826713d40034075875601d208bd55f055d042692787730395001e00381090272508c6278117021204ca09cd2db000904ce8fc8cd2821304240058006825704ac18e8397079e0eec0a981fe825712bc4c44119885a240c20f4117835a04260038641235e0084a118c390212384c8fc8cc11c2e045442a86410cba163c5c8410980420d945c840bb8866240c219817d0bde187c2a5862d06464a6406a8402800f008470a8117000e380415e80071c0202ec46a8ddc817700847278e1507fa39340108e4f023202ec72581091c29046601080bb1c96001c7008e151c9a04e4666960f11364a6c6ee87231c920fbc08c40bb804238540998ccd0176584c62440bb9c9a008405d8155156238540a08133199a2e9c1c28e4927124a3c722863702ae37740a48dbb0256393c99483e5028615544e9830f1a561b94092c3ab098902ee0108ab11c2a001c7008141026633345d383851c924a3c722863702ae37741bd8e4f029236ec200812b02b224bc23982ff05fa34ac7268143024a0c3c3c880bb0a65056601081411c9e055c6ee8e15029236ec200812b132a296c7264157804238540038e01026623546664149804238540038e010266333421993a3174d050e413837b027a09f20a0c021000e380470a942318920af40d68ccc800f008470a8007022f04cc66640078042001c7278ab1022e508c00f836c822f008472683b91c2a050444d9613022e392a0a0c0211c2a377472683e108f2001c72783b9156231241bd8ba7070a26ac47381171b76392c42f912b075649c4695400780423854418812b15622e9c09c8ccd070a39249478e450c6e0ee400f81b32a26377447984431c9a0fb40d083e101e61c7c003413980423854099d42310f504ae0108844821331241c4817714ce042208cc2b31c9d045e7008ddd24c63922084d2771c9103863b7877101c1041e2668fd281ef4d8478c40f580860aba079c2b7104d03c625c81fd0da903a613282f281c345347a184cb22a5035607082652331033627382608197119c13084148193008401e8855122e0a3404c80c7135a188406a92ec818f00840fa40bf9e021d3c3a483568177544c4d58189234e0284090809901ee09a401440b590221ee41fc8450807b008401e8dd7016a00f46569423007a06b4611403d816a02ec010892525b649ec0058855007a32ba05dc0211952249493d8dad1bb102e604582d6816b02d48fc8a80816b02d40c489ab284617240ce8498816b03ec0c480839356020a052c4ef020901560108d0123f609d201ec0fd1bd900d67d882af050a43bc0008009006a1de428582551ff2056c87584fb012647ca004c021007a0a7415282af0b1a163c8f9800921d61dd43b6848300720bb487981890d761c0c19e90f500aa2a447098e25099a3c6407c8ff9014a02d444e88a123b24aa41f44055855e16348f9858f00121dd40c4833d05da43ac04c805513560dc41c2842521ea163c2c68e451cba13343cb8f191cb603e481b8e5708dd01560c48cd7035a049c629403d855e144428e805527ba00d601e8035000102de33c86848167008463c40a980422212053ce63086e0cbc1ec409b835e156a048d12f226a147c53a408d804234a2043c0211c75020e067849880ab147c152829d21d50086041802102fa015426382ae8107015411e4079830e070a03bc0c9055d01d63fc87ff0f760d5a035c52b0509013e17488232222013c10e90e480ab17041944051887e3efa027d0ab21320a6c83e403f81ee469a017c299053a0002010c02f007e0084358808280430bcc01f8021011a01dc2d940458642092a01fc03f0b820a8201fd495011a01ac104403d807a14847e8403d854a1aa201ad10d05323f8a017c06b128d00ae28495b2802b0fbc1e983f4801f0c5c1f3400d9a3e348469283631a45001600b800510e20924437803f24ca28a496a8947297a2ed45d48bd50182011404f828b1b450016a11800510aa219401a4005a84600dc8fc8015000a508c00693e90182381c320803723f2005c05c838901e2217400785710a5a20a49c9400f802e381c32091f523f202e406080f10f2e217496f800f2ad61e243c386412a8d003e8b2917b07c200ac659400d9c0e297c00287170c8247d4a11803723f2005c5c98b9b172a2c4c1668b910be204ec00640058c8247d4a11803723f2005c0078a5f1c0e00140178b93173a2e6c5ca8b13059a2e442f8813b103e0036006925c805f4fa4017402b80562e0a017d423006e47e400b83690182164c00780051c0e297c32091f5284600dc8fc80170c6e00bc58f8b19162a2c8442e864909fe129c2b381f107c226e458885710a5900bea11808680570dd405c401587420df2006c56709fe129c2c98637091e15b2002d1f929fe0054006801510ca00147668ecf1d961904ae394ff23f2297c1248017000200dc1c4912b00562c8458b8b19162a1c7c253802f007a4e6c57086d702e62c3a01ecb1101e62c3480583f3228611041ae909b058243da017d4ff0c82) (ReplayFast.packedGroup 6 0x439a09ec1050009006e15782d924ae023200ac0b903120014082801500361af4052c28505e61dcc3b88624802b006ca89809903f2063c310800526ea0de408290dd0172027c0c484990d7a034414282f3002a0e343b386d110a60874150401583120bcc1988005020a437404f80150b1a04f200dc00521ba02e404f81891356019400d8331014a25f40fe401b800a02e4032836b11de437400d8011013e02640c4810501be08b42c68587027b0dac09e814f210904f609a8517004207f487c822b1e8903ee045808c817303ec002409fa42602e432094230132062402081f900b6042404f4125a0be1194827409f820219642fd809e8173484c0bd80990312126490980f302f2026400880b88213163c00240b981720012079c17d02f6062424a839d0a5607741b9828481d71c0c23a40919eba14ac1044075812201d2073c45d03d10386890912309924492060d0ed21de132487540bf81c2042205dcced035a31b2048c091035a06ac676409198da1c7c629407583d21c7c0434057873a189c1c78179079a022c002401586620cdc1b58014807713d40e5800680631634003402d839a0562002c031005a0554002808c806f049c0464031806247e41304031800a02fc048803b00ae02ec5c4834f07c211e44fd81130692049c098803706f64e4c018828b08f227ec03a40bba47e2e2405d8037113605140609263006102ee1a4817702aa0dec05d8259006102ee91f83e108f227ec45c807590be12fc1d580750a99015e15e803b81ce02440bb80bf02a247e493b882713aa24444e986e507fa0d240608593007600c4b09803706f604f40a185eb03f653f418786c501e602ec02b85d30c0246548c0800702e2129c0758bbc81e700c431c89f9104e276c49889d3120a0ff40b283e505ee0fc40798b370f361e5438d83ab0df235d4892405782ee03041fe803b0062584c01b81430bd6164c0fd837b104e2754488813d29fa1b1402b830f0c7227e44fd89d3120a1b94402834902ca544c9ba8bb301762e241f094f5062603cc3cd87190cde4aa44c58199094a001c37b84ad0dba3d5475d913d224a17641e281710fd2431c13284968177584c01b85eb0c7202ec5b18555024a2cda0a8d1f917a1039e05f8859000a2f42048c1e5012249f413a80bf03a600c48fc927d02ee09d45c494f116c62f4449c823102a205fc0f3919b07de46549ba8bb303d6270c4e5899512ce50145de80e7032603044d6861d04fa066400341eba4fa09d41f0817726ea2ecc31d927d17a253c45b1815103ce466c1f79195072e0534a89927301c6001c9218bbc83cf0e5ca8441e591aa024205fc02d03ca06b405f8bce83a700145e795ed163a05dc46a927d235a2e245e8874507c2329c12840bfa3f22c82048d1f916ed02062fd800680632f340189423006e06b40f340758dee217c78087b90c02185405f87a705f619ec244405983d60242029c05300ea00140d380590b960b5a03ac6410aee014c040851303a60a8c8fc80752a3e016c53f828480eb074c15191f90aee014c04085132a42508c962801723e6001c8fc80810aee4a9c52f91a700e9074e159808100a6074c16b42b385460204029857705531de42858284854700142bb81008043008436c42a180420ed2006c02100190a36010828c802b008400a419b8042066a14bc02105950a46010840c851700842dc427d80420e6a13ac02106f909860108b9884bf008433a42558042192a0bfc02102fd094e010866084530084114424f804209d20cfc021033d05b6010816c839f00840e7424b80421a5a124c02113d5090e0108242847b0084314423980421c4a0a7c021029d05be010816e846b0084445422f80420cfa116c02107e908960108a78843f0084537421d80422a1a10cc0211555084e01088f284230084af8420b80422582102c02126bd03f601080fc822b008408a41ff804226820fec0211a4d07d60108a9c83e7008470e41f18042330a0f7c0211c4507a60108e2083cf00845cd41e580422e720efc0211c55070e0108cc48383008471441bd804238c20dcc0211bf506ce0108df2833b00846144191804237e20c6c02110e505d6010844682e7008430441718042110a0b4c0211b6d058e0108cc882c30084658415980420eda0a9c0210891051e0108440825b008422240d7804238e2056c0211c79028e0108dfe813700846fe40858042375a040c5770a3215dc32c85cf013501d601081cb088e01d409640538aee014ca524075831a115432a40538eca15dc0d7856080574dd4311862b0c4e18c4029802b01020bca015c0530e521abc297809909f600ac37c891b00ea10540a987650f520d5c8f884b1060608dc36a402b8042014c01593750c62189c3158623002e1984040c17d0b89014e010802b26ea005c3f582af0afe1adc02584a10b6a21cc54382088057026401584fb055e026401584fb26ea1abc394805305e500ae0158729055e008401587490e524dd4318862f0e2a188c313862b2b6214ec0569073002e012c8f888bf02f207e42dc8147010100ae015872d0d6e0aba015d3750c620d14029808510964984ad8802126ea18c4313862b0c460bcc025802b02ee07e460481f307260e2c15d4085a6ea0214029c6310c4e18ac31185c7015a1d5c0294085868a4dd4318828505e60ebc3b2804b10a6)))) (q (q (ReplayFast.packedGroup 6 0x366c00a8003013e0264052801b0122008c15784ef0ece1c3423386d506b5008e0c48015013e024400190e7014a003409385c900ba017c00c831101320cf419882a703b21fe4984818b07ae1b9c0da82cf02ea066c101805522ea4034880916d061245ca00dc1890006040405287cb001a049c2e4805f009a163409a93751b360064188809f022e1db442f87730eea0cf419891e700360be486e948503fa021c11680218bee008489c882322d5006e0a9812d056a098c2808fa50d1e01d403d8023000207f4010804f042a429a00cc189024e00340208099091656e4081882a802b06240068041013200540bb818f024e006c2458019085656e200dc1270242010402d86c1217601cc24c4015801a005402d809f10aa000c0c480410622026409384990d7a025c04e80d1050a0bcc07b833d066214ac35884e703c60874204842f0449005604f88550006062400680410622026400a801b0202096c2c68135024e17241938061006e139c3b8876709ae127c125821d0c4a089a01bc0070aca01bc0898099055e0cf419881d9006e1b5c3b58039293208d4476816e8073215410e86c9109500de42a87770ff210bc10e401b813e02a200ac09f031200dc079818f0c8a4dd404f800d031204042c680150312003400d8855024e03dc415811f0b9a0abc29387768037049c415849504e601aa00ac00710aa010403782b5002a049c4158495067a149c29583a304a9005642a8113268a092c10e816f0232049c01e814906fe08ba001c189001a0104037809f022602641bb903b026a048419b832d055e0bcc38686c1002a0064245800301e6125413b9375011a23bc00d807f007210d40038f5d029205ba001c00d03120104090833705e61b0404c80150032122c030805f055e1c3481d809f00c6098c00184d7068621543b8876705f2127c09683970439000e0c4833705e6018c15a800d008204843608099002a0064245833b026a40ec04f8003011a00e600681890082048419b82f30d82045a001c05f00ce020c0018fdb1f1200e47cb40839fea3fb48058039841a11940fe4003800a01fc0418125244e21d400180390a2230048334083a8ca1a3c35086a3094245ea033cfff1f7e413ca33911880c700340c4804102420cdc17986c10132005400c805d055e1c34196903b013e09ec477801b02b202d4105401ba34e18740c4832d11de0104090833705e61b0404c8019091604d430d903b072e0d84319808c802b00340c4804102420cdc17986c12076025c081809c801b003405c80990312020c002400d801a02e404f809903120484093813107f60232007c2af2b0e0bca006d423001a02e404f8099031202340078121066e04c404580e30c31003e0be809f011a003405c83110312048419b8131065a03dc15780fb11de0b4c255800f02b210c40c6821d0a920a42007c0b901320e5c05a8204801b003c05c809f0132062400a81350242049c098800501be006c07b95b100ce0034157833d25ce018c86d90e521c6208c03dc0bb010d018e03184652106535c79682171a5d018e0fe81e90706085c1c3401b8312026409881210172001406f801500c60c440ba8285020a087c8de400f8172027c04c818906ee005409081270262006c007808d02f20fec031c09901560b8c44482d300f60cc4157400f801e06241bb80b9013e03dc35e8065001a0abc19e846b03fa021c11582151e0e3bfc4118f04801b005405c82e309560a9c006401b831202e40758377003602e40c481310242026424d8164803702e40c481310242026424d801b0029003e0c483770262049c09080150172027c07d800f0037019403386bd01c6018c142400f8036027c0c48121024e04c407d80b9001e03ac0a8400f8036027c0c48121024e04c407d80b9001e03ae07b81450d79006e04f818906ee0484093813101f604d405c8099011a0fec0bc82d30036003c78c8ef91dae56c423081fd03d20b6410793211dda3c741de851f1e45006e0c48127013e05745fb818906ee04c409a8127013e023409080fb013202e41fd817905a60544ad881050b1a127416c801b04361aac3b8876b1f1641ec83a90790b3203aa0bcc09f03120ddc0908127026203ec14282f30a56018a0b2c151001d03ee05c8099093603ea07bc18905e60cc401f40678312019410086bd06ce00fa007c18906ee005405c80e30c320cc419e839d013e02640338f191df23c9478a8461069a1e0c00783c11e1602ac35e82a700f63c8c4d580f7179d019e1bb818908d607f410a8efb1e0e1e0c00281650692019c0a341659dfe3bec01e800f003e0f0403d80ab1ded019e0d0806682a306241bb806f0172038c30c83310262005404c8063050a02ac35e807b028b26ac002407b828e087c03d40e38aba0a1429582f280c70c4426f8189001a0cc4153803f002a02e404f809900c604f409881210ee61d9c11281a101c61644033c9ab03021262031c189026a04c426f8d19001a0cc419e809900c61e3c08d8e090b1a0012031c5d10bba566a006c18902622b040938121026a186c00a80b9013e0bcc35e82e300ca019c0318889079656c41a086ad001a1b2c2f1860702574ec4002400d85e602e4171888907960d04356870d0e2e186c04c812b016a0d5c20a81530dce074436a80e304be0b6439b876521ce00320a1c18d043a) (q (ReplayFast.packedGroup 6 0x8bc2f58011007a008c0b78479010e207441080ad0472274c4ea86e512222a642d08233000e12349c6824a80971be437380651d0e053c1ab81712149011642a86730d02011427380cd051e062c3bd40458cf619cc011847910aa0f8c0c8817d008a0714259801901ca52f2022c2710a0500ae008803d004605bc0438043046a012410e847910aa1ba400f814d000e00ac02283e3032205f418e804b0ce61d2c02b877a808b01143a584e70ef501161cb87bd0872173c2e9850d009605d427e85d70089012e3de839708720c74aa5843b06b61bbc03040438b6a087201ec58d000e161c0b7857b043a16d411a82310057004411c8087015a070439f83468047008c01e82f3055e153c99885cc80270eac00c40118056004442a821d0092012c009877709ae01b400c40138086012c009801104ce01240158855043a0b8417382e50ea60d6c23d8357072e092c8ee81a91f32071c3458ba4809700442fa801880870124015801110aa0874131804b02de010c00382ad00b2018432f82f280b31a0427384b48097098c2fc84df0e9a1d4c0d381d900c1010e00e8511097a215410e802b0022098c2da81cf297a08d4021804908f2207c40e804b00b21df48bb87530f4a0ffa02cc511097a215410e801104c60ee401582b508f2167429294bd0bea0bcc15680cd050a032c12581d700c209743b380f1045e027403881b71e1d012e23c881d0a2212f410e82b108c616d4a5e81cf2212437c19c82f280932b7c0fa885915c9010e015801110aa08742b2877f0efa139c26f84d70ea61d64030813702dd00ae10e86f90031007611880868023087402c81bf00221c3400e86a50ee2019426d802b04f1007600e885500b2004438681bf043a11ec001835a803b007402c801110aa186c3a982210efa14c40d88311234e171200ec05900221c340df8855043a004c19286b1009601b4030841523ba38142fe875301e21b5403382dd021606a2008c059037e215410e82af0092004c38782e705ca1d4c136806300860e9400e8011024501661428855043a0bcc0258bcb09f614ac6b4811d0469012e14b81888093215410e82af0eee004c1378062802706ec10e807900261be4373832500921e942cc812e809301e4009821d064a01240eb8047009601aa024c0790026087437c824b0dee001c19286e70dae06ec42a81dd04ca099c097841504ba08bc038818902260cc419b878f092618843168235009214f40b788ed0aca01643bd800506fe0b940d280c880f3215410e81d90d62076c35b81d50d6a0e8c035cd69057208d2009c1bb10aa0874036806b0d66004c153406b90aa08740dd806b0eee1d4c2e0835a80d71a04035406d87562f2c95c87a5063601ae38684b4803b06ec42a821d04de018c00e81d5075611ec20a92b90ea64f7a00ec21d10aa09bc0318263003a019c00881dd0d621ad43bb91dd1c0a4fcc173806c80c706ec355806280cf09b4131826f0376215402186710cfa1d4c25a877d0abe15bc2c380ef0171010e0dd835b06ae018419b832b23ba076c03c401d84da098c13781bb10aa087402185fd0a4e19c435a801d06b647741d1818700520cac08840658d4a018e3738060803b087442a801d06ae0044131852707460d6c195836e80c30d5c20a825680bf01ec1f183e5032100ae323802b1af101766a7814710a1016e08b8f5c80af088405b84db0e1a071202ad5a91971013e03d8231011a439c1f280090786024c93b9375000e52f403a80010ee61dbc060846b01c100f6015854e8047161c011403b80ca02e201cc1cd003100de88184cd2215008e08281bb26ea0f0c00c4009800a008c0008037007204ac003813d007611e410495c300121dd40838fce8077008c15782850c82015c0c74039800a4ec401182af005647ca011c02305e604f4095948f0256001c011804f044600e401d84cd06a900ee7e782832185008e0278005004600ec2c6803d0b1e001c23c8f5d23e602fa01dc0ff0a161df2011c04f000a1dcc01d802b0045013e92b8004809b10fc87b403d8a5e1dc43b9857f002e05040034039931a3c6201bcf19053a3b6a011c0ff05521abc38684da804349ec0024019802a000c0c4800d0082027c0898099026a0484093801900b61b0485d8499013a0a1417980f7019e1c5c19e802100461bdc3fc40218312003402080990032016c09086c1050a1c5c09390bb0932033c09a80f7002a027c0898021004701ec0b980fd197241a46714021801a0624020812100321b0417981350132016c2c192e7024e42ec07c809d0c0200842ee87e709e100860068189024e010400c805b013a048436082f3067a000c94b401b81ce314a00cc189024e027c00c808d001a06240208099003607e403f805f01e605f40808019026a000c04f825b297a00dc011811710be1dcc3ba833d0662479c121824f01b2437401081fc804706240018101006e029409a801b001a010404c81f900fe03cc12d94bd02fa18ac311861b0622008c15784ef050e1d9c386846701e20d6a01bc019002a000c04f803721ce0a8201bc09f0312049c00d862b001a010404c81f9026a186c3198019002a000c0c6884121ba0a8200dc1010032062409381350c360054001800d013e063c30e85c9003618cc15090dd21ce21040a1401b801a062408081270b92018402f813526ea) (ReplayFast.packedGroup 6 0x62003c0130132003400387cb004b01dc0b1400780ae04f408980512996001c32880570f7a004c006804100320e7c04a805b03f20c440d78005155201641c58029004a043c5a28341055e1e4438b800300f600742f392d3100a02b2003c0130382015c0098051001a017c026804909fe000c0068163015a021c20b80c50e7e20e44eb89570aa61294003804b0031017e0018567094e058c0568087100a413202bc0130006003402f803102c602b40438069038101460098043801a02ca009c061001a042449280530c82508ca52804310aa004c0cf806b00c201440f881ef03e604ec3d7805680a30b6c0e1848503bd00d601a805080571dcc3b7802a80f30184129818d001d01de030800303d2121406b4025804a5424014400b81ee002a028c051001501ce1dc861880d7469c005403d877208b2011c3b9028d007e00f8015007a13343ba802280c30184035402f8d465192015c00900560a04017403fa90e010401f407180b61262008c2890022132487e406d84d2002a035c099003204f4031858280cf35f40054065849a0062031c05b027900d6218800a805f04cc01a802e80ab012c09e40438c82020432c400b80c62494006804300ca055402a81390015010e0dc8067002f215401080028017005c04d80630016019400681ad197d005e031806b00ca05548fc80170016384442e804280d706e4051885700cf06448fc801702c212140d94065a8460674032819d23f2002c00b8bdd186e30b47038c3306ea30d2032c00d00a9018e006819128460152002c101000900c601880048097012c00240618b0e001202fc57b00090176044800480b701f4002405981a60012006c00d000900ce2f4803280af102c103405192061a62012c025047d001e27c8006809b1bdc003404b8126001a024c601000d011e1f28008808b023c002404384320bd465f81151c2100fe07f8004807b014421f80bd009900de0018f5c806b351c26484cf1e1d00be86a90d309963c4a015c4f5000e00ac01780371e3d00be26484cf1e3900ae27a802b000d004601780110cc63eca017cfcf20aa0a54875402ba2163c842659104803f007c004401d99c6318c0d681bc802b005400e802f21d5008e176802f09523f4a00fc4070252059a00ec015005e0a9488340159f663f8414d8fce802705b400582f480230a6414f9044801f000c008400d82ee4a3c4d5818f0622484c0c48003001a239c00c809909320af406780730302040405c85e1237a0abc2d38337048a08dc10482931f4a04340b4846b08c200d2006c00d01b64c9c94294f1042605dc9098003031206bc9478019013202e4229840501aa003c72b818d00233d742af8208801f0cf403b400d801a02640bb9213000606240c789ab0262126400f833d019e01cc02d8184801b026400c81772426000c0c489ab001a003c24c81cd0302082472b818c801f02640c4800d008e0de40bb8331251e003c00f8170801f1ac401f8057054d00360c489ab05e6003435e8116801b02640bb9213000606240d789ab1eba0034993822901720104058400d85e606244d586bc8007000c11880110026021c23c881f001a011400281f510aa00ac0c481c100320394443811309fe00f2006c2310006021c23c819107c6137c01c82ae8007004c00680030842058a001c01d10aa00440a588110306520c21b840909ae0d7c16280230026005411e800308f2207c00790a1211611541c080d68047004c00a823d002221549a2821106be0784007863e802b08c4006885500220d7c9a2800303ea058c0a5863d014d003600a801310aa00441af801d001e04fc23c881d032a4d1423480b30f62008c046815b037a010c006875500ba17442f0816a8087023400980b30026258c98980450346001a011c01310aa00441af801d001e11e4234819501661ec40fa8015027e4d1410884110006010c00680c5004601146be83c70556185c0248006807b001c1248a0d0379003e2c58084801b012c0e04003800a003c00183930019003e23c80110132000c0098855007a08c4043819107c6003a016d42300f5003ea11802d055e135c204800f017100f6118803c8097217473340238b0e008a024c4a70aad00f642a8011002602642bc804301ae00f40e04043a68a11c43aa92030af60724178805d0ef609fc2ee92b3075d00f604287b1002605f49ba8045010a058c09f80031afa06f413593b1000d00ae3aa920303fe15ec3bd86a506a5000e0158393000500ae009802b000a004423c88550132010c01e82470482024c1e180490efa03e40c4831101420cec4258e7d0bc21f0c08d846f1f063e1c3e880b28093004442a920305e6004c3b38023015e01143b38737000e026400980110ca62154118824901ae070414480c309ae06f40ab8aa8808b07a472e885d1cb500f6009803c8087004c1578241007b40ec0ac402b80260014008885515c21bcc9a28479013240ec0ac824100fa0bcc0c4849900be0992009c013046207d442a801100560d6401e86ef07be1fb43b18757085e2c6c0cb403d8022215401e874f132d00f63fc87a706b61d24244402b81ba25043a787b90e92113c1a8835a802300141188043046a00f402480110472087423c8855010e02b440c881d00560a343da8413008a016441e87370efa012c3bd405980560a3402182352846))) (q (ReplayFast.packedGroup 4 0xf4011877320ca45b47ee802f20190056157801900c6016c3b8803b00c9002e01c8009802a004c0058009010e0f8c033401580c20054009800300164b9c0128029003e00c2014c00b0279009603092e708b200ac0074015802600dc00582af0ee604f2005c0130016003e0308003001e03b2005c06128460264006800b00621dcc00c82af01ea016c00d941303f200540c7848f0c8a0072005c087004a0f8c00c805b0312001435e800a804b0184a11800d00f601d4000876f00320184000800d2846006ca8980030132001c02d804b03f2008493b801d0b26123c2f39145228e00cc261817302c6021498c80c7015900860308a72800f001c0098021004a00a457080788053004c0108007031a0c446ea40258312001c04c8019007203a4038813d09de319a010c189000e00640f686f9073e4cd4198833d0731004e084809900320624909813d00c615d2003c099001a001c00c818902d20424029921300c600fc0fc400780c2003400380250026008443294230035004e003801300c207a2012c061000e00a400981e8800f02640068007004a031c00c4025804a00a600c85a7062200643e284e709ae46f401a8005039a01ca012c00d00422194012402180c21f1404c8021006e1694001823b0d6207da003c029000e0622014c03100aa) (q (ReplayFast.packedGroup 3 0x2640068003000a011c1f2800f00ea017402580010ee600840088337009d001600480190006073400383ab055e002c0024015801a00b2005c77321cd0026021800d0006002400580470059002e0308009013200340018019062206bca11807900ba012c02d801b00ea01ec32981f907ca2aa400e848f006500260308099001a000c00c818902260024037805d0096011402d85ed003607e40c7807b0c8a57b400e85350f2e25a43728be7094626cc1c485bf02bd002605c8007831200640e695130242005401382f280070184003800d013200240c480130006002c15782f32a26221c68c801509321af4074806d000a) (ReplayFast.packedGroup 0 0x2e004ca1180610012006437c8189002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35623 : (runProg 6 (evenMask 217) (s35623,get4 s35623 0) p35623).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H3_R1_H3_R1_H1_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z65 := (m.upC 1 1 [0, 3, 33] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z70 := (m.upC 1 1 [0, 9, 33] (by decide))
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z90 := (m.upC 2 0 [3, 0, 10] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z113 := (m.lowC 2 0 [3, 6, 10, 18, 34] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z491 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z497 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z502 := (m.upC 9 1 [13, 1, 25] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z504 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z533 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z577 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z582 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z648 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z651 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z653 := (m.upC 12 1 [13, 4, 44] (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z727 := (m.upC 14 0 [15, 12, 30] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z799 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z801 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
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
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z972 := (m.upC 18 1 [19, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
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
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1010 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1088 := (m.upC 20 1 [28, 4, 52] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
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
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1203 := (m.upC 23 0 [22, 21, 31] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1212 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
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
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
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
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1483 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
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
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1634 := (m.upC 31 0 [30, 23, 63] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1775 := (m.upC 33 1 [37, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1843 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1844 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1946 := (m.upC 37 0 [36, 39, 53] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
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
  have Z2008 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2078 := (m.upC 39 1 [38, 37, 55] (by decide))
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
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2211 := (m.upC 42 0 [43, 46] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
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
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2320 := (m.upC 44 1 [46, 60] (by decide))
  have Z2321 := (m.upC 44 1 [46, 12] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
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
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2637 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2742 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2751 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2803 := (m.upC 54 0 [52, 38, 22] (by decide))
  have Z2805 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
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
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3057 := (m.upC 59 0 [58, 63, 51] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3162 := (m.upC 61 0 [60, 63, 29] (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3174 := (m.upC 61 0 [63, 45, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3271 := (m.upC 63 0 [62, 59, 31] (by decide))
  have Z3277 := (m.upC 63 0 [61, 59, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3340 := (m.bitC 2 0 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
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
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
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
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3988 := (m.poolC true [7, 19] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4026 := (m.poolC true [7, 41] [16] 1 0 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4029 := (m.poolC true [7, 47] [16] 0 0 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4233 := (m.poolC true [14, 47] [16] 0 0 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4235 := (m.poolC true [14, 47] [32] 0 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4266 := (m.poolC true [19, 26] [16] 1 0 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4310 := (m.poolC true [19, 62] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4349 := (m.poolC true [21, 47] [16] 0 0 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4351 := (m.poolC true [21, 47] [32] 0 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4402 := (m.poolC true [22, 47] [16] 1 0 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4412 := (m.poolC true [22, 59] [32] 0 1 (by decide))
  have Z4415 := (m.poolC true [22, 61] [32] 0 0 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4557 := (m.poolC true [31, 37] [16] 0 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4581 := (m.poolC true [31, 61] [16] 0 0 (by decide))
  have Z4583 := (m.poolC true [31, 61] [32] 0 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4654 := (m.poolC true [38, 47] [16] 1 0 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4701 := (m.poolC true [47, 61] [16] 0 0 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 35] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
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
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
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
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5226 := (m.poolC true [14, 22, 35] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5357 := (m.poolC true [19, 26, 41] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5479 := (m.poolC true [21, 35, 61] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5578 := (m.poolC true [22, 47, 59] [] 0 0 (by decide))
  have Z5579 := (m.poolC true [22, 47, 61] [] 0 0 (by decide))
  have Z5580 := (m.poolC true [22, 47, 62] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5699 := (m.poolC true [26, 47, 59] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5737 := (m.poolC true [28, 38, 62] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5795 := (m.poolC true [35, 37, 62] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6001 := (m.poolC false [3, 33] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6117 := (m.poolC false [6, 20] [40] 0 0 (by decide))
  have Z6121 := (m.poolC false [6, 23] [40] 0 0 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6200 := (m.poolC false [9, 29] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6576 := (m.poolC false [29, 33] [46] 0 1 (by decide))
  have Z6577 := (m.poolC false [29, 39] [40] 0 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6581 := (m.poolC false [29, 51] [40] 0 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6585 := (m.poolC false [29, 53] [40] 0 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6587 := (m.poolC false [29, 53] [46] 0 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6599 := (m.poolC false [29, 63] [46] 0 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 18, 57] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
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
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 27, 33] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 18, 63] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7409 := (m.poolC false [17, 18, 57] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7494 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [18, 27, 33] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [18, 30, 33] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7548 := (m.poolC false [18, 33, 53] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7793 := (m.poolC false [29, 53, 63] [] 0 0 (by decide))
  have Z7794 := (m.poolC false [29, 54, 57] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [30, 33, 63] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7828 := (m.poolC false [33, 53, 57] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h48 h70 h78 h88 h90 h94 h120 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u26 := (R u90 Z1307 90)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u56 := (R u120 Z2840 120)
  have good : Claims4 f s35623 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3104,(R Z7138 u94 94),(R u1 Z3 1)⟩,⟨Z983,(R Z4039 u8 8),Z983,Z983⟩,⟨Z1581,Z4956,Z1581,Z1581⟩,⟨(R u107 Z2276 107),(R Z5720 u48 48),(R u107 Z2276 107),(R u107 Z2276 107)⟩⟩,⟨⟨Z175,Z3325,(R Z7513 u94 94),Z175⟩,⟨Z1097,(R Z4494 u48 48),Z1097,Z1097⟩,⟨(R (R (R Z1677 u80 80) u88 88) u94 94),Z5207,(R (R (R Z1677 u80 80) u88 88) u94 94),(R (R (R Z1677 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2515 113),(R Z6042 u70 70),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R (R (R Z403 u70 70) u80 80) u88 88),Z3551,(R Z7666 u88 88),(R (R (R Z403 u70 70) u80 80) u88 88)⟩,⟨Z1212,(R (R Z4746 u8 8) u48 48),Z1212,Z1212⟩,⟨(R u45 Z1898 45),Z5329,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2681,Z6800,Z2681,Z2681⟩⟩,⟨⟨(R u109 Z659 109),Z3767,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1422,(R Z4850 u8 8),Z1422,Z1422⟩,⟨Z2088,Z5472,Z2088,Z2088⟩,⟨Z2893,(R Z6940 u70 70),Z2893,Z2893⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3174,(R Z7261 u94 94),(R u65 Z28 65)⟩,⟨Z1000,(R Z4116 u126 126),Z1000,Z1000⟩,⟨Z1603,Z4996,Z1603,Z1603⟩,⟨(R u109 Z2316 109),(R Z5763 u48 48),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z193,Z3378,Z7542,Z193⟩,⟨Z1113,(R Z4572 u48 48),Z1113,Z1113⟩,⟨Z1781,Z5229,Z1781,Z1781⟩,⟨(R u49 Z2531 49),(R Z6314 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u90 (R u78 Z491 78) 90),Z3596,(R Z7734 u94 94),(R u90 (R u78 Z491 78) 90)⟩,⟨(R u90 Z1284 90),(R (R Z4782 u8 8) u126 126),(R u90 Z1284 90),(R u90 Z1284 90)⟩,⟨Z1964,Z5374,Z1964,Z1964⟩,⟨(R Z2755 u56 56),(R Z6824 u88 88),(R Z2755 u56 56),(R Z2755 u56 56)⟩⟩,⟨⟨Z767,Z3818,Z767,Z767⟩,⟨Z1449,(R Z4868 u8 8),Z1449,Z1449⟩,⟨Z2176,(R Z5502 u48 48),Z2176,Z2176⟩,⟨(R Z2972 u26 26),(R Z6964 u70 70),(R Z2972 u26 26),(R Z2972 u26 26)⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3244,(R (R Z7425 u88 88) u94 94),(R u65 Z63 65)⟩,⟨Z1029,(R Z4246 u126 126),Z1029,Z1029⟩,⟨Z1619,Z5018,Z1619,Z1619⟩,⟨(R u109 (R u78 Z2359 78) 109),Z5787,(R u109 (R u78 Z2359 78) 109),(R u109 (R u78 Z2359 78) 109)⟩⟩,⟨⟨Z315,Z3462,Z7596,Z315⟩,⟨Z1154,Z4640,Z1154,Z1154⟩,⟨Z1841,Z5268,Z1841,Z1841⟩,⟨(R u49 Z2587 49),(R Z6587 u94 94),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z533,Z3652,(R Z7774 u94 94),Z533⟩,⟨(R (R u90 Z1355 90) u94 94),(R Z4801 u8 8),(R (R u90 Z1355 90) u94 94),(R (R u90 Z1355 90) u94 94)⟩,⟨Z1996,(R Z5415 u126 126),Z1996,Z1996⟩,⟨(R Z2809 u56 56),(R Z6854 u94 94),(R Z2809 u56 56),(R Z2809 u56 56)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z3868,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1471,(R (R Z4887 u8 8) u126 126),Z1471,Z1471⟩,⟨(R u43 Z2216 43),(R Z5567 u48 48),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3041 107),(R (R Z6983 u70 70) u94 94),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3296,Z7463,(R u65 Z118 65)⟩,⟨Z1067,(R Z4350 u48 48),Z1067,Z1067⟩,⟨(R u16 Z1637 16),(R Z5040 u126 126),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u49 Z2490 49),(R Z5835 u126 126),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z340,Z3503,(R Z7647 u88 88),Z340⟩,⟨Z1187,(R (R Z4703 u48 48) u126 126),Z1187,Z1187⟩,⟨Z1875,Z5297,Z1875,Z1875⟩,⟨(R Z2651 u56 56),(R Z6739 u94 94),(R Z2651 u56 56),(R Z2651 u56 56)⟩⟩,⟨⟨Z593,Z3708,(R Z7794 u94 94),Z593⟩,⟨Z1393,(R Z4820 u8 8),Z1393,Z1393⟩,⟨Z2047,(R Z5449 u48 48),Z2047,Z2047⟩,⟨Z2839,Z6880,Z2839,Z2839⟩⟩,⟨⟨Z941,(R Z3976 u8 8),Z941,Z941⟩,⟨Z1523,Z4928,Z1523,Z1523⟩,⟨(R u107 Z2240 107),Z5686,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨Z3076,(R Z7018 u70 70),Z3076,Z3076⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),(R u45 Z3119 45),(R Z7142 u94 94),(R u1 Z11 1)⟩,⟨Z988,(R Z4047 u8 8),Z988,Z988⟩,⟨Z1585,Z4960,Z1585,Z1585⟩,⟨(R u45 Z2297 45),(R Z5738 u48 48),(R u45 Z2297 45),(R u45 Z2297 45)⟩⟩,⟨⟨Z179,Z3337,Z7526,Z179⟩,⟨Z1101,(R Z4534 u48 48),Z1101,Z1101⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5213,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R (R Z6066 u70 70) u94 94),(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3559,(R Z7671 u88 88),(R u1 Z414 1)⟩,⟨(R (R Z1225 u8 8) u56 56),(R Z4768 u8 8),(R (R Z1225 u8 8) u56 56),(R (R Z1225 u8 8) u56 56)⟩,⟨(R u109 Z1925 109),Z5339,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u113 Z2708 113),Z6805,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),Z3774,(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z718 u70 70) 78) u80 80) u94 94)⟩,⟨Z1432,(R (R Z4854 u8 8) u48 48),Z1432,Z1432⟩,⟨(R u120 Z2092 120),(R Z5479 u126 126),(R u120 Z2092 120),(R u120 Z2092 120)⟩,⟨(R u113 Z2924 113),(R Z6945 u70 70),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3181,Z7401,(R u65 Z34 65)⟩,⟨Z1005,Z4208,Z1005,Z1005⟩,⟨Z1607,Z5002,Z1607,Z1607⟩,⟨(R u109 Z2323 109),(R Z5769 u48 48),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R u1 Z206 1),Z3388,Z7561,(R u1 Z206 1)⟩,⟨(R (R (R Z1142 u70 70) u88 88) u94 94),(R Z4584 u126 126),(R (R (R Z1142 u70 70) u88 88) u94 94),(R (R (R Z1142 u70 70) u88 88) u94 94)⟩,⟨(R u43 Z1792 43),Z5248,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2551 113),(R (R Z6458 u88 88) u94 94),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u78 Z498 78),Z3602,(R Z7738 u94 94),(R u78 Z498 78)⟩,⟨Z1306,(R Z4787 u8 8),Z1306,Z1306⟩,⟨Z1972,Z5379,Z1972,Z1972⟩,⟨(R u120 Z2763 120),(R Z6830 u94 94),(R u120 Z2763 120),(R u120 Z2763 120)⟩⟩,⟨⟨(R Z775 u80 80),Z3842,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨(R u90 Z1453 90),(R Z4873 u8 8),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2196,Z5521,Z2196,Z2196⟩,⟨(R u90 Z2988 90),(R Z6969 u70 70),(R u90 Z2988 90),(R u90 Z2988 90)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3255,(R Z7429 u88 88),(R u65 Z70 65)⟩,⟨(R Z1036 u88 88),Z4268,(R Z1036 u88 88),(R Z1036 u88 88)⟩,⟨Z1623,(R Z5024 u48 48),Z1623,Z1623⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z5802 u48 48),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨(R Z323 u8 8),Z3467,(R Z7601 u94 94),(R Z323 u8 8)⟩,⟨Z1158,(R Z4654 u48 48),Z1158,Z1158⟩,⟨Z1849,(R Z5272 u48 48),Z1849,Z1849⟩,⟨(R u113 Z2603 113),(R Z6596 u94 94),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 Z548 107),Z3658,(R Z7778 u94 94),(R u107 Z548 107)⟩,⟨Z1360,(R Z4805 u8 8),Z1360,Z1360⟩,⟨Z2012,Z5420,Z2012,Z2012⟩,⟨(R u120 Z2815 120),Z6858,(R u120 Z2815 120),(R u120 Z2815 120)⟩⟩,⟨⟨Z906,Z3876,Z906,Z906⟩,⟨Z1490,(R (R Z4892 u8 8) u126 126),Z1490,Z1490⟩,⟨(R u43 Z2225 43),(R Z5580 u48 48),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z3047,(R Z6997 u70 70),Z3047,Z3047⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3300,Z7488,(R u65 Z128 65)⟩,⟨Z1076,(R Z4364 u126 126),Z1076,Z1076⟩,⟨(R u16 Z1641 16),Z5046,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2495 49),(R (R Z5845 u48 48) u126 126),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z345,Z3517,(R (R Z7652 u88 88) u94 94),Z345⟩,⟨Z1191,(R Z4732 u126 126),Z1191,Z1191⟩,⟨Z1879,Z5302,Z1879,Z1879⟩,⟨(R u120 Z2660 120),Z6758,(R u120 Z2660 120),(R u120 Z2660 120)⟩⟩,⟨⟨(R Z613 u80 80),Z3715,Z7798,(R Z613 u80 80)⟩,⟨Z1404,(R Z4825 u8 8),Z1404,Z1404⟩,⟨(R (R Z2072 u8 8) u56 56),Z5454,(R (R Z2072 u8 8) u56 56),(R (R Z2072 u8 8) u56 56)⟩,⟨(R u120 Z2871 120),(R (R Z6892 u70 70) u94 94),(R u120 Z2871 120),(R u120 Z2871 120)⟩⟩,⟨⟨Z959,(R Z3991 u8 8),Z959,Z959⟩,⟨(R Z1541 u26 26),(R Z4935 u126 126),(R Z1541 u26 26),(R Z1541 u26 26)⟩,⟨(R u43 Z2245 43),(R Z5701 u48 48),(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨Z3085,(R Z7033 u70 70),Z3085,Z3085⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u109 Z3147 109),(R Z7193 u94 94),(R u65 Z19 65)⟩,⟨Z992,Z4084,Z992,Z992⟩,⟨Z1589,Z4965,Z1589,Z1589⟩,⟨(R u45 Z2307 45),Z5751,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z185,Z3352,(R Z7533 u94 94),Z185⟩,⟨Z1105,Z4557,Z1105,Z1105⟩,⟨Z1754,Z5219,Z1754,Z1754⟩,⟨(R u49 Z2523 49),(R Z6124 u88 88),(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z455,Z3575,(R Z7680 u88 88),Z455⟩,⟨Z1266,(R Z4773 u8 8),Z1266,Z1266⟩,⟨Z1943,(R Z5358 u48 48),Z1943,Z1943⟩,⟨(R u113 Z2725 113),Z6812,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R u78 (R Z722 u70 70) 78) u94 94),Z3799,(R (R u78 (R Z722 u70 70) 78) u94 94),(R (R u78 (R Z722 u70 70) 78) u94 94)⟩,⟨(R u90 Z1440 90),(R Z4859 u8 8),(R u90 Z1440 90),(R u90 Z1440 90)⟩,⟨Z2097,(R Z5486 u126 126),Z2097,Z2097⟩,⟨Z2946,(R Z6955 u70 70),Z2946,Z2946⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3211,Z7409,(R u1 Z38 1)⟩,⟨Z1009,Z4228,Z1009,Z1009⟩,⟨Z1611,(R Z5007 u48 48),Z1611,Z1611⟩,⟨(R u109 Z2327 109),(R Z5774 u48 48),(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R Z244 u70 70),Z3427,(R Z7571 u88 88),(R Z244 u70 70)⟩,⟨(R (R Z1146 u70 70) u94 94),(R Z4602 u48 48),(R (R Z1146 u70 70) u94 94),(R (R Z1146 u70 70) u94 94)⟩,⟨(R u107 Z1818 107),Z5258,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2555 113),(R Z6574 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u90 (R u78 Z502 78) 90),Z3619,Z7750,(R u90 (R u78 Z502 78) 90)⟩,⟨(R u90 Z1341 90),(R Z4791 u8 8),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z1983,Z5394,Z1983,Z1983⟩,⟨(R u120 Z2776 120),Z6842,(R u120 Z2776 120),(R u120 Z2776 120)⟩⟩,⟨⟨(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),Z3858,(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z801 u8 8) u14 14) 16) u48 48)⟩,⟨Z1457,(R Z4877 u8 8),Z1457,Z1457⟩,⟨Z2202,(R Z5537 u48 48),Z2202,Z2202⟩,⟨(R u43 Z3009 43),(R (R (R Z6973 u70 70) u88 88) u94 94),(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u1 Z90 1),Z3262,Z7448,(R u1 Z90 1)⟩,⟨(R Z1041 u88 88),(R Z4296 u48 48),(R Z1041 u88 88),(R Z1041 u88 88)⟩,⟨Z1627,Z5030,Z1627,Z1627⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5814 u126 126),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨Z329,Z3488,Z7612,Z329⟩,⟨Z1164,Z4672,Z1164,Z1164⟩,⟨Z1858,(R Z5283 u126 126),Z1858,Z1858⟩,⟨(R u113 Z2616 113),(R Z6600 u94 94),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u107 Z557 107),Z3680,(R Z7783 u94 94),(R u107 Z557 107)⟩,⟨Z1371,(R Z4810 u8 8),Z1371,Z1371⟩,⟨Z2021,Z5424,Z2021,Z2021⟩,⟨(R u120 Z2819 120),Z6868,(R u120 Z2819 120),(R u120 Z2819 120)⟩⟩,⟨⟨Z922,Z3881,Z922,Z922⟩,⟨Z1509,(R (R Z4897 u8 8) u48 48),Z1509,Z1509⟩,⟨(R u107 Z2229 107),Z5662,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3063,(R (R Z7003 u70 70) u94 94),Z3063,Z3063⟩⟩⟩,⟨⟨⟨Z161,(R u120 Z3310 120),(R (R Z7503 u88 88) u94 94),Z161⟩,⟨Z1088,(R Z4402 u48 48),Z1088,Z1088⟩,⟨(R u16 Z1645 16),(R Z5054 u126 126),(R u16 Z1645 16),(R u16 Z1645 16)⟩,⟨(R u113 Z2506 113),(R (R Z5866 u48 48) u126 126),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z349,Z3525,(R (R Z7656 u88 88) u94 94),Z349⟩,⟨(R Z1195 u88 88),(R Z4737 u8 8),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1884,(R Z5310 u126 126),Z1884,Z1884⟩,⟨(R u120 Z2666 120),Z6787,(R u120 Z2666 120),(R u120 Z2666 120)⟩⟩,⟨⟨(R Z617 u80 80),Z3722,Z7808,(R Z617 u80 80)⟩,⟨Z1410,(R Z4841 u8 8),Z1410,Z1410⟩,⟨Z2080,(R Z5462 u126 126),Z2080,Z2080⟩,⟨(R u120 Z2878 120),(R Z6904 u70 70),(R u120 Z2878 120),(R u120 Z2878 120)⟩⟩,⟨⟨Z969,(R Z4016 u8 8),Z969,Z969⟩,⟨Z1573,Z4942,Z1573,Z1573⟩,⟨(R u43 Z2252 43),Z5708,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨Z3094,Z7091,Z3094,Z3094⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3162,(R (R Z7229 u88 88) u94 94),(R u65 Z24 65)⟩,⟨Z996,(R Z4102 u48 48),Z996,Z996⟩,⟨Z1599,Z4976,Z1599,Z1599⟩,⟨(R u45 Z2312 45),(R Z5759 u126 126),(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z189,Z3372,(R Z7537 u94 94),Z189⟩,⟨Z1109,Z4568,Z1109,Z1109⟩,⟨Z1775,Z5224,Z1775,Z1775⟩,⟨(R u49 Z2527 49),(R Z6198 u94 94),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R (R Z480 u14 14) u26 26),Z3587,(R Z7687 u88 88),(R (R Z480 u14 14) u26 26)⟩,⟨(R Z1278 u26 26),(R Z4777 u8 8),(R Z1278 u26 26),(R Z1278 u26 26)⟩,⟨Z1955,(R Z5368 u48 48),Z1955,Z1955⟩,⟨Z2742,(R (R Z6820 u88 88) u94 94),Z2742,Z2742⟩⟩,⟨⟨(R u16 Z729 16),Z3813,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1444,(R (R Z4863 u8 8) u48 48),Z1444,Z1444⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5496,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2960,(R (R Z6959 u70 70) u88 88),Z2960,Z2960⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3235,Z7418,(R u1 Z42 1)⟩,⟨Z1019,(R Z4234 u48 48),Z1019,Z1019⟩,⟨Z1615,Z5012,Z1615,Z1615⟩,⟨(R u45 Z2335 45),(R Z5780 u48 48),(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3436,(R Z7575 u88 88),(R (R Z271 u8 8) u14 14)⟩,⟨Z1150,Z4620,Z1150,Z1150⟩,⟨(R u107 Z1830 107),(R Z5263 u48 48),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨Z2575,(R Z6581 u94 94),Z2575,Z2575⟩⟩,⟨⟨Z512,Z3639,(R Z7769 u94 94),Z512⟩,⟨(R u90 Z1348 90),(R Z4796 u8 8),(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨(R Z1992 u70 70),(R Z5403 u48 48),(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2803,(R Z6850 u94 94),Z2803,Z2803⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z3862,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1466,(R Z4882 u8 8),Z1466,Z1466⟩,⟨Z2206,Z5550,Z2206,Z2206⟩,⟨(R u107 Z3031 107),(R (R Z6978 u70 70) u88 88),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩⟩,⟨⟨⟨Z113,Z3268,(R Z7456 u94 94),Z113⟩,⟨Z1057,Z4328,Z1057,Z1057⟩,⟨(R u16 Z1631 16),Z5035,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R Z2483 u80 80),Z5827,(R Z2483 u80 80),(R Z2483 u80 80)⟩⟩,⟨⟨Z333,Z3496,(R (R Z7634 u88 88) u94 94),Z333⟩,⟨Z1169,(R Z4699 u48 48),Z1169,Z1169⟩,⟨Z1866,Z5289,Z1866,Z1866⟩,⟨Z2637,(R Z6721 u70 70),Z2637,Z2637⟩⟩,⟨⟨(R u16 Z576 16),Z3686,(R Z7790 u94 94),(R u16 Z576 16)⟩,⟨Z1385,(R Z4815 u8 8),Z1385,Z1385⟩,⟨Z2032,(R Z5429 u126 126),Z2032,Z2032⟩,⟨(R u120 Z2823 120),Z6872,(R u120 Z2823 120),(R u120 Z2823 120)⟩⟩,⟨⟨(R u90 Z927 90),Z3885,(R u90 Z927 90),(R u90 Z927 90)⟩,⟨(R Z1516 u94 94),Z4922,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u107 Z2236 107),Z5669,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨Z3072,(R (R Z7007 u70 70) u94 94),Z3072,Z3072⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3320,(R Z7508 u88 88),(R Z167 u8 8)⟩,⟨Z1093,(R Z4416 u126 126),Z1093,Z1093⟩,⟨(R (R Z1673 u88 88) u94 94),Z5199,(R (R Z1673 u88 88) u94 94),(R (R Z1673 u88 88) u94 94)⟩,⟨(R u113 Z2510 113),(R Z5996 u94 94),(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z386,Z3546,(R Z7660 u88 88),Z386⟩,⟨(R Z1199 u88 88),(R Z4742 u8 8),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1888,(R Z5322 u48 48),Z1888,Z1888⟩,⟨(R u120 Z2672 120),(R Z6794 u88 88),(R u120 Z2672 120),(R u120 Z2672 120)⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z3739,Z7828,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1418,(R Z4846 u8 8),Z1418,Z1418⟩,⟨Z2084,Z5467,Z2084,Z2084⟩,⟨(R u120 (R Z2889 u88 88) 120),(R Z6933 u70 70),(R u120 (R Z2889 u88 88) 120),(R u120 (R Z2889 u88 88) 120)⟩⟩,⟨⟨Z979,(R (R Z4029 u8 8) u48 48),Z979,Z979⟩,⟨Z1577,Z4949,Z1577,Z1577⟩,⟨(R u107 Z2272 107),(R Z5712 u48 48),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨Z3100,(R (R Z7109 u88 88) u94 94),Z3100,Z3100⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3105,(R Z7139 u94 94),(R u1 Z4 1)⟩,⟨Z984,(R Z4040 u8 8),Z984,Z984⟩,⟨Z1582,Z4957,Z1582,Z1582⟩,⟨(R u107 Z2277 107),(R Z5727 u48 48),(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨Z176,Z3326,(R Z7522 u94 94),Z176⟩,⟨Z1098,(R Z4496 u48 48),Z1098,Z1098⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5208,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2516 113),(R Z6044 u70 70),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3553,(R Z7667 u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨(R Z1222 u8 8),(R Z4748 u8 8),(R Z1222 u8 8),(R Z1222 u8 8)⟩,⟨(R u45 Z1899 45),(R Z5335 u48 48),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2682 49),Z6801,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u109 Z660 109),Z3769,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1423,(R Z4851 u8 8),Z1423,Z1423⟩,⟨(R u120 Z2089 120),Z5475,(R u120 Z2089 120),(R u120 Z2089 120)⟩,⟨(R u49 Z2902 49),(R Z6941 u70 70),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3176,(R Z7264 u94 94),(R u65 Z30 65)⟩,⟨Z1001,Z4196,Z1001,Z1001⟩,⟨Z1604,(R Z4997 u48 48),Z1604,Z1604⟩,⟨(R u109 Z2317 109),Z5765,(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z194,Z3380,Z7543,Z194⟩,⟨Z1114,Z4580,Z1114,Z1114⟩,⟨Z1782,(R Z5230 u48 48),Z1782,Z1782⟩,⟨(R u49 Z2532 49),(R Z6316 u94 94),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3598,(R Z7735 u94 94),(R u90 Z495 90)⟩,⟨(R u90 Z1286 90),(R Z4783 u8 8),(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z1965,Z5375,Z1965,Z1965⟩,⟨(R Z2756 u56 56),(R Z6825 u88 88),(R Z2756 u56 56),(R Z2756 u56 56)⟩⟩,⟨⟨(R Z772 u80 80),Z3823,(R Z772 u80 80),(R Z772 u80 80)⟩,⟨(R u90 Z1450 90),(R Z4869 u8 8),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨Z2177,(R Z5506 u126 126),Z2177,Z2177⟩,⟨Z2975,(R Z6966 u70 70),Z2975,Z2975⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3246,(R Z7426 u88 88),(R u65 Z64 65)⟩,⟨Z1030,(R Z4248 u126 126),Z1030,Z1030⟩,⟨Z1620,(R Z5019 u126 126),Z1620,Z1620⟩,⟨(R u109 Z2360 109),(R Z5788 u126 126),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z318,Z3463,(R Z7598 u94 94),Z318⟩,⟨Z1155,(R Z4644 u126 126),Z1155,Z1155⟩,⟨Z1843,Z5269,Z1843,Z1843⟩,⟨(R u49 Z2588 49),(R Z6588 u94 94),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 Z542 107),Z3653,(R Z7775 u94 94),(R u107 Z542 107)⟩,⟨(R (R u90 Z1356 90) u94 94),(R Z4802 u8 8),(R (R u90 Z1356 90) u94 94),(R (R u90 Z1356 90) u94 94)⟩,⟨Z2006,Z5416,Z2006,Z2006⟩,⟨(R Z2810 u56 56),(R Z6855 u94 94),(R Z2810 u56 56),(R Z2810 u56 56)⟩⟩,⟨⟨Z883,Z3873,Z883,Z883⟩,⟨Z1477,(R Z4888 u8 8),Z1477,Z1477⟩,⟨(R u43 Z2222 43),(R Z5572 u48 48),(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3042 107),(R (R Z6992 u70 70) u94 94),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3297,Z7464,(R u65 Z125 65)⟩,⟨Z1070,(R Z4351 u48 48),Z1070,Z1070⟩,⟨Z1638,(R Z5042 u48 48),Z1638,Z1638⟩,⟨(R u49 Z2491 49),Z5836,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z341,Z3505,(R Z7648 u88 88),Z341⟩,⟨Z1188,(R (R Z4704 u48 48) u126 126),Z1188,Z1188⟩,⟨Z1876,(R Z5298 u48 48),Z1876,Z1876⟩,⟨(R Z2653 u56 56),Z6742,(R Z2653 u56 56),(R Z2653 u56 56)⟩⟩,⟨⟨Z605,Z3710,(R Z7795 u94 94),Z605⟩,⟨Z1394,(R (R Z4821 u8 8) u48 48),Z1394,Z1394⟩,⟨Z2048,Z5451,Z2048,Z2048⟩,⟨(R u120 Z2867 120),Z6883,(R u120 Z2867 120),(R u120 Z2867 120)⟩⟩,⟨⟨Z945,(R Z3983 u8 8),Z945,Z945⟩,⟨Z1528,Z4929,Z1528,Z1528⟩,⟨(R u107 Z2241 107),(R Z5693 u48 48),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z3077,(R Z7023 u70 70),Z3077,Z3077⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),(R u45 Z3121 45),(R Z7144 u94 94),(R u1 Z12 1)⟩,⟨Z989,(R Z4048 u8 8),Z989,Z989⟩,⟨Z1586,(R Z4961 u48 48),Z1586,Z1586⟩,⟨(R u45 Z2298 45),(R Z5744 u48 48),(R u45 Z2298 45),(R u45 Z2298 45)⟩⟩,⟨⟨Z180,Z3339,Z7527,Z180⟩,⟨Z1102,(R Z4536 u48 48),Z1102,Z1102⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5215,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),(R (R Z6068 u70 70) u94 94),(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z434 65),Z3560,(R Z7673 u88 88),(R u65 Z434 65)⟩,⟨(R (R Z1226 u8 8) u56 56),(R Z4769 u8 8),(R (R Z1226 u8 8) u56 56),(R (R Z1226 u8 8) u56 56)⟩,⟨(R u109 Z1930 109),Z5352,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u113 Z2712 113),(R Z6806 u88 88),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z3793,(R (R u78 (R Z719 u70 70) 78) u80 80),(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1433,(R Z4856 u8 8),Z1433,Z1433⟩,⟨Z2093,Z5480,Z2093,Z2093⟩,⟨(R u113 Z2928 113),(R (R Z6947 u70 70) u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩⟩,⟨⟨⟨Z35,Z3182,(R Z7402 u94 94),Z35⟩,⟨Z1006,Z4212,Z1006,Z1006⟩,⟨Z1608,Z5003,Z1608,Z1608⟩,⟨(R u109 Z2324 109),Z5771,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R u65 Z232 65),Z3412,Z7562,(R u65 Z232 65)⟩,⟨(R (R Z1143 u88 88) u94 94),Z4592,(R (R Z1143 u88 88) u94 94),(R (R Z1143 u88 88) u94 94)⟩,⟨(R u43 Z1793 43),Z5250,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2552 113),(R (R Z6460 u88 88) u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R u90 Z499 90),Z3604,(R Z7740 u94 94),(R u90 Z499 90)⟩,⟨(R u90 Z1335 90),(R Z4788 u8 8),(R u90 Z1335 90),(R u90 Z1335 90)⟩,⟨Z1975,(R Z5385 u48 48),Z1975,Z1975⟩,⟨(R u120 Z2764 120),Z6833,(R u120 Z2764 120),(R u120 Z2764 120)⟩⟩,⟨⟨Z776,Z3845,Z776,Z776⟩,⟨(R u90 Z1454 90),(R (R Z4874 u8 8) u126 126),(R u90 Z1454 90),(R u90 Z1454 90)⟩,⟨Z2198,Z5522,Z2198,Z2198⟩,⟨(R Z2993 u126 126),(R Z6970 u70 70),(R Z2993 u126 126),(R Z2993 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3258,(R Z7430 u88 88),(R u65 Z71 65)⟩,⟨(R Z1037 u88 88),Z4276,(R Z1037 u88 88),(R Z1037 u88 88)⟩,⟨Z1624,Z5026,Z1624,Z1624⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5808 u48 48),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R Z324 u8 8),Z3471,(R Z7602 u94 94),(R Z324 u8 8)⟩,⟨Z1160,(R Z4656 u48 48),Z1160,Z1160⟩,⟨Z1850,Z5276,Z1850,Z1850⟩,⟨(R u113 Z2604 113),(R Z6597 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 Z551 107),Z3671,(R Z7779 u94 94),(R u107 Z551 107)⟩,⟨Z1361,(R Z4806 u8 8),Z1361,Z1361⟩,⟨Z2015,Z5421,Z2015,Z2015⟩,⟨(R u120 Z2816 120),Z6863,(R u120 Z2816 120),(R u120 Z2816 120)⟩⟩,⟨⟨(R Z908 u26 26),Z3878,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨Z1503,(R Z4893 u8 8),Z1503,Z1503⟩,⟨(R u107 Z2226 107),Z5585,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨Z3052,(R Z6999 u70 70),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),(R u120 Z3307 120),(R Z7492 u94 94),(R u65 Z130 65)⟩,⟨Z1077,Z4388,Z1077,Z1077⟩,⟨(R u16 Z1642 16),(R Z5048 u48 48),(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨(R u49 Z2496 49),(R Z5854 u48 48),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z346,Z3519,(R (R Z7653 u88 88) u94 94),Z346⟩,⟨Z1192,(R Z4734 u8 8),Z1192,Z1192⟩,⟨Z1881,(R Z5304 u48 48),Z1881,Z1881⟩,⟨(R u120 Z2661 120),Z6779,(R u120 Z2661 120),(R u120 Z2661 120)⟩⟩,⟨⟨(R Z614 u80 80),Z3716,Z7801,(R Z614 u80 80)⟩,⟨Z1407,(R Z4838 u8 8),Z1407,Z1407⟩,⟨Z2076,Z5456,Z2076,Z2076⟩,⟨(R u120 Z2872 120),(R Z6897 u70 70),(R u120 Z2872 120),(R u120 Z2872 120)⟩⟩,⟨⟨Z960,(R Z4008 u8 8),Z960,Z960⟩,⟨(R (R Z1544 u14 14) u26 26),Z4936,(R (R Z1544 u14 14) u26 26),(R (R Z1544 u14 14) u26 26)⟩,⟨(R u43 Z2246 43),(R Z5705 u126 126),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3087,(R Z7073 u94 94),Z3087,Z3087⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u109 Z3150 109),(R Z7206 u94 94),(R u65 Z20 65)⟩,⟨Z993,Z4096,Z993,Z993⟩,⟨Z1590,Z4971,Z1590,Z1590⟩,⟨(R u45 Z2308 45),Z5753,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z186,Z3353,(R Z7534 u94 94),Z186⟩,⟨Z1106,Z4560,Z1106,Z1106⟩,⟨Z1755,(R Z5220 u126 126),Z1755,Z1755⟩,⟨(R u49 Z2524 49),(R Z6136 u94 94),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z459,Z3578,(R Z7682 u88 88),Z459⟩,⟨Z1267,(R Z4774 u8 8),Z1267,Z1267⟩,⟨Z1946,Z5360,Z1946,Z1946⟩,⟨(R u113 Z2726 113),Z6813,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),Z3800,(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z723 u70 70) 78) u80 80) u94 94)⟩,⟨(R u90 Z1441 90),(R Z4860 u8 8),(R u90 Z1441 90),(R u90 Z1441 90)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5489 u48 48),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2949,(R Z6956 u70 70),Z2949,Z2949⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3216,Z7410,(R u1 Z39 1)⟩,⟨Z1010,Z4230,Z1010,Z1010⟩,⟨Z1612,Z5009,Z1612,Z1612⟩,⟨(R u109 Z2328 109),Z5776,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3432,(R Z7572 u88 88),(R (R Z268 u8 8) u14 14)⟩,⟨(R (R (R Z1147 u70 70) u88 88) u94 94),(R Z4604 u48 48),(R (R (R Z1147 u70 70) u88 88) u94 94),(R (R (R Z1147 u70 70) u88 88) u94 94)⟩,⟨(R u107 Z1819 107),Z5259,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2556 113),(R Z6576 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u78 Z503 78),Z3620,Z7753,(R u78 Z503 78)⟩,⟨(R u90 Z1342 90),(R Z4792 u8 8),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z1986,Z5396,Z1986,Z1986⟩,⟨Z2779,Z6843,Z2779,Z2779⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z3859,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1458,(R (R Z4878 u8 8) u48 48),Z1458,Z1458⟩,⟨Z2203,Z5541,Z2203,Z2203⟩,⟨(R u43 Z3015 43),(R (R Z6975 u70 70) u88 88),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3263,(R Z7453 u94 94),(R u1 Z91 1)⟩,⟨Z1042,(R Z4307 u126 126),Z1042,Z1042⟩,⟨(R u16 Z1628 16),(R Z5031 u48 48),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5818 u48 48),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z330,Z3489,Z7613,Z330⟩,⟨Z1166,(R Z4674 u48 48),Z1166,Z1166⟩,⟨Z1859,Z5284,Z1859,Z1859⟩,⟨(R u113 Z2617 113),Z6620,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u107 Z558 107),Z3682,(R Z7786 u94 94),(R u107 Z558 107)⟩,⟨Z1381,(R (R Z4811 u8 8) u126 126),Z1381,Z1381⟩,⟨Z2022,Z5425,Z2022,Z2022⟩,⟨(R u120 Z2820 120),Z6869,(R u120 Z2820 120),(R u120 Z2820 120)⟩⟩,⟨⟨(R u90 Z923 90),Z3882,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨(R Z1513 u94 94),(R (R Z4901 u8 8) u126 126),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u107 Z2230 107),Z5664,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3065,(R (R Z7004 u70 70) u94 94),Z3065,Z3065⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),(R Z3313 u126 126),(R Z7504 u88 88),(R Z162 u8 8)⟩,⟨Z1089,(R Z4404 u48 48),Z1089,Z1089⟩,⟨Z1647,Z5055,Z1647,Z1647⟩,⟨(R u113 Z2507 113),(R Z5867 u48 48),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z350,Z3539,(R (R Z7657 u88 88) u94 94),Z350⟩,⟨(R Z1196 u88 88),(R Z4739 u8 8),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1885,Z5313,Z1885,Z1885⟩,⟨(R u120 Z2667 120),Z6788,(R u120 Z2667 120),(R u120 Z2667 120)⟩⟩,⟨⟨Z618,Z3733,Z7814,Z618⟩,⟨Z1411,(R Z4842 u8 8),Z1411,Z1411⟩,⟨(R u120 Z2081 120),Z5463,(R u120 Z2081 120),(R u120 Z2081 120)⟩,⟨(R u120 Z2880 120),(R (R Z6905 u70 70) u88 88),(R u120 Z2880 120),(R u120 Z2880 120)⟩⟩,⟨⟨Z970,(R Z4024 u8 8),Z970,Z970⟩,⟨Z1574,Z4944,Z1574,Z1574⟩,⟨(R u107 Z2269 107),Z5709,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨Z3096,Z7092,Z3096,Z3096⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3169,(R Z7230 u88 88),(R u65 Z25 65)⟩,⟨Z997,(R Z4104 u48 48),Z997,Z997⟩,⟨Z1600,(R Z4977 u126 126),Z1600,Z1600⟩,⟨(R u109 Z2313 109),Z5760,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z190,Z3373,(R Z7538 u94 94),Z190⟩,⟨Z1110,(R Z4569 u48 48),Z1110,Z1110⟩,⟨Z1778,Z5225,Z1778,Z1778⟩,⟨(R u49 Z2528 49),(R Z6200 u94 94),(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R (R Z484 u14 14) u26 26),Z3589,(R Z7701 u94 94),(R (R Z484 u14 14) u26 26)⟩,⟨(R Z1279 u26 26),(R Z4778 u8 8),(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z1956,Z5370,Z1956,Z1956⟩,⟨Z2743,(R Z6821 u88 88),Z2743,Z2743⟩⟩,⟨⟨(R u16 Z732 16),Z3814,(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1446,(R Z4865 u8 8),Z1446,Z1446⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5497 u126 126),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2963,(R Z6960 u70 70),Z2963,Z2963⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3236,Z7419,(R u1 Z43 1)⟩,⟨Z1023,(R Z4235 u48 48),Z1023,Z1023⟩,⟨Z1616,Z5013,Z1616,Z1616⟩,⟨(R u45 Z2337 45),(R (R Z5781 u48 48) u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨(R Z272 u14 14),Z3437,(R Z7576 u88 88),(R Z272 u14 14)⟩,⟨Z1151,Z4624,Z1151,Z1151⟩,⟨Z1833,Z5265,Z1833,Z1833⟩,⟨(R u49 Z2576 49),(R Z6582 u94 94),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u43 Z519 43),Z3641,(R Z7770 u94 94),(R u43 Z519 43)⟩,⟨(R u90 Z1349 90),(R (R Z4797 u8 8) u126 126),(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨(R Z1993 u70 70),(R Z5409 u48 48),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨Z2805,(R Z6851 u94 94),Z2805,Z2805⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z3863,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1467,(R Z4883 u8 8),Z1467,Z1467⟩,⟨(R u43 Z2211 43),(R Z5554 u48 48),(R u43 Z2211 43),(R u43 Z2211 43)⟩,⟨(R u107 Z3033 107),(R (R Z6979 u70 70) u88 88),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3271,(R Z7457 u94 94),(R u65 Z115 65)⟩,⟨Z1063,Z4330,Z1063,Z1063⟩,⟨(R u16 Z1633 16),Z5036,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨(R Z2484 u80 80),(R Z5829 u48 48),(R Z2484 u80 80),(R Z2484 u80 80)⟩⟩,⟨⟨Z334,Z3498,(R (R Z7643 u88 88) u94 94),Z334⟩,⟨Z1173,(R Z4700 u48 48),Z1173,Z1173⟩,⟨Z1867,(R Z5290 u126 126),Z1867,Z1867⟩,⟨Z2648,(R (R Z6722 u70 70) u94 94),Z2648,Z2648⟩⟩,⟨⟨(R u16 Z577 16),Z3688,(R Z7791 u94 94),(R u16 Z577 16)⟩,⟨Z1388,(R Z4816 u8 8),Z1388,Z1388⟩,⟨Z2043,Z5430,Z2043,Z2043⟩,⟨Z2828,Z6873,Z2828,Z2828⟩⟩,⟨⟨(R u90 Z929 90),Z3886,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨(R Z1517 u94 94),Z4923,(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u107 Z2237 107),Z5671,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨Z3073,(R (R Z7008 u70 70) u94 94),Z3073,Z3073⟩⟩⟩,⟨⟨⟨Z172,Z3321,(R Z7509 u88 88),Z172⟩,⟨Z1094,Z4420,Z1094,Z1094⟩,⟨(R (R Z1674 u80 80) u94 94),Z5202,(R (R Z1674 u80 80) u94 94),(R (R Z1674 u80 80) u94 94)⟩,⟨(R u113 Z2511 113),Z6001,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R (R (R Z400 u70 70) u80 80) u88 88),Z3547,(R Z7662 u88 88),(R (R (R Z400 u70 70) u80 80) u88 88)⟩,⟨Z1202,(R Z4743 u8 8),Z1202,Z1202⟩,⟨Z1889,Z5324,Z1889,Z1889⟩,⟨(R u120 Z2673 120),Z6795,(R u120 Z2673 120),(R u120 Z2673 120)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z3756,Z7832,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1419,(R (R Z4847 u8 8) u126 126),Z1419,Z1419⟩,⟨(R u120 Z2085 120),(R Z5468 u48 48),(R u120 Z2085 120),(R u120 Z2085 120)⟩,⟨(R u120 (R Z2890 u88 88) 120),(R (R Z6934 u70 70) u88 88),(R u120 (R Z2890 u88 88) 120),(R u120 (R Z2890 u88 88) 120)⟩⟩,⟨⟨Z980,(R (R Z4030 u8 8) u48 48),Z980,Z980⟩,⟨Z1578,Z4952,Z1578,Z1578⟩,⟨(R u107 Z2273 107),Z5714,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨Z3101,(R Z7110 u88 88),Z3101,Z3101⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R u45 Z3108 45),(R Z7140 u94 94),(R u1 Z8 1)⟩,⟨Z985,(R (R Z4043 u8 8) u126 126),Z985,Z985⟩,⟨Z1583,Z4958,Z1583,Z1583⟩,⟨(R u107 Z2278 107),Z5731,(R u107 Z2278 107),(R u107 Z2278 107)⟩⟩,⟨⟨Z177,Z3328,Z7523,Z177⟩,⟨Z1099,Z4516,Z1099,Z1099⟩,⟨(R u49 (R u1 Z1694 1) 49),Z5210,(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z6054 u70 70) u88 88),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R (R (R Z405 u70 70) u80 80) u88 88),Z3555,(R Z7668 u88 88),(R (R (R Z405 u70 70) u80 80) u88 88)⟩,⟨(R Z1223 u56 56),(R (R Z4749 u8 8) u126 126),(R Z1223 u56 56),(R Z1223 u56 56)⟩,⟨(R u109 Z1918 109),Z5337,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2688 49),Z6802,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u109 Z663 109),Z3771,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1430,(R Z4852 u8 8),Z1430,Z1430⟩,⟨Z2090,(R Z5476 u48 48),Z2090,Z2090⟩,⟨(R u49 Z2908 49),(R Z6942 u70 70),(R u49 Z2908 49),(R u49 Z2908 49)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3179,Z7272,(R u65 Z31 65)⟩,⟨Z1002,Z4200,Z1002,Z1002⟩,⟨Z1605,Z4999,Z1605,Z1605⟩,⟨(R u109 Z2320 109),(R Z5766 u126 126),(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨(R u1 Z195 1),Z3382,Z7544,(R u1 Z195 1)⟩,⟨Z1115,(R Z4581 u126 126),Z1115,Z1115⟩,⟨Z1784,Z5234,Z1784,Z1784⟩,⟨(R u113 Z2549 113),(R Z6356 u88 88),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨(R u78 Z496 78),Z3599,(R Z7736 u94 94),(R u78 Z496 78)⟩,⟨(R u90 Z1287 90),(R Z4784 u8 8),(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z1969,Z5376,Z1969,Z1969⟩,⟨(R Z2757 u56 56),(R Z6827 u88 88),(R Z2757 u56 56),(R Z2757 u56 56)⟩⟩,⟨⟨(R Z773 u80 80),Z3825,(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u90 Z1451 90),(R Z4870 u8 8),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2178,Z5507,Z2178,Z2178⟩,⟨(R u90 Z2976 90),(R Z6967 u70 70),(R u90 Z2976 90),(R u90 Z2976 90)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3250,(R Z7427 u88 88),(R u65 Z65 65)⟩,⟨Z1031,Z4252,Z1031,Z1031⟩,⟨Z1621,Z5020,Z1621,Z1621⟩,⟨(R u109 (R u78 Z2362 78) 109),(R Z5791 u48 48),(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩⟩,⟨⟨Z320,Z3464,(R Z7599 u94 94),Z320⟩,⟨Z1156,Z4648,Z1156,Z1156⟩,⟨Z1844,Z5270,Z1844,Z1844⟩,⟨(R u49 Z2591 49),(R Z6592 u94 94),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3654,(R Z7776 u94 94),(R u107 Z545 107)⟩,⟨(R (R u90 Z1358 90) u94 94),(R Z4803 u8 8),(R (R u90 Z1358 90) u94 94),(R (R u90 Z1358 90) u94 94)⟩,⟨Z2008,(R Z5417 u126 126),Z2008,Z2008⟩,⟨(R Z2811 u56 56),Z6856,(R Z2811 u56 56),(R Z2811 u56 56)⟩⟩,⟨⟨(R Z904 u26 26),Z3874,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨Z1483,(R (R Z4889 u8 8) u48 48),Z1483,Z1483⟩,⟨(R u43 Z2223 43),(R Z5578 u48 48),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3044 107),(R Z6994 u70 70),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u120 Z3298 120),Z7467,(R u65 Z126 65)⟩,⟨Z1071,(R Z4352 u48 48),Z1071,Z1071⟩,⟨(R u16 Z1639 16),Z5044,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨(R u49 Z2492 49),(R Z5837 u126 126),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z343,Z3506,(R Z7650 u88 88),Z343⟩,⟨Z1189,(R Z4706 u48 48),Z1189,Z1189⟩,⟨Z1877,Z5300,Z1877,Z1877⟩,⟨(R Z2654 u56 56),Z6747,(R Z2654 u56 56),(R Z2654 u56 56)⟩⟩,⟨⟨Z607,Z3712,(R Z7796 u94 94),Z607⟩,⟨Z1395,(R Z4823 u8 8),Z1395,Z1395⟩,⟨Z2049,(R Z5452 u126 126),Z2049,Z2049⟩,⟨(R u120 Z2868 120),(R Z6887 u70 70),(R u120 Z2868 120),(R u120 Z2868 120)⟩⟩,⟨⟨Z957,(R Z3984 u8 8),Z957,Z957⟩,⟨Z1534,Z4931,Z1534,Z1534⟩,⟨Z2242,(R Z5699 u48 48),Z2242,Z2242⟩,⟨Z3078,(R Z7027 u70 70),Z3078,Z3078⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u109 Z3143 109),Z7151,(R u1 Z14 1)⟩,⟨Z990,Z4056,Z990,Z990⟩,⟨Z1587,Z4963,Z1587,Z1587⟩,⟨(R u45 Z2300 45),(R (R Z5745 u48 48) u126 126),(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨Z181,Z3340,Z7529,Z181⟩,⟨Z1103,Z4544,Z1103,Z1103⟩,⟨Z1731,Z5216,Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z6117,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3572,(R Z7674 u88 88),(R u65 Z437 65)⟩,⟨(R (R Z1227 u8 8) u56 56),(R Z4770 u8 8),(R (R Z1227 u8 8) u56 56),(R (R Z1227 u8 8) u56 56)⟩,⟨(R u109 Z1931 109),Z5353,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u113 Z2714 113),(R Z6809 u94 94),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u94 94),Z3794,(R (R (R u78 Z720 78) u80 80) u94 94),(R (R (R u78 Z720 78) u80 80) u94 94)⟩,⟨(R Z1434 u26 26),(R (R Z4857 u8 8) u126 126),(R Z1434 u26 26),(R Z1434 u26 26)⟩,⟨(R u120 Z2094 120),Z5482,(R u120 Z2094 120),(R u120 Z2094 120)⟩,⟨(R u113 Z2934 113),(R Z6949 u70 70),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3183,Z7403,(R u1 Z36 1)⟩,⟨Z1007,Z4216,Z1007,Z1007⟩,⟨Z1609,Z5004,Z1609,Z1609⟩,⟨(R u109 Z2325 109),(R Z5772 u126 126),(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R u65 Z237 65),Z3415,(R Z7567 u88 88),(R u65 Z237 65)⟩,⟨(R (R Z1144 u70 70) u88 88),Z4596,(R (R Z1144 u70 70) u88 88),(R (R Z1144 u70 70) u88 88)⟩,⟨Z1807,(R Z5253 u48 48),Z1807,Z1807⟩,⟨(R u113 Z2553 113),(R Z6464 u88 88),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z500,Z3613,Z7744,Z500⟩,⟨(R u90 Z1336 90),(R Z4789 u8 8),(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z1980,Z5387,Z1980,Z1980⟩,⟨(R u120 Z2772 120),(R Z6839 u94 94),(R u120 Z2772 120),(R u120 Z2772 120)⟩⟩,⟨⟨(R u16 Z783 16),Z3848,(R u16 Z783 16),(R u16 Z783 16)⟩,⟨(R u90 Z1455 90),(R Z4875 u8 8),(R u90 Z1455 90),(R u90 Z1455 90)⟩,⟨Z2200,(R Z5527 u48 48),Z2200,Z2200⟩,⟨Z2999,(R (R Z6971 u70 70) u88 88),Z2999,Z2999⟩⟩⟩,⟨⟨⟨Z88,Z3260,(R Z7432 u88 88),Z88⟩,⟨(R Z1038 u88 88),Z4288,(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1625,(R Z5027 u126 126),Z1625,Z1625⟩,⟨(R u45 (R u43 Z2395 43) 45),(R (R Z5809 u48 48) u126 126),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R Z325 u8 8),Z3472,(R Z7603 u94 94),(R Z325 u8 8)⟩,⟨Z1161,Z4664,Z1161,Z1161⟩,⟨Z1853,(R Z5280 u48 48),Z1853,Z1853⟩,⟨(R u113 Z2605 113),(R Z6598 u94 94),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u107 Z554 107),Z3672,(R Z7781 u94 94),(R u107 Z554 107)⟩,⟨Z1362,(R Z4807 u8 8),Z1362,Z1362⟩,⟨Z2017,Z5422,Z2017,Z2017⟩,⟨(R u120 Z2817 120),Z6864,(R u120 Z2817 120),(R u120 Z2817 120)⟩⟩,⟨⟨(R u90 Z920 90),Z3879,(R u90 Z920 90),(R u90 Z920 90)⟩,⟨Z1506,(R (R Z4895 u8 8) u48 48),Z1506,Z1506⟩,⟨(R u107 Z2227 107),Z5653,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3053,(R (R Z7001 u70 70) u94 94),Z3053,Z3053⟩⟩⟩,⟨⟨⟨Z139,(R u120 Z3308 120),Z7494,Z139⟩,⟨Z1082,Z4392,Z1082,Z1082⟩,⟨Z1643,(R (R Z5049 u48 48) u126 126),Z1643,Z1643⟩,⟨(R u49 Z2499 49),(R (R Z5855 u48 48) u126 126),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z347,Z3521,(R (R Z7654 u88 88) u94 94),Z347⟩,⟨Z1193,(R Z4735 u8 8),Z1193,Z1193⟩,⟨Z1882,(R (R Z5305 u48 48) u126 126),Z1882,Z1882⟩,⟨Z2663,(R Z6781 u88 88),Z2663,Z2663⟩⟩,⟨⟨Z615,Z3719,Z7802,Z615⟩,⟨Z1408,(R Z4839 u8 8),Z1408,Z1408⟩,⟨Z2077,(R Z5459 u48 48),Z2077,Z2077⟩,⟨(R u120 Z2874 120),(R Z6898 u70 70),(R u120 Z2874 120),(R u120 Z2874 120)⟩⟩,⟨⟨Z967,(R Z4011 u8 8),Z967,Z967⟩,⟨(R (R Z1545 u14 14) u26 26),Z4937,(R (R Z1545 u14 14) u26 26),(R (R Z1545 u14 14) u26 26)⟩,⟨(R u43 Z2250 43),Z5706,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨Z3092,Z7081,Z3092,Z3092⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u109 Z3151 109),(R Z7215 u88 88),(R u65 Z21 65)⟩,⟨Z994,Z4098,Z994,Z994⟩,⟨Z1591,Z4973,Z1591,Z1591⟩,⟨(R u45 Z2310 45),(R Z5756 u48 48),(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z187,Z3357,(R Z7535 u94 94),Z187⟩,⟨Z1107,Z4564,Z1107,Z1107⟩,⟨Z1756,Z5221,Z1756,Z1756⟩,⟨(R u49 Z2525 49),Z6140,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z463,Z3579,(R Z7683 u88 88),Z463⟩,⟨(R Z1275 u26 26),(R Z4775 u8 8),(R Z1275 u26 26),(R Z1275 u26 26)⟩,⟨Z1949,Z5362,Z1949,Z1949⟩,⟨Z2731,(R Z6818 u88 88),Z2731,Z2731⟩⟩,⟨⟨Z724,Z3810,Z724,Z724⟩,⟨(R u90 Z1442 90),(R Z4861 u8 8),(R u90 Z1442 90),(R u90 Z1442 90)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z5492 u126 126),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2952,(R Z6957 u70 70),Z2952,Z2952⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3232,(R Z7411 u88 88),(R u1 Z40 1)⟩,⟨Z1017,Z4232,Z1017,Z1017⟩,⟨Z1613,(R Z5010 u126 126),Z1613,Z1613⟩,⟨Z2329,(R Z5777 u126 126),Z2329,Z2329⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3433,(R Z7573 u88 88),(R (R Z269 u8 8) u14 14)⟩,⟨Z1148,Z4612,Z1148,Z1148⟩,⟨(R u107 Z1827 107),Z5260,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2557 113),(R Z6577 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u90 (R u78 Z504 78) 90),Z3633,Z7755,(R u90 (R u78 Z504 78) 90)⟩,⟨(R u90 Z1343 90),(R Z4793 u8 8),(R u90 Z1343 90),(R u90 Z1343 90)⟩,⟨Z1990,(R Z5398 u48 48),Z1990,Z1990⟩,⟨(R Z2785 u126 126),Z6844,(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z3860,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1459,(R Z4880 u8 8),Z1459,Z1459⟩,⟨Z2204,Z5543,Z2204,Z2204⟩,⟨(R u43 Z3018 43),(R (R Z6976 u70 70) u88 88),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3264,(R Z7454 u94 94),(R u1 Z100 1)⟩,⟨Z1044,Z4310,Z1044,Z1044⟩,⟨Z1629,Z5033,Z1629,Z1629⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5823 u48 48),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z331,Z3491,Z7618,Z331⟩,⟨Z1167,(R Z4676 u48 48),Z1167,Z1167⟩,⟨Z1862,Z5286,Z1862,Z1862⟩,⟨Z2626,Z6625,Z2626,Z2626⟩⟩,⟨⟨Z565,Z3683,(R Z7787 u94 94),Z565⟩,⟨Z1382,(R Z4812 u8 8),Z1382,Z1382⟩,⟨Z2026,(R Z5426 u48 48),Z2026,Z2026⟩,⟨(R u120 Z2821 120),Z6870,(R u120 Z2821 120),(R u120 Z2821 120)⟩⟩,⟨⟨(R u90 Z924 90),Z3883,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨(R Z1514 u94 94),(R Z4902 u8 8),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u107 Z2233 107),Z5666,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3067,(R (R Z7005 u70 70) u94 94),Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3318,(R Z7505 u88 88),(R Z164 u8 8)⟩,⟨Z1090,Z4412,Z1090,Z1090⟩,⟨Z1658,(R Z5056 u126 126),Z1658,Z1658⟩,⟨(R u113 Z2508 113),(R (R Z5868 u48 48) u126 126),(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z351,Z3542,(R (R Z7658 u88 88) u94 94),Z351⟩,⟨(R Z1197 u88 88),(R Z4740 u8 8),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1886,Z5317,Z1886,Z1886⟩,⟨Z2669,Z6792,Z2669,Z2669⟩⟩,⟨⟨(R u45 Z634 45),Z3735,Z7816,(R u45 Z634 45)⟩,⟨Z1412,(R Z4843 u8 8),Z1412,Z1412⟩,⟨Z2082,Z5464,Z2082,Z2082⟩,⟨(R u120 Z2883 120),(R (R Z6908 u70 70) u94 94),(R u120 Z2883 120),(R u120 Z2883 120)⟩⟩,⟨⟨Z971,(R Z4026 u8 8),Z971,Z971⟩,⟨Z1575,Z4946,Z1575,Z1575⟩,⟨(R u107 Z2270 107),Z5710,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3098,Z7094,Z3098,Z3098⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3171,(R Z7234 u88 88),(R u65 Z26 65)⟩,⟨Z998,Z4112,Z998,Z998⟩,⟨Z1601,Z4991,Z1601,Z1601⟩,⟨(R u109 Z2314 109),Z5761,(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z191,Z3375,Z7539,Z191⟩,⟨Z1111,(R Z4570 u48 48),Z1111,Z1111⟩,⟨Z1779,Z5226,Z1779,Z1779⟩,⟨(R u49 Z2529 49),(R Z6302 u88 88),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u78 Z486 78),Z3591,(R Z7704 u94 94),(R u78 Z486 78)⟩,⟨(R u90 Z1281 90),(R (R Z4779 u8 8) u48 48),(R u90 Z1281 90),(R u90 Z1281 90)⟩,⟨Z1959,Z5372,Z1959,Z1959⟩,⟨Z2751,(R Z6822 u88 88),Z2751,Z2751⟩⟩,⟨⟨Z750,Z3816,Z750,Z750⟩,⟨Z1447,(R (R Z4866 u8 8) u126 126),Z1447,Z1447⟩,⟨Z2155,(R Z5500 u48 48),Z2155,Z2155⟩,⟨(R Z2968 u26 26),(R Z6961 u70 70),(R Z2968 u26 26),(R Z2968 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3237,Z7422,(R u1 Z44 1)⟩,⟨Z1024,(R Z4236 u48 48),Z1024,Z1024⟩,⟨Z1617,Z5015,Z1617,Z1617⟩,⟨(R u109 Z2356 109),(R Z5782 u48 48),(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3439,(R Z7577 u88 88),(R (R Z273 u8 8) u14 14)⟩,⟨Z1152,(R Z4630 u48 48),Z1152,Z1152⟩,⟨Z1837,(R Z5266 u126 126),Z1837,Z1837⟩,⟨(R u49 Z2578 49),(R Z6585 u94 94),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u43 Z522 43),Z3644,(R Z7771 u94 94),(R u43 Z522 43)⟩,⟨(R u90 Z1353 90),(R Z4798 u8 8),(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨(R Z1994 u70 70),(R (R Z5410 u48 48) u126 126),(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨Z2806,(R Z6852 u94 94),Z2806,Z2806⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z3864,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1468,(R (R Z4884 u8 8) u48 48),Z1468,Z1468⟩,⟨(R u43 Z2213 43),(R Z5561 u48 48),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u107 Z3035 107),(R (R Z6980 u70 70) u88 88),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3277,(R Z7459 u94 94),(R u65 Z116 65)⟩,⟨Z1064,Z4332,Z1064,Z1064⟩,⟨Z1634,(R Z5037 u48 48),Z1634,Z1634⟩,⟨(R Z2485 u80 80),(R (R Z5830 u48 48) u126 126),(R Z2485 u80 80),(R Z2485 u80 80)⟩⟩,⟨⟨Z335,Z3500,(R Z7644 u88 88),Z335⟩,⟨Z1185,(R (R Z4701 u48 48) u126 126),Z1185,Z1185⟩,⟨Z1870,Z5291,Z1870,Z1870⟩,⟨(R Z2649 u56 56),(R Z6725 u70 70),(R Z2649 u56 56),(R Z2649 u56 56)⟩⟩,⟨⟨(R u16 Z582 16),Z3690,(R Z7792 u94 94),(R u16 Z582 16)⟩,⟨Z1391,(R Z4817 u8 8),Z1391,Z1391⟩,⟨Z2044,Z5444,Z2044,Z2044⟩,⟨Z2831,Z6876,Z2831,Z2831⟩⟩,⟨⟨Z932,(R Z3974 u8 8),Z932,Z932⟩,⟨Z1518,Z4926,Z1518,Z1518⟩,⟨(R u107 Z2238 107),(R Z5675 u48 48),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3074,(R Z7015 u70 70),Z3074,Z3074⟩⟩⟩,⟨⟨⟨Z173,Z3322,(R Z7510 u88 88),Z173⟩,⟨Z1095,Z4484,Z1095,Z1095⟩,⟨(R (R (R Z1675 u80 80) u88 88) u94 94),(R Z5203 u48 48),(R (R (R Z1675 u80 80) u88 88) u94 94),(R (R (R Z1675 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2512 113),Z6006,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3548,(R Z7663 u88 88),(R (R Z401 u70 70) u80 80)⟩,⟨Z1203,(R Z4744 u8 8),Z1203,Z1203⟩,⟨Z1890,(R Z5325 u126 126),Z1890,Z1890⟩,⟨Z2674,Z6796,Z2674,Z2674⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z3763,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨Z1420,(R Z4848 u8 8),Z1420,Z1420⟩,⟨Z2086,Z5470,Z2086,Z2086⟩,⟨(R u120 (R Z2891 u88 88) 120),(R (R Z6937 u70 70) u94 94),(R u120 (R Z2891 u88 88) 120),(R u120 (R Z2891 u88 88) 120)⟩⟩,⟨⟨Z981,(R (R Z4031 u8 8) u48 48),Z981,Z981⟩,⟨Z1579,Z4954,Z1579,Z1579⟩,⟨(R u107 Z2274 107),(R Z5715 u126 126),(R u107 Z2274 107),(R u107 Z2274 107)⟩,⟨Z3102,(R Z7114 u88 88),Z3102,Z3102⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R u45 Z3115 45),(R Z7141 u94 94),(R u1 Z9 1)⟩,⟨Z986,(R (R Z4044 u8 8) u126 126),Z986,Z986⟩,⟨Z1584,Z4959,Z1584,Z1584⟩,⟨Z2294,Z5737,Z2294,Z2294⟩⟩,⟨⟨Z178,Z3335,Z7524,Z178⟩,⟨Z1100,Z4528,Z1100,Z1100⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5211,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R (R Z6056 u70 70) u88 88),(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z406,Z3557,(R Z7669 u88 88),Z406⟩,⟨(R (R Z1224 u8 8) u56 56),(R Z4750 u8 8),(R (R Z1224 u8 8) u56 56),(R (R Z1224 u8 8) u56 56)⟩,⟨(R u109 Z1924 109),(R Z5338 u126 126),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2694 49),Z6804,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u109 Z664 109),Z3773,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1431,(R Z4853 u8 8),Z1431,Z1431⟩,⟨(R u120 Z2091 120),Z5478,(R u120 Z2091 120),(R u120 Z2091 120)⟩,⟨(R u113 Z2921 113),(R Z6944 u70 70),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3180,(R Z7399 u88 88),(R u65 Z32 65)⟩,⟨Z1004,Z4206,Z1004,Z1004⟩,⟨Z1606,(R Z5000 u126 126),Z1606,Z1606⟩,⟨(R u109 Z2321 109),Z5767,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨(R u1 Z200 1),Z3384,Z7548,(R u1 Z200 1)⟩,⟨Z1128,(R Z4583 u126 126),Z1128,Z1128⟩,⟨(R u43 Z1789 43),Z5247,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2550 113),Z6372,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u90 (R u78 Z497 78) 90),Z3601,(R Z7737 u94 94),(R u90 (R u78 Z497 78) 90)⟩,⟨Z1293,(R Z4785 u8 8),Z1293,Z1293⟩,⟨Z1970,(R Z5377 u48 48),Z1970,Z1970⟩,⟨(R Z2760 u56 56),(R Z6828 u88 88),(R Z2760 u56 56),(R Z2760 u56 56)⟩⟩,⟨⟨(R Z774 u80 80),Z3830,(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u90 Z1452 90),(R (R Z4871 u8 8) u48 48),(R u90 Z1452 90),(R u90 Z1452 90)⟩,⟨Z2179,(R Z5508 u126 126),Z2179,Z2179⟩,⟨(R u90 Z2987 90),(R Z6968 u70 70),(R u90 Z2987 90),(R u90 Z2987 90)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3252,(R Z7428 u88 88),(R u65 Z69 65)⟩,⟨Z1035,Z4266,Z1035,Z1035⟩,⟨Z1622,Z5023,Z1622,Z1622⟩,⟨(R u109 (R u78 Z2364 78) 109),Z5795,(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩⟩,⟨⟨(R Z321 u8 8),Z3465,(R Z7600 u94 94),(R Z321 u8 8)⟩,⟨Z1157,Z4652,Z1157,Z1157⟩,⟨Z1847,Z5271,Z1847,Z1847⟩,⟨(R u113 Z2602 113),(R Z6594 u94 94),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z547 107),Z3656,(R Z7777 u94 94),(R u107 Z547 107)⟩,⟨(R (R u90 Z1359 90) u94 94),(R Z4804 u8 8),(R (R u90 Z1359 90) u94 94),(R (R u90 Z1359 90) u94 94)⟩,⟨Z2009,Z5419,Z2009,Z2009⟩,⟨(R Z2812 u56 56),Z6857,(R Z2812 u56 56),(R Z2812 u56 56)⟩⟩,⟨⟨(R Z905 u26 26),Z3875,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨Z1489,(R Z4891 u8 8),Z1489,Z1489⟩,⟨(R u43 Z2224 43),(R (R Z5579 u48 48) u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u107 Z3045 107),(R Z6995 u70 70),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u120 Z3299 120),Z7473,(R u65 Z127 65)⟩,⟨Z1072,Z4360,Z1072,Z1072⟩,⟨Z1640,(R Z5045 u126 126),Z1640,Z1640⟩,⟨(R u49 Z2494 49),(R Z5844 u48 48),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨Z344,Z3512,(R Z7651 u88 88),Z344⟩,⟨Z1190,(R Z4708 u48 48),Z1190,Z1190⟩,⟨Z1878,(R Z5301 u126 126),Z1878,Z1878⟩,⟨(R u120 Z2659 120),(R Z6755 u94 94),(R u120 Z2659 120),(R u120 Z2659 120)⟩⟩,⟨⟨(R Z612 u80 80),Z3713,Z7797,(R Z612 u80 80)⟩,⟨Z1397,(R (R Z4824 u8 8) u126 126),Z1397,Z1397⟩,⟨Z2050,Z5453,Z2050,Z2050⟩,⟨(R u120 Z2869 120),(R (R Z6889 u70 70) u88 88),(R u120 Z2869 120),(R u120 Z2869 120)⟩⟩,⟨⟨Z958,(R Z3988 u8 8),Z958,Z958⟩,⟨(R (R Z1540 u14 14) u26 26),(R Z4932 u48 48),(R (R Z1540 u14 14) u26 26),(R (R Z1540 u14 14) u26 26)⟩,⟨(R u43 Z2244 43),(R (R Z5700 u48 48) u126 126),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨Z3083,(R Z7032 u70 70),Z3083,Z3083⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u109 Z3145 109),Z7167,(R u1 Z18 1)⟩,⟨Z991,Z4080,Z991,Z991⟩,⟨Z1588,(R Z4964 u126 126),Z1588,Z1588⟩,⟨(R u45 Z2306 45),(R Z5746 u48 48),(R u45 Z2306 45),(R u45 Z2306 45)⟩⟩,⟨⟨Z184,Z3351,(R Z7532 u94 94),Z184⟩,⟨Z1104,Z4556,Z1104,Z1104⟩,⟨Z1742,(R Z5217 u48 48),Z1742,Z1742⟩,⟨Z2522,(R Z6121 u88 88),Z2522,Z2522⟩⟩,⟨⟨(R u65 Z440 65),Z3574,(R Z7678 u88 88),(R u65 Z440 65)⟩,⟨Z1254,(R Z4772 u8 8),Z1254,Z1254⟩,⟨Z1939,Z5357,Z1939,Z1939⟩,⟨(R u113 Z2720 113),Z6811,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),Z3795,(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94),(R (R (R u78 (R Z721 u70 70) 78) u80 80) u94 94)⟩,⟨(R Z1435 u26 26),(R Z4858 u8 8),(R Z1435 u26 26),(R Z1435 u26 26)⟩,⟨(R u120 Z2095 120),(R Z5483 u48 48),(R u120 Z2095 120),(R u120 Z2095 120)⟩,⟨Z2942,(R (R Z6950 u70 70) u94 94),Z2942,Z2942⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3184,Z7406,(R u1 Z37 1)⟩,⟨Z1008,Z4224,Z1008,Z1008⟩,⟨Z1610,Z5006,Z1610,Z1610⟩,⟨(R u109 Z2326 109),Z5773,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R u65 Z239 65),Z3418,(R (R Z7569 u88 88) u94 94),(R u65 Z239 65)⟩,⟨(R (R (R Z1145 u70 70) u88 88) u94 94),Z4600,(R (R (R Z1145 u70 70) u88 88) u94 94),(R (R (R Z1145 u70 70) u88 88) u94 94)⟩,⟨(R u107 Z1815 107),Z5257,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2554 113),(R Z6484 u88 88),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3614,Z7748,(R u90 Z501 90)⟩,⟨(R u90 Z1337 90),(R Z4790 u8 8),(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z1981,(R Z5392 u48 48),Z1981,Z1981⟩,⟨(R u120 Z2773 120),Z6841,(R u120 Z2773 120),(R u120 Z2773 120)⟩⟩,⟨⟨(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),Z3854,(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48),(R (R u16 (R (R Z799 u8 8) u14 14) 16) u48 48)⟩,⟨Z1456,(R Z4876 u8 8),Z1456,Z1456⟩,⟨Z2201,Z5532,Z2201,Z2201⟩,⟨(R u43 Z3005 43),(R (R Z6972 u70 70) u88 88),(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3261,(R Z7433 u88 88),(R u1 Z89 1)⟩,⟨(R Z1040 u88 88),(R Z4294 u48 48),(R Z1040 u88 88),(R Z1040 u88 88)⟩,⟨Z1626,Z5028,Z1626,Z1626⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z5810 u48 48),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨Z328,Z3473,(R Z7604 u94 94),Z328⟩,⟨Z1163,(R Z4668 u126 126),Z1163,Z1163⟩,⟨Z1856,Z5282,Z1856,Z1856⟩,⟨(R u113 Z2614 113),(R Z6599 u94 94),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3675,(R Z7782 u94 94),(R u107 Z556 107)⟩,⟨Z1365,(R (R Z4808 u8 8) u48 48),Z1365,Z1365⟩,⟨Z2018,Z5423,Z2018,Z2018⟩,⟨(R u120 Z2818 120),Z6865,(R u120 Z2818 120),(R u120 Z2818 120)⟩⟩,⟨⟨Z921,Z3880,Z921,Z921⟩,⟨Z1507,(R (R (R Z4896 u8 8) u48 48) u126 126),Z1507,Z1507⟩,⟨(R u107 Z2228 107),(R Z5658 u48 48),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨Z3057,(R (R Z7002 u70 70) u94 94),Z3057,Z3057⟩⟩⟩,⟨⟨⟨Z141,Z3309,(R Z7502 u88 88),Z141⟩,⟨Z1083,Z4400,Z1083,Z1083⟩,⟨(R u16 Z1644 16),(R Z5050 u48 48),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u49 Z2505 49),(R Z5856 u48 48),(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z348,Z3524,(R (R Z7655 u88 88) u94 94),Z348⟩,⟨Z1194,(R Z4736 u8 8),Z1194,Z1194⟩,⟨Z1883,(R Z5306 u48 48),Z1883,Z1883⟩,⟨(R u120 Z2665 120),(R Z6784 u94 94),(R u120 Z2665 120),(R u120 Z2665 120)⟩⟩,⟨⟨(R Z616 u80 80),Z3721,Z7803,(R Z616 u80 80)⟩,⟨Z1409,(R Z4840 u8 8),Z1409,Z1409⟩,⟨(R u120 Z2078 120),Z5461,(R u120 Z2078 120),(R u120 Z2078 120)⟩,⟨(R u120 Z2877 120),(R Z6900 u70 70),(R u120 Z2877 120),(R u120 Z2877 120)⟩⟩,⟨⟨Z968,(R Z4012 u8 8),Z968,Z968⟩,⟨Z1572,Z4940,Z1572,Z1572⟩,⟨(R u43 Z2251 43),(R Z5707 u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3093,(R Z7086 u94 94),Z3093,Z3093⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z3153 u126 126),(R Z7218 u94 94),(R u65 Z23 65)⟩,⟨Z995,Z4100,Z995,Z995⟩,⟨Z1592,(R Z4974 u48 48),Z1592,Z1592⟩,⟨(R u45 Z2311 45),Z5758,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z188,Z3359,(R Z7536 u94 94),Z188⟩,⟨Z1108,Z4566,Z1108,Z1108⟩,⟨Z1772,Z5223,Z1772,Z1772⟩,⟨(R u49 Z2526 49),Z6160,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z474,Z3581,(R Z7684 u88 88),Z474⟩,⟨(R Z1276 u26 26),(R Z4776 u8 8),(R Z1276 u26 26),(R Z1276 u26 26)⟩,⟨Z1953,Z5367,Z1953,Z1953⟩,⟨Z2734,(R Z6819 u88 88),Z2734,Z2734⟩⟩,⟨⟨(R u16 Z727 16),Z3811,(R u16 Z727 16),(R u16 Z727 16)⟩,⟨(R u90 Z1443 90),(R Z4862 u8 8),(R u90 Z1443 90),(R u90 Z1443 90)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R Z5494 u48 48),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2958,(R Z6958 u70 70),Z2958,Z2958⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3234,(R Z7414 u94 94),(R u1 Z41 1)⟩,⟨Z1018,(R Z4233 u48 48),Z1018,Z1018⟩,⟨Z1614,Z5011,Z1614,Z1614⟩,⟨(R u45 Z2334 45),Z5778,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨(R Z270 u8 8),Z3434,(R Z7574 u88 88),(R Z270 u8 8)⟩,⟨Z1149,(R Z4616 u126 126),Z1149,Z1149⟩,⟨(R u107 Z1828 107),Z5262,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u113 Z2558 113),(R Z6580 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3635,Z7758,(R u90 Z505 90)⟩,⟨(R u90 Z1347 90),(R (R Z4794 u8 8) u48 48),(R u90 Z1347 90),(R u90 Z1347 90)⟩,⟨(R Z1991 u70 70),Z5400,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨Z2787,(R Z6849 u94 94),Z2787,Z2787⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z3861,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1464,(R (R Z4881 u8 8) u126 126),Z1464,Z1464⟩,⟨Z2205,(R Z5546 u48 48),Z2205,Z2205⟩,⟨(R u107 Z3028 107),(R (R Z6977 u70 70) u88 88),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3265,(R Z7455 u94 94),(R u1 Z104 1)⟩,⟨Z1056,Z4324,Z1056,Z1056⟩,⟨Z1630,(R Z5034 u126 126),Z1630,Z1630⟩,⟨Z2482,Z5825,Z2482,Z2482⟩⟩,⟨⟨Z332,Z3495,Z7629,Z332⟩,⟨Z1168,(R Z4698 u48 48),Z1168,Z1168⟩,⟨Z1863,(R Z5287 u48 48),Z1863,Z1863⟩,⟨Z2628,(R (R Z6719 u70 70) u88 88),Z2628,Z2628⟩⟩,⟨⟨Z568,Z3684,(R Z7788 u94 94),Z568⟩,⟨Z1383,(R Z4814 u8 8),Z1383,Z1383⟩,⟨Z2029,Z5428,Z2029,Z2029⟩,⟨(R u120 Z2822 120),Z6871,(R u120 Z2822 120),(R u120 Z2822 120)⟩⟩,⟨⟨(R u90 Z926 90),Z3884,(R u90 Z926 90),(R u90 Z926 90)⟩,⟨(R Z1515 u94 94),(R (R Z4903 u8 8) u126 126),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u107 Z2234 107),(R Z5667 u48 48),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3070,(R (R Z7006 u70 70) u94 94),Z3070,Z3070⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3319,(R Z7507 u88 88),(R Z166 u8 8)⟩,⟨Z1091,(R Z4415 u126 126),Z1091,Z1091⟩,⟨(R (R (R Z1672 u80 80) u88 88) u94 94),Z5193,(R (R (R Z1672 u80 80) u88 88) u94 94),(R (R (R Z1672 u80 80) u88 88) u94 94)⟩,⟨(R u113 Z2509 113),(R Z5994 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z352,Z3545,(R (R Z7659 u88 88) u94 94),Z352⟩,⟨(R Z1198 u88 88),(R Z4741 u8 8),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1887,Z5321,Z1887,Z1887⟩,⟨(R u120 Z2671 120),Z6793,(R u120 Z2671 120),(R u120 Z2671 120)⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z3737,Z7821,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1413,(R (R Z4844 u8 8) u48 48),Z1413,Z1413⟩,⟨(R u120 Z2083 120),Z5465,(R u120 Z2083 120),(R u120 Z2083 120)⟩,⟨(R u120 (R Z2888 u88 88) 120),(R Z6913 u70 70),(R u120 (R Z2888 u88 88) 120),(R u120 (R Z2888 u88 88) 120)⟩⟩,⟨⟨Z972,(R Z4028 u8 8),Z972,Z972⟩,⟨Z1576,(R Z4947 u48 48),Z1576,Z1576⟩,⟨(R u107 Z2271 107),Z5711,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3099,(R Z7098 u94 94),Z3099,Z3099⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3173,(R Z7257 u94 94),(R u65 Z27 65)⟩,⟨Z999,(R Z4114 u126 126),Z999,Z999⟩,⟨Z1602,Z4994,Z1602,Z1602⟩,⟨(R u109 Z2315 109),Z5762,(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z192,Z3376,Z7541,Z192⟩,⟨Z1112,(R Z4571 u48 48),Z1112,Z1112⟩,⟨Z1780,Z5227,Z1780,Z1780⟩,⟨(R u49 Z2530 49),(R Z6304 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3595,(R Z7733 u94 94),(R u90 Z488 90)⟩,⟨(R u90 Z1283 90),(R Z4781 u8 8),(R u90 Z1283 90),(R u90 Z1283 90)⟩,⟨Z1962,Z5373,Z1962,Z1962⟩,⟨Z2754,(R Z6823 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z764,Z3817,Z764,Z764⟩,⟨Z1448,(R Z4867 u8 8),Z1448,Z1448⟩,⟨Z2175,(R (R Z5501 u48 48) u126 126),Z2175,Z2175⟩,⟨(R Z2971 u26 26),(R (R Z6962 u70 70) u94 94),(R Z2971 u26 26),(R Z2971 u26 26)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3238,(R Z7424 u88 88),(R u1 Z45 1)⟩,⟨Z1025,Z4244,Z1025,Z1025⟩,⟨Z1618,(R Z5016 u48 48),Z1618,Z1618⟩,⟨(R u109 Z2357 109),(R Z5786 u126 126),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨Z300,Z3460,(R Z7588 u94 94),Z300⟩,⟨Z1153,(R Z4632 u48 48),Z1153,Z1153⟩,⟨Z1840,Z5267,Z1840,Z1840⟩,⟨(R u49 Z2579 49),(R Z6586 u94 94),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u43 Z531 43),Z3649,(R Z7772 u94 94),(R u43 Z531 43)⟩,⟨(R (R u90 Z1354 90) u94 94),(R Z4799 u8 8),(R (R u90 Z1354 90) u94 94),(R (R u90 Z1354 90) u94 94)⟩,⟨(R Z1995 u70 70),(R Z5411 u48 48),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨Z2807,(R Z6853 u94 94),Z2807,Z2807⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z3866,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1469,(R Z4886 u8 8),Z1469,Z1469⟩,⟨(R u43 Z2214 43),Z5563,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u107 Z3037 107),(R (R Z6981 u70 70) u88 88),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R u120 Z3295 120),(R Z7460 u94 94),(R u65 Z117 65)⟩,⟨Z1065,(R Z4349 u48 48),Z1065,Z1065⟩,⟨Z1636,Z5039,Z1636,Z1636⟩,⟨(R Z2486 u80 80),(R Z5831 u48 48),(R Z2486 u80 80),(R Z2486 u80 80)⟩⟩,⟨⟨Z336,Z3501,(R Z7645 u88 88),Z336⟩,⟨Z1186,(R (R Z4702 u48 48) u126 126),Z1186,Z1186⟩,⟨Z1873,Z5295,Z1873,Z1873⟩,⟨(R Z2650 u56 56),(R Z6727 u70 70),(R Z2650 u56 56),(R Z2650 u56 56)⟩⟩,⟨⟨Z589,Z3707,(R Z7793 u94 94),Z589⟩,⟨Z1392,(R Z4818 u8 8),Z1392,Z1392⟩,⟨Z2046,Z5446,Z2046,Z2046⟩,⟨Z2833,Z6879,Z2833,Z2833⟩⟩,⟨⟨Z936,(R Z3975 u8 8),Z936,Z936⟩,⟨Z1521,Z4927,Z1521,Z1521⟩,⟨(R u107 Z2239 107),(R Z5682 u48 48),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3075,(R Z7016 u70 70),Z3075,Z3075⟩⟩⟩,⟨⟨⟨Z174,Z3324,(R Z7511 u88 88),Z174⟩,⟨Z1096,Z4488,Z1096,Z1096⟩,⟨(R (R Z1676 u80 80) u88 88),Z5205,(R (R Z1676 u80 80) u88 88),(R (R Z1676 u80 80) u88 88)⟩,⟨(R u113 Z2513 113),Z6008,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R (R Z402 u70 70) u88 88),Z3550,(R Z7665 u88 88),(R (R Z402 u70 70) u88 88)⟩,⟨Z1206,(R Z4745 u8 8),Z1206,Z1206⟩,⟨(R u45 Z1892 45),Z5328,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2678,(R Z6797 u94 94),Z2678,Z2678⟩⟩,⟨⟨(R u109 Z657 109),Z3765,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1421,(R Z4849 u8 8),Z1421,Z1421⟩,⟨(R u120 Z2087 120),(R Z5471 u126 126),(R u120 Z2087 120),(R u120 Z2087 120)⟩,⟨(R u120 (R Z2892 u88 88) 120),(R Z6939 u70 70),(R u120 (R Z2892 u88 88) 120),(R u120 (R Z2892 u88 88) 120)⟩⟩,⟨⟨Z982,(R (R Z4032 u8 8) u48 48),Z982,Z982⟩,⟨Z1580,Z4955,Z1580,Z1580⟩,⟨(R u107 Z2275 107),Z5716,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨Z3103,(R Z7117 u88 88),Z3103,Z3103⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35623 ok35623)
