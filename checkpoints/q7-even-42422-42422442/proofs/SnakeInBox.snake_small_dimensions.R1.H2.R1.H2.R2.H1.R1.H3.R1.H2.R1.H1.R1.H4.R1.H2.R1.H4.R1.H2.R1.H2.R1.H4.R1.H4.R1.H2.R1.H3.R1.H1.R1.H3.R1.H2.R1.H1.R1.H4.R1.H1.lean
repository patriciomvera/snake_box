import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1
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
private def s43199 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 9372026984762366017742) (lf 8707628891700623392780) (lf 57349)) (node (lf 3959676955) (lf 3457359) (lf 9003074061943710777406) (lf 3959676955)) (node (lf 34638576115739) (lf 86871619387416) (lf 34638576115739) (lf 34638576115739)) (node (lf 9002984002601856041108) (lf 123158724870216) (lf 9002984002601856041108) (lf 9002984002601856041108))) (node (node (lf 40134926016521) (lf 17114783987) (lf 855771900063236116) (lf 40134926016521)) (node (lf 1324080283297005574) (lf 3473789) (lf 1324080283297005574) (lf 1324080283297005574)) (node (lf 1597507) (lf 12482723868) (lf 1597507) (lf 1597507)) (node (lf 9224371956932425629850) (lf 1062926485121818636) (lf 9224371956932425629850) (lf 9224371956932425629850))) (node (node (lf 112159850864772) (lf 1157564759124345024) (lf 828760198708920370) (lf 112159850864772)) (node (lf 26941055131661) (lf 12482797626) (lf 26941055131661) (lf 26941055131661)) (node (lf 8560262138234951729288) (lf 9371954882630858309662) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1925315) (lf 1004410480854859824) (lf 1925315) (lf 1925315))) (node (node (lf 10403094675) (lf 3309861) (lf 7674647265562168016932) (lf 10403094675)) (node (lf 132504104607889) (lf 1080943082922541072) (lf 132504104607889) (lf 132504104607889)) (node (lf 53331750412365) (lf 1008922871206674476) (lf 53331750412365) (lf 53331750412365)) (node (lf 7315742795) (lf 8560036922513145774088) (lf 7315742795) (lf 7315742795)))) (node (node (node (lf 1204359) (lf 13577312604388730732592) (lf 8781587004781436207116) (lf 1204359)) (node (lf 10551960982613777399830) (lf 3539291) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 2072763) (lf 9371783742546483036184) (lf 2072763) (lf 2072763)) (node (lf 1777863) (lf 8855392031758801862734) (lf 1777863) (lf 1777863))) (node (node (lf 110510650499205) (lf 16980598971) (lf 1153025968144105492) (lf 110510650499205)) (node (lf 31339370061863) (lf 1135014318145765392) (lf 31339370061863) (lf 31339370061863)) (node (lf 117111478853765) (lf 1135020364117164060) (lf 117111478853765) (lf 117111478853765)) (node (lf 16980353237) (lf 1004399483859370004) (lf 16980353237) (lf 16980353237))) (node (node (lf 113810124972175) (lf 3350935) (lf 882809991307231294) (lf 113810124972175)) (node (lf 16040468651) (lf 13826023502) (lf 16040468651) (lf 16040468651)) (node (lf 42336231399437) (lf 7600923341861002149928) (lf 42336231399437) (lf 42336231399437)) (node (lf 16443580645) (lf 140752455139384) (lf 16443580645) (lf 16443580645))) (node (node (lf 14295441557) (lf 3211569) (lf 1153051257985663012) (lf 14295441557)) (node (lf 16443187379) (lf 9371702673355143708688) (lf 16443187379) (lf 16443187379)) (node (lf 53331750363153) (lf 7822320309438543102010) (lf 53331750363153) (lf 53331750363153)) (node (lf 68727060930667) (lf 9002893888271801679880) (lf 68727060930667) (lf 68727060930667)))) (node (node (node (lf 4630683653) (lf 9445818464107210014896) (lf 1071944681774759950) (lf 4630683653)) (node (lf 123708011454623) (lf 3260777) (lf 123708011454623) (lf 123708011454623)) (node (lf 140200686117023) (lf 123155503644696) (lf 140200686117023) (lf 140200686117023)) (node (lf 5973385241) (lf 139652204838996) (lf 5973385241) (lf 5973385241))) (node (node (lf 2885787659) (lf 16980599021) (lf 140748495519780) (lf 2885787659)) (node (lf 97318121824421) (lf 10940039198) (lf 97318121824421) (lf 97318121824421)) (node (lf 13893181639) (lf 9297915704756752678942) (lf 13893181639) (lf 13893181639)) (node (lf 141302345474257) (lf 114359947386960) (lf 141302345474257) (lf 141302345474257))) (node (node (lf 44531361882121) (lf 3326223) (lf 1098992669026058320) (lf 44531361882121)) (node (lf 16040583311) (lf 15033172035) (lf 16040583311) (lf 16040583311)) (node (lf 114912724033677) (lf 9371873823335123632168) (lf 114912724033677) (lf 114912724033677)) (node (lf 16040927463) (lf 7010393326728413020168) (lf 16040927463) (lf 16040927463))) (node (node (lf 10671546503) (lf 3506491) (lf 1153035865225297962) (lf 10671546503)) (node (lf 12416606375) (lf 7822284257551779889168) (lf 12416606375) (lf 12416606375)) (node (lf 114912724066449) (lf 138550948364346) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104396091597) (lf 720657313635139596) (lf 139104396091597) (lf 139104396091597)))) (node (node (node (lf 2617368583) (lf 1675407238955417700) (lf 8781415869095107444750) (lf 2617368583)) (node (lf 1368227) (lf 3506545) (lf 1368227) (lf 1368227)) (node (lf 175926222979120) (lf 954855485616750620) (lf 175926222979120) (lf 175926222979120)) (node (lf 1007643) (lf 1004407179635572744) (lf 1007643) (lf 1007643))) (node (node (lf 24740957888523) (lf 9445881521099734106334) (lf 936842191719497770) (lf 24740957888523)) (node (lf 6789194545579406164104) (lf 107214866432044) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 99135754527527676485861384) (lf 7527136360068471586846) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 876647) (lf 1004417077119418404) (lf 876647) (lf 876647))) (node (node (lf 114908697043081) (lf 3375389) (lf 8781397866791225835556) (lf 114908697043081)) (node (lf 62125695639569) (lf 7379382255796850196496) (lf 62125695639569) (lf 62125695639569)) (node (lf 61028331806735) (lf 12482723884) (lf 61028331806735) (lf 61028331806735)) (node (lf 13282128667113555558440) (lf 936836692550746120) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 101715631349897) (lf 3342661) (lf 1153049059767681072) (lf 101715631349897)) (node (lf 1405158271937216536) (lf 113259361976336) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 679955) (lf 9371900858127027437632) (lf 679955) (lf 679955)) (node (lf 13503521126143666995278) (lf 1098966279404814348) (lf 13503521126143666995278) (lf 13503521126143666995278))))) (node (node (node (node (lf 548869) (lf 62129856946225) (lf 7010555458514021908492) (lf 548869)) (node (lf 12550627475) (lf 3375445) (lf 8781587035567761784900) (lf 12550627475)) (node (lf 11585104751532957909018) (lf 7379454317788934766616) (lf 11585104751532957909018) (lf 11585104751532957909018)) (node (lf 974937) (lf 8855365009061525962828) (lf 974937) (lf 974937))) (node (node (lf 79791760605864921497911300) (lf 2023655) (lf 1062937482922655764) (lf 79791760605864921497911300)) (node (lf 1324114368157466630) (lf 3383707) (lf 1324114368157466630) (lf 1324114368157466630)) (node (lf 1630403) (lf 12885426204) (lf 1630403) (lf 1630403)) (node (lf 8389402717) (lf 950349690858405902) (lf 8389402717) (lf 8389402717))) (node (node (lf 43432789811215) (lf 1157563658807279808) (lf 1044932980823097394) (lf 43432789811215)) (node (lf 59926403964941) (lf 954870336271843392) (lf 59926403964941) (lf 59926403964941)) (node (lf 5302231115) (lf 139648580960286) (lf 5302231115) (lf 5302231115)) (node (lf 1876069) (lf 1062972119417978928) (lf 1876069) (lf 1876069))) (node (node (lf 15944596496403) (lf 3227943) (lf 8781478931584518651940) (lf 15944596496403)) (node (lf 1378164162030886946) (lf 711647908914774032) (lf 1378164162030886946) (lf 1378164162030886946)) (node (lf 62127843434569) (lf 1080987063388209196) (lf 62127843434569) (lf 62127843434569)) (node (lf 7181262891) (lf 6789194527430081380360) (lf 7181262891) (lf 7181262891)))) (node (node (node (lf 1597579) (lf 132507192074417) (lf 1153051256375050252) (lf 1597579)) (node (lf 88521357615247) (lf 3440993) (lf 88521357615247) (lf 88521357615247)) (node (lf 35738356244511) (lf 109961363914776) (lf 35738356244511) (lf 35738356244511)) (node (lf 2023635) (lf 123159127523406) (lf 2023635) (lf 2023635))) (node (node (lf 92919001391241) (lf 16846315707) (lf 747687708834709540) (lf 92919001391241)) (node (lf 57728185999399) (lf 13087473688) (lf 57728185999399) (lf 57728185999399)) (node (lf 125908377182341) (lf 1144030862041055260) (lf 125908377182341) (lf 125908377182341)) (node (lf 1040479) (lf 122606553661476) (lf 1040479) (lf 1040479))) (node (node (lf 13892706443) (lf 3211529) (lf 1071961175657136190) (lf 13892706443)) (node (lf 12819243151) (lf 1080980466318344259) (lf 12819243151) (lf 12819243151)) (node (lf 59928820162573) (lf 9371810772940340330536) (lf 59928820162573) (lf 59928820162573)) (node (lf 15906676933) (lf 140750239719486) (lf 15906676933) (lf 15906676933))) (node (node (lf 1677910035) (lf 3227955) (lf 8781532975879558823974) (lf 1677910035)) (node (lf 12013838485) (lf 1008885487811002384) (lf 12013838485) (lf 12013838485)) (node (lf 114912858317001) (lf 7822347331036307374138) (lf 114912858317001) (lf 114912858317001)) (node (lf 68727060930605) (lf 9002947931467330224136) (lf 68727060930605) (lf 68727060930605)))) (node (node (node (lf 11074084997) (lf 9445818463007429755056) (lf 6567779558648170446862) (lf 11074084997)) (node (lf 123708011454609) (lf 3195245) (lf 123708011454609) (lf 123708011454609)) (node (lf 12819325087) (lf 138548666662936) (lf 12819325087) (lf 12819325087)) (node (lf 15101272277) (lf 139653010145376) (lf 15101272277) (lf 15101272277))) (node (node (lf 9597722763) (lf 16980549869) (lf 828753601639153702) (lf 9597722763)) (node (lf 101716705222823) (lf 878304193193394216) (lf 101716705222823) (lf 101716705222823)) (node (lf 13893165191) (lf 954849988058644510) (lf 13893165191) (lf 13893165191)) (node (lf 123709622460577) (lf 129757338665068) (lf 123709622460577) (lf 123709622460577))) (node (node (lf 10035389090457605750796) (lf 3457297) (lf 1099005863165591656) (lf 10035389090457605750796)) (node (lf 1071961176731369614) (lf 16107044931) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 121509793800333) (lf 8855446054063609479208) (lf 121509793800333) (lf 121509793800333)) (node (lf 16040911047) (lf 720654014831771656) (lf 16040911047) (lf 16040911047))) (node (node (lf 31337759301641) (lf 3375425) (lf 1153019372953288752) (lf 31337759301641)) (node (lf 16577405095) (lf 9371810759746200797200) (lf 16577405095) (lf 16577405095)) (node (lf 132506252353737) (lf 7822320312737077985344) (lf 132506252353737) (lf 132506252353737)) (node (lf 1080994218402152652) (lf 738678309214519308) (lf 1080994218402152652) (lf 1080994218402152652)))) (node (node (node (lf 13355786375) (lf 139104664576213) (lf 8707800029585975410702) (lf 13355786375)) (node (lf 24741763391493) (lf 3277173) (lf 24741763391493) (lf 24741763391493)) (node (lf 17248559295) (lf 1134999473395925020) (lf 17248559295) (lf 17248559295)) (node (lf 1810635) (lf 140752454746120) (lf 1810635) (lf 1810635))) (node (node (lf 42333143965709) (lf 9408965512754617893054) (lf 1098971778305130538) (lf 42333143965709)) (node (lf 8560118009301034107016) (lf 360483) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 128106595147913) (lf 9298059819944828796958) (lf 128106595147913) (lf 128106595147913)) (node (lf 942147) (lf 1004399485067329574) (lf 942147) (lf 942147))) (node (node (lf 97317584773257) (lf 3490077) (lf 7010528450110397169700) (lf 97317584773257)) (node (lf 11216124826914660876304) (lf 8855121781696298680336) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 100949364644900102929465358) (lf 13422362668) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132506789388489) (lf 1098966279136378888) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 7969714099905612644488) (lf 3490121) (lf 1153055656837546032) (lf 7969714099905612644488)) (node (lf 1405158271937216536) (lf 131951059927056) (lf 1405158271937216536) (lf 1405158271937216536)) (node (lf 1728659) (lf 138551351017536) (lf 1728659) (lf 1728659)) (node (lf 140203907735783) (lf 6789140486433576091660) (lf 140203907735783) (lf 140203907735783))))) (node (node (node (node (lf 548875) (lf 62129722695761) (lf 8707691942095406694412) (lf 548875)) (node (lf 1279038238836817932) (lf 3490133) (lf 8707908152260916215888) (lf 1279038238836817932)) (node (lf 16845889723) (lf 837753097467297816) (lf 16845889723) (lf 16845889723)) (node (lf 679959) (lf 123158993305676) (lf 679959) (lf 679959))) (node (node (lf 84122371432583) (lf 8389615723) (lf 6272631656766815633428) (lf 84122371432583)) (node (lf 15503532199) (lf 3539327) (lf 15503532199) (lf 15503532199)) (node (lf 55530505183301) (lf 954875276826345500) (lf 55530505183301) (lf 55530505183301)) (node (lf 6241820701) (lf 1004399483456716814) (lf 6241820701) (lf 6241820701))) (node (node (lf 9961593089371192508422) (lf 3219847) (lf 140749435043890) (lf 9961593089371192508422)) (node (lf 59926403915789) (lf 918844288233209928) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 7600896320263237877800) (lf 15772262603) (lf 15772262603)) (node (lf 7047258149) (lf 140752455073840) (lf 7047258149) (lf 7047258149))) (node (node (lf 46731190509573) (lf 3162411) (lf 8707800041680603316260) (lf 46731190509573)) (node (lf 1466515) (lf 86871082516496) (lf 1466515) (lf 1466515)) (node (lf 62127843434513) (lf 1144046255204073516) (lf 62127843434513) (lf 62127843434513)) (node (lf 15906726059) (lf 1153018270757289992) (lf 15906726059) (lf 15906726059)))) (node (node (node (lf 872488965) (lf 132507057856721) (lf 738678309348737038) (lf 872488965)) (node (lf 8191210140627843104910) (lf 3539297) (lf 8191210140627843104910) (lf 8191210140627843104910)) (node (lf 1432179870104240158) (lf 9371864807339775852568) (lf 1432179870104240158) (lf 1432179870104240158)) (node (lf 1826967) (lf 8855446078252865290324) (lf 1826967) (lf 1826967))) (node (node (lf 6198790635083801870468) (lf 68727732084845) (lf 828752502127525924) (lf 6198790635083801870468)) (node (lf 57727649128485) (lf 286748) (lf 57727649128485) (lf 57727649128485)) (node (lf 8412670170696942895236) (lf 1144046255204073500) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 2089183) (lf 116010289201200) (lf 2089183) (lf 2089183))) (node (node (lf 7600770206283894702214) (lf 3178765) (lf 1044942876427747396) (lf 7600770206283894702214)) (node (lf 11476983951) (lf 14228676692) (lf 11476983951) (lf 11476983951)) (node (lf 100344827885064449117683724) (lf 8265060171711282511912) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15369543845) (lf 1062963868517163088) (lf 15369543845) (lf 15369543845))) (node (node (lf 2080563207) (lf 3178809) (lf 7674638261661448142890) (lf 2080563207)) (node (lf 2007225) (lf 1143993478645383184) (lf 2007225) (lf 2007225)) (node (lf 123709085573321) (lf 116560715481146) (lf 123709085573321) (lf 123709085573321)) (node (lf 110016824881924623630630988) (lf 720654015100207116) (lf 110016824881924623630630988) (lf 110016824881924623630630988)))) (node (node (node (lf 13221601413) (lf 7986896947) (lf 8707601871202370748430) (lf 13221601413)) (node (lf 1008911880453079184) (lf 3162479) (lf 1008911880453079184) (lf 1008911880453079184)) (node (lf 2089151) (lf 837756396002066460) (lf 2089151) (lf 2089151)) (node (lf 15101272217) (lf 630578720192692232) (lf 15101272217) (lf 15101272217))) (node (node (lf 10403045515) (lf 14093884496544902529118) (lf 1071947981517602854) (lf 10403045515)) (node (lf 101716705222821) (lf 1008898686447255592) (lf 101716705222821) (lf 101716705222821)) (node (lf 57729796874309) (lf 1144001175226777630) (lf 57729796874309) (lf 57729796874309)) (node (lf 8302034753247350751392) (lf 17181597856) (lf 8302034753247350751392) (lf 8302034753247350751392))) (node (node (lf 88520417992845) (lf 3277077) (lf 140753327358060) (lf 88520417992845)) (node (lf 35737416605737) (lf 17046683683) (lf 35737416605737) (lf 35737416605737)) (node (lf 8117504253868195217548) (lf 138549740404776) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 62129454243913) (lf 7674512142180183867400) (lf 62129454243913) (lf 62129454243913))) (node (node (lf 10330573028832560988180) (lf 3506497) (lf 8707691961886615994416) (lf 10330573028832560988180)) (node (lf 855785096216887446) (lf 109960827043856) (lf 855785096216887446) (lf 855785096216887446)) (node (lf 8855446076609906966728) (lf 8855355995265201438784) (lf 8855446076609906966728) (lf 8855446076609906966728)) (node (lf 1957999) (lf 801728703997820940) (lf 1957999) (lf 1957999)))) (node (node (node (lf 1122313) (lf 16980549861) (lf 8781713106670514438158) (lf 1122313)) (node (lf 88255274378863047984037892) (lf 3252619) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 12953460897) (lf 113254932512796) (lf 12953460897) (lf 12953460897)) (node (lf 2056415) (lf 1004392886252634124) (lf 2056415) (lf 2056415))) (node (node (lf 81000834017446539126980612) (lf 141304358904033) (lf 855780696961564720) (lf 81000834017446539126980612)) (node (lf 10994736881380184383522) (lf 139646432804899) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 128107668906181) (lf 113260301500446) (lf 128107668906181) (lf 128107668906181)) (node (lf 1990885) (lf 1004399485335765034) (lf 1990885) (lf 1990885))) (node (node (lf 6493974569610265067656) (lf 3440927) (lf 9002776810074652622884) (lf 6493974569610265067656)) (node (lf 11879653521) (lf 711647907975233552) (lf 11879653521) (lf 11879653521)) (node (lf 131405532684431) (lf 13690830892) (lf 131405532684431) (lf 131405532684431)) (node (lf 1080992019110461640) (lf 6789140484234552836104) (lf 1080992019110461640) (lf 1080992019110461640))) (node (node (lf 7969822190145161560200) (lf 3342667) (lf 8707800052675719594040) (lf 7969822190145161560200)) (node (lf 12953526441) (lf 711652306021744664) (lf 12953526441) (lf 12953526441)) (node (lf 64327135043605) (lf 112163608428616) (lf 64327135043605) (lf 64327135043605)) (node (lf 17114734831) (lf 8707601870102859120652) (lf 17114734831) (lf 17114734831))))) (node (node (node (node (lf 1204357) (lf 13577312605488510992464) (lf 8707745985290935238668) (lf 1204357)) (node (lf 10478164980977407000588) (lf 3490135) (lf 1153051260938453072) (lf 10478164980977407000588)) (node (lf 16845856939) (lf 1143997876691894296) (lf 16845856939) (lf 16845856939)) (node (lf 974871) (lf 138552156323916) (lf 974871) (lf 974871))) (node (node (lf 110511187370119) (lf 8523833403) (lf 6494019607249497178132) (lf 110511187370119)) (node (lf 26940786663461) (lf 9663963152) (lf 26940786663461) (lf 26940786663461)) (node (lf 117111747322053) (lf 954876376337989660) (lf 117111747322053) (lf 117111747322053)) (node (lf 15101305045) (lf 1062972117136277518) (lf 15101305045) (lf 15101305045))) (node (node (lf 87420906365063) (lf 3285391) (lf 1044936279357980728) (lf 87420906365063)) (node (lf 11068532859376786243596) (lf 927853686511222860) (lf 11068532859376786243596) (lf 11068532859376786243596)) (node (lf 8634004080183119200394) (lf 9297996775047603634216) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7852564549) (lf 1004417078461595704) (lf 7852564549) (lf 7852564549))) (node (node (lf 117108257235091) (lf 3309867) (lf 8707908128071660404772) (lf 117108257235091)) (node (lf 12550824083) (lf 7527028265980833103888) (lf 12550824083) (lf 12550824083)) (node (lf 62128917192781) (lf 7379562422871689527354) (lf 62128917192781) (lf 62128917192781)) (node (lf 16846250155) (lf 1153022668803866632) (lf 16846250155) (lf 16846250155)))) (node (node (node (lf 1409392645) (lf 141303419314385) (lf 801728704132038670) (lf 1409392645)) (node (lf 106113677910169) (lf 3309923) (lf 106113677910169) (lf 106113677910169)) (node (lf 12953575583) (lf 8855392002071987912728) (lf 12953575583) (lf 12953575583)) (node (lf 9076798002143725928598) (lf 131955623329876) (lf 9076798002143725928598) (lf 9076798002143725928598))) (node (node (lf 7379454317793767399558) (lf 1711436586065690716) (lf 1044925284241702948) (lf 7379454317793767399558)) (node (lf 31339370061833) (lf 138546786885660) (lf 31339370061833) (lf 31339370061833)) (node (lf 6912811079) (lf 6862945487022662680606) (lf 6912811079) (lf 6912811079)) (node (lf 12986944728738600517712) (lf 122607895838776) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 44531361898509) (lf 3162383) (lf 140750643003460) (lf 44531361898509)) (node (lf 16040419471) (lf 1080987066810892384) (lf 16040419471) (lf 16040419471)) (node (lf 130305886871749) (lf 7822347321140702724136) (lf 130305886871749) (lf 130305886871749)) (node (lf 7986815079) (lf 140753864745076) (lf 7986815079) (lf 7986815079))) (node (node (lf 10268893319) (lf 3309881) (lf 8707691958588081111082) (lf 10268893319)) (node (lf 2007205) (lf 9371783738148436525072) (lf 2007205) (lf 2007205)) (node (lf 123709085573265) (lf 123157785346106) (lf 123709085573265) (lf 123709085573265)) (node (lf 132507057873101) (lf 7674485122781442850828) (lf 132507057873101) (lf 132507057873101)))) (node (node (node (lf 7231862348606289805445) (lf 9224480056519836713138) (lf 8560036925811680657422) (lf 7231862348606289805445)) (node (lf 319523) (lf 3375473) (lf 319523) (lf 319523)) (node (lf 35738356228145) (lf 10603446300) (lf 35738356228145) (lf 35738356228145)) (node (lf 1007709) (lf 1004393985495842824) (lf 1007709) (lf 1007709))) (node (node (lf 13624500363) (lf 115457101795695841518534718) (lf 801734202898137130) (lf 13624500363)) (node (lf 128104447385737) (lf 11274838056) (lf 128104447385737) (lf 128104447385737)) (node (lf 99135754527527676485877828) (lf 8264979101420431556638) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 843877) (lf 1004399484933111844) (lf 843877) (lf 843877))) (node (node (lf 97317584773263) (lf 3375385) (lf 6494001601647080685604) (lf 97317584773263)) (node (lf 62126769446957) (lf 684626310076760080) (lf 62126769446957) (lf 62126769446957)) (node (lf 8707854109071898083468) (lf 927843783054671916) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 62129453998121) (lf 792721504474628104) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 101715094462601) (lf 3195205) (lf 8707746005082144538672) (lf 101715094462601)) (node (lf 1107989974287171734) (lf 9298077826646756917264) (lf 1107989974287171734) (lf 1107989974287171734)) (node (lf 8855446076609906933904) (lf 8855365002464456196160) (lf 8855446076609906933904) (lf 8855446076609906933904)) (node (lf 69826572574799) (lf 936836692819181580) (lf 69826572574799) (lf 69826572574799)))) (node (node (node (lf 13745036271621) (lf 2023543) (lf 765699907515662356) (lf 13745036271621)) (node (lf 15369314469) (lf 3375485) (lf 15369314469) (lf 15369314469)) (node (lf 141300197695665) (lf 138546786959388) (lf 141300197695665) (lf 141300197695665)) (node (lf 1728667) (lf 1004403881369075724) (lf 1728667) (lf 1728667))) (node (node (lf 918813498284261508) (lf 141304224686273) (lf 1062946279820984368) (lf 918813498284261508)) (node (lf 12550758539) (lf 1008908582051905594) (lf 12550758539) (lf 12550758539)) (node (lf 128107668906121) (lf 116558836432926) (lf 128107668906121) (lf 128107668906121)) (node (lf 1990887) (lf 140752455024682) (lf 1990887) (lf 1990887))) (node (node (lf 7674638256168252833928) (lf 3178789) (lf 8560081973902582349860) (lf 7674638256168252833928)) (node (lf 16174686353) (lf 864770297587531792) (lf 16174686353) (lf 16174686353)) (node (lf 8781650092566125265038) (lf 1080977167783411756) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 1080992019110232232) (lf 1153011673687425032) (lf 1080992019110232232) (lf 1080992019110232232))) (node (node (lf 1946378251) (lf 3490125) (lf 8560226103384309628990) (lf 1946378251)) (node (lf 12953526425) (lf 10200776728) (lf 12953526425) (lf 12953526425)) (node (lf 134704470204565) (lf 8855392028460266979400) (lf 134704470204565) (lf 134704470204565)) (node (lf 16040943823) (lf 6494019602851450667020) (lf 16040943823) (lf 16040943823)))))) (node (node (node (node (node (lf 90117) (lf 1974385) (lf 8781415867995595816972) (lf 90117)) (node (lf 10671579283) (lf 3490127) (lf 1153051259730493502) (lf 10671579283)) (node (lf 67624193450035) (lf 9297870665461944008728) (lf 67624193450035) (lf 67624193450035)) (node (lf 9003002017000365523092) (lf 131954818023496) (lf 9003002017000365523092) (lf 9003002017000365523092))) (node (node (lf 40134926082057) (lf 2023667) (lf 882793497827508244) (lf 40134926082057)) (node (lf 1324114368224616482) (lf 3506557) (lf 1324114368224616482) (lf 1324114368224616482)) (node (lf 565315) (lf 918839882200645660) (lf 565315) (lf 565315)) (node (lf 1810525) (lf 140746884276236) (lf 1810525) (lf 1810525))) (node (node (lf 1171471) (lf 1157564759124213952) (lf 855781796473192498) (lf 1171471)) (node (lf 59926672416811) (lf 13087752250) (lf 59926672416811) (lf 59926672416811)) (node (lf 8560262142083443769480) (lf 131951999451166) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 1925283) (lf 936845485086998576) (lf 1925283) (lf 1925283))) (node (node (lf 12013756563) (lf 3326245) (lf 7674674287159932289060) (lf 12013756563)) (node (lf 1080969475564830864) (lf 9663905808) (lf 1080969475564830864) (lf 1080969475564830864)) (node (lf 62127843434573) (lf 1080980466318344236) (lf 62127843434573) (lf 62127843434573)) (node (lf 7315742763) (lf 8781397851398063046664) (lf 7315742763) (lf 7315742763)))) (node (node (node (lf 1597575) (lf 141303419363565) (lf 1153035863212032012) (lf 1597575)) (node (lf 10551960982613777399822) (lf 3318163) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 2072769) (lf 8855301930079440338968) (lf 2072769) (lf 2072769)) (node (lf 2023641) (lf 116562057658446) (lf 2023641) (lf 2023641))) (node (node (lf 92919001325701) (lf 17114816755) (lf 7674728321559367811092) (lf 92919001325701)) (node (lf 26940786663433) (lf 10200834072) (lf 26940786663433) (lf 26940786663433)) (node (lf 125908377247941) (lf 1144027563506122780) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980353229) (lf 1004403881905946644) (lf 16980353229) (lf 16980353229))) (node (node (lf 13892722831) (lf 3514795) (lf 936853186835775550) (lf 13892722831)) (node (lf 12819243175) (lf 1008922875703066708) (lf 12819243175) (lf 12819243175)) (node (lf 59928551710733) (lf 8855301938875533361192) (lf 59928551710733) (lf 59928551710733)) (node (lf 15638241477) (lf 1004417078864248894) (lf 15638241477) (lf 15638241477))) (node (node (lf 14295408773) (lf 3244337) (lf 6789194543922755797030) (lf 14295408773)) (node (lf 1466533) (lf 837748699420786704) (lf 1466533) (lf 1466533)) (node (lf 62127843385361) (lf 109963645616186) (lf 62127843385361) (lf 62127843385361)) (node (lf 68726792478765) (lf 8560226073697495678984) (lf 68726792478765) (lf 68726792478765)))) (node (node (node (lf 4630814725) (lf 8892402629997261095088) (lf 1098966279539032078) (lf 4630814725)) (node (lf 106113677861009) (lf 3309929) (lf 106113677861009) (lf 106113677861009)) (node (lf 1564859) (lf 9298167903037351002136) (lf 1564859) (lf 1564859)) (node (lf 6510288969) (lf 9372081013107238862932) (lf 6510288969) (lf 6510288969))) (node (node (lf 5033271307) (lf 17249050869) (lf 765703206855852070) (lf 5033271307)) (node (lf 101716168335525) (lf 10603749406) (lf 101716168335525) (lf 101716168335525)) (node (lf 15503794375) (lf 9371702681051725103134) (lf 15503794375) (lf 15503794375)) (node (lf 123709890896033) (lf 122609506451536) (lf 123709890896033) (lf 123709890896033))) (node (node (lf 44533509398541) (lf 3375377) (lf 140751448309840) (lf 44533509398541)) (node (lf 855780697633505422) (lf 15033983072) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 121510062301325) (lf 8265096200508301541416) (lf 121510062301325) (lf 121510062301325)) (node (lf 16577798375) (lf 7674476113383164837896) (lf 16577798375) (lf 16577798375))) (node (node (lf 1302679) (lf 3522875) (lf 8781713122063677227050) (lf 1302679)) (node (lf 12819308711) (lf 8855301925681393827856) (lf 12819308711) (lf 12819308711)) (node (lf 132506252353741) (lf 139650460008506) (lf 132506252353741) (lf 132506252353741)) (node (lf 139104127590605) (lf 6272559594774731063308) (lf 139104127590605) (lf 139104127590605)))) (node (node (node (lf 9597689991) (lf 1675403390463279188) (lf 1153025967741452302) (lf 9597689991)) (node (lf 1400995) (lf 3178869) (lf 1400995) (lf 1400995)) (node (lf 12953575609) (lf 1008898681950502940) (lf 12953575609) (lf 12953575609)) (node (lf 104576584825608356753915930) (lf 950373879711924232) (lf 104576584825608356753915930) (lf 104576584825608356753915930))) (node (node (lf 42333143932939) (lf 9445881521099733975230) (lf 1044928582776586282) (lf 42333143932939)) (node (lf 8560118009301034123428) (lf 107215269134380) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 128106595147973) (lf 7600923336363444011038) (lf 128106595147973) (lf 128106595147973)) (node (lf 942183) (lf 1044957720103157796) (lf 942183) (lf 942183))) (node (node (lf 97317584773261) (lf 3391773) (lf 1153012775078117412) (lf 97317584773261)) (node (lf 62126769446929) (lf 7526956208386795044880) (lf 62126769446929) (lf 62126769446929)) (node (lf 61028197556239) (lf 1144016568389681196) (lf 61028197556239) (lf 61028197556239)) (node (lf 13282160193960348811304) (lf 1044923083607834632) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 119307817394313) (lf 3375433) (lf 9003074054247129382960) (lf 119307817394313)) (node (lf 171528109367336) (lf 9371873810140984098832) (lf 171528109367336) (lf 171528109367336)) (node (lf 1745107) (lf 123158187999296) (lf 1745107) (lf 1745107)) (node (lf 140203907735787) (lf 140748226920460) (lf 140203907735787) (lf 140203907735787))))) (node (node (node (node (lf 90119) (lf 62129856913489) (lf 7674638245168773726220) (lf 90119)) (node (lf 12550627467) (lf 3391829) (lf 8707908145663846449220) (lf 12550627467)) (node (lf 11585104751532957843482) (lf 8855193843688383250456) (lf 11585104751532957843482) (lf 11585104751532957843482)) (node (lf 729111) (lf 113263388508236) (lf 729111) (lf 729111))) (node (node (lf 79791760605869319544422404) (lf 2056315) (lf 1071944682177413140) (lf 79791760605869319544422404)) (node (lf 1384615) (lf 3408255) (lf 1384615) (lf 1384615)) (node (lf 1663171) (lf 927851479636181020) (lf 1663171) (lf 1663171)) (node (lf 6510321693) (lf 1004392886386851854) (lf 6510321693) (lf 6510321693))) (node (node (lf 43432789794827) (lf 3162371) (lf 1062947379332612146) (lf 43432789794827)) (node (lf 26941055082509) (lf 12885426211) (lf 26941055082509) (lf 26941055082509)) (node (lf 5167996939) (lf 11274649640) (lf 5167996939) (lf 5167996939)) (node (lf 7315726437) (lf 1071979318672736304) (lf 7315726437) (lf 7315726437))) (node (node (lf 46731190509587) (lf 3260711) (lf 1153022670682914852) (lf 46731190509587)) (node (lf 1378164161560985618) (lf 7084261372214724771856) (lf 1378164161560985618) (lf 1378164161560985618)) (node (lf 44535523123217) (lf 15033172012) (lf 44535523123217) (lf 44535523123217)) (node (lf 16040960235) (lf 7674638242969750470664) (lf 16040960235) (lf 16040960235)))) (node (node (node (lf 1597587) (lf 141303419363537) (lf 720657313769357326) (lf 1597587)) (node (lf 87421577519247) (lf 3473761) (lf 87421577519247) (lf 87421577519247)) (node (lf 69823350956091) (lf 8855355973274968883224) (lf 69823350956091) (lf 69823350956091)) (node (lf 1728663) (lf 131955220676686) (lf 1728663) (lf 1728663))) (node (node (lf 110511187435657) (lf 16846250171) (lf 765702107344224292) (lf 110511187435657)) (node (lf 57727112241161) (lf 1134996726496591896) (lf 57727112241161) (lf 57727112241161)) (node (lf 8412670172896167502018) (lf 15033171996) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 778271) (lf 122606687879206) (lf 778271) (lf 778271))) (node (node (lf 10671480967) (lf 3227913) (lf 1098982773421408318) (lf 10671480967)) (node (lf 16040583345) (lf 14227767331) (lf 16040583345) (lf 16040583345)) (node (lf 59928551661581) (lf 8265042157312772997160) (lf 59928551661581) (lf 59928551661581)) (node (lf 15906676901) (lf 140752455188542) (lf 15906676901) (lf 15906676901))) (node (node (lf 2080579607) (lf 3277107) (lf 8560226090190170095654) (lf 2080579607)) (node (lf 16443138213) (lf 1080943082922672144) (lf 16443138213) (lf 16443138213)) (node (lf 123709085573325) (lf 113262180548666) (lf 123709085573325) (lf 123709085573325)) (node (lf 62129722466349) (lf 1153035862943596552) (lf 62129722466349) (lf 62129722466349)))) (node (node (node (lf 13221568645) (lf 1990771) (lf 6789140487533087719438) (lf 13221568645)) (node (lf 864779649745617040) (lf 3244397) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 17114325179) (lf 139648178307096) (lf 17114325179) (lf 17114325179)) (node (lf 14564368585) (lf 138554572243056) (lf 14564368585) (lf 14564368585))) (node (node (lf 10403029131) (lf 16980484317) (lf 882796797167697958) (lf 10403029131)) (node (lf 97318121824393) (lf 864783491727163427) (lf 97318121824393) (lf 97318121824393)) (node (lf 8486430125394151096454) (lf 1080950779504066590) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 141302345441441) (lf 130856850292846) (lf 141302345441441) (lf 141302345441441))) (node (node (lf 10035389090457605750792) (lf 3490065) (lf 140753058922600) (lf 10035389090457605750792)) (node (lf 1071961176731336846) (lf 16107724912) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 130305886822541) (lf 123156577386536) (lf 130305886822541) (lf 130305886822541)) (node (lf 16577781927) (lf 7674485120582419595272) (lf 16577781927) (lf 16577781927))) (node (node (lf 31337759285257) (lf 3408193) (lf 7231952435987167510576) (lf 31337759285257)) (node (lf 12819259559) (lf 7527172381168909221904) (lf 12819259559) (lf 12819259559)) (node (lf 123709085524113) (lf 8855337980866691924032) (lf 123709085524113) (lf 123709085524113)) (node (lf 1135039063399416012) (lf 747685508469276684) (lf 1135039063399416012) (lf 1135039063399416012)))) (node (node (node (lf 11208351879) (lf 16980549875) (lf 8781587005880947834894) (lf 11208351879)) (node (lf 55528357437477) (lf 3309941) (lf 55528357437477) (lf 55528357437477)) (node (lf 12953526449) (lf 1144006672784883740) (lf 12953526449) (lf 12953526449)) (node (lf 2056413) (lf 1004380791624548364) (lf 2056413) (lf 2056413))) (node (node (lf 42334217707533) (lf 141304359002353) (lf 140748898172970) (lf 42334217707533)) (node (lf 1400875) (lf 1335340) (lf 1400875) (lf 1400875)) (node (lf 119311039013061) (lf 112160789856286) (lf 119311039013061) (lf 119311039013061)) (node (lf 106994141370981130044981282) (lf 1004403883113906214) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 114909770817673) (lf 3522845) (lf 7674611236765148987428) (lf 114909770817673)) (node (lf 11216124835161333661712) (lf 83572547584016) (lf 11216124835161333661712) (lf 11216124835161333661712)) (node (lf 100949364644900102929432590) (lf 927853678659469356) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 132506789388457) (lf 140748226887688) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7969822190145161576596) (lf 3539273) (lf 1153051258925187122) (lf 7969822190145161576596)) (node (lf 1581241) (lf 138548129792016) (lf 1581241) (lf 1581241)) (node (lf 1744981) (lf 139650862661696) (lf 1744981) (lf 1744981)) (node (lf 132507192058063) (lf 7010501415318493364236) (lf 132507192058063) (lf 132507192058063))))) (node (node (node (node (lf 77978150488493595035746308) (lf 62129722695729) (lf 7674701295563557027852) (lf 77978150488493595035746308)) (node (lf 10478164980977407000588) (lf 3539285) (lf 8781695128555888640080) (lf 10478164980977407000588)) (node (lf 12550824107) (lf 954846689523761176) (lf 12550824107) (lf 12550824107)) (node (lf 778263) (lf 9298167931624653324364) (lf 778263) (lf 778263))) (node (node (lf 92918464454791) (lf 8389615675) (lf 6493992585651732906004) (lf 92918464454791)) (node (lf 1368199) (lf 1597475) (lf 1368199) (lf 1368199)) (node (lf 97926681079912863791333380) (lf 1080976068271767580) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 8389369933) (lf 1004403881503293454) (lf 8389369933) (lf 8389369933))) (node (node (lf 87420906365067) (lf 3227907) (lf 855785095008075832) (lf 87420906365067)) (node (lf 11068262641749675245580) (lf 927851487487967304) (lf 11068262641749675245580) (lf 11068262641749675245580)) (node (lf 13758980235) (lf 8264979106917989695528) (lf 13758980235) (lf 13758980235)) (node (lf 7852630117) (lf 140752455090226) (lf 7852630117) (lf 7852630117))) (node (node (lf 10182981044251920580612) (lf 3195179) (lf 8781587017975575740452) (lf 10182981044251920580612)) (node (lf 1990835) (lf 9371657637358869921808) (lf 1990835) (lf 1990835)) (node (lf 53331750395977) (lf 16912449580) (lf 53331750395977) (lf 53331750395977)) (node (lf 16846282987) (lf 7674647250169005228040) (lf 16846282987) (lf 16846282987)))) (node (node (node (lf 1409359877) (lf 132507057856689) (lf 747685508603494414) (lf 1409359877)) (node (lf 8191210140627843072142) (lf 3162467) (lf 8191210140627843072142) (lf 8191210140627843072142)) (node (lf 106115691405471) (lf 8855364980474223640600) (lf 106115691405471) (lf 106115691405471)) (node (lf 2023623) (lf 123159530176596) (lf 2023623) (lf 2023623))) (node (node (lf 7379382255801213173892) (lf 14020088513050675347548) (lf 855774099891798052) (lf 7379382255801213173892)) (node (lf 31338833158153) (lf 1335324) (lf 31338833158153) (lf 31338833158153)) (node (lf 8412670172895966150788) (lf 16912449564) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1826975) (lf 122607358967856) (lf 1826975) (lf 1826975))) (node (node (lf 1187857) (lf 3244301) (lf 1062957274937262148) (lf 1187857)) (node (lf 16040419495) (lf 1135023667417153620) (lf 16040419495) (lf 16040419495)) (node (lf 100344827939109294114947084) (lf 8855355982071061905448) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 9003074085041038983332) (lf 140753059438696) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 10256524826167014998022) (lf 3211577) (lf 8707655929791062081578) (lf 10256524826167014998022)) (node (lf 16443187365) (lf 7084387473004291375120) (lf 16443187365) (lf 16443187365)) (node (lf 132505178595529) (lf 9298113878533520130106) (lf 132505178595529) (lf 132505178595529)) (node (lf 110016824881924623630630956) (lf 6051171644292049518604) (lf 110016824881924623630630956) (lf 110016824881924623630630956)))) (node (node (node (lf 11074183301) (lf 16846332147) (lf 8781388847497343172622) (lf 11074183301)) (node (lf 8265006124671624741008) (lf 3211631) (lf 8265006124671624741008) (lf 8265006124671624741008)) (node (lf 17114325151) (lf 918821190502694940) (lf 17114325151) (lf 17114325151)) (node (lf 14564270233) (lf 1004380791356112904) (lf 14564270233) (lf 14564270233))) (node (node (lf 11476787339) (lf 14093884496544902398014) (lf 1098969579281874982) (lf 11476787339)) (node (lf 97318121808009) (lf 1008913530189774888) (lf 97318121808009) (lf 97318121808009)) (node (lf 44535120437257) (lf 7084387480700872769566) (lf 44535120437257) (lf 44535120437257)) (node (lf 9445746397716005191840) (lf 17181696160) (lf 9445746397716005191840) (lf 9445746397716005191840))) (node (node (lf 97316511015053) (lf 3293461) (lf 1099009161700474990) (lf 97316511015053)) (node (lf 26941055115281) (lf 17046986878) (lf 26941055115281) (lf 26941055115281)) (node (lf 8707800064226900869260) (lf 139649252048936) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 62129454243881) (lf 738678308946083848) (lf 62129454243881) (lf 62129454243881))) (node (node (lf 10330573028832560988168) (lf 3522881) (lf 1153022671488221232) (lf 10330573028832560988168)) (node (lf 1107989974287270054) (lf 7600977371862391160848) (lf 1107989974287270054) (lf 1107989974287270054)) (node (lf 8265082710607389065360) (lf 112163071557696) (lf 8265082710607389065360) (lf 8265082710607389065360)) (node (lf 69826572574827) (lf 828750301762093068) (lf 69826572574827) (lf 69826572574827)))) (node (node (node (lf 13745036271623) (lf 16980549845) (lf 9003083042754686468110) (lf 13745036271623)) (node (lf 10773348921001831055364) (lf 3449251) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 17248559281) (lf 123151745122332) (lf 17248559281) (lf 17248559281)) (node (lf 1826971) (lf 1004396184787566604) (lf 1826971) (lf 1826971))) (node (node (lf 112709673787531) (lf 141304358904001) (lf 882802294725836848) (lf 112709673787531)) (node (lf 10994736873683535806474) (lf 139648916504620) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128106595131529) (lf 9298086841542593069086) (lf 128106595131529) (lf 128106595131529)) (node (lf 1876163) (lf 1004407181917274154) (lf 1876163) (lf 1876163))) (node (node (lf 7674638247921714299016) (lf 3473695) (lf 1153014974101405732) (lf 7674638247921714299016)) (node (lf 16174686377) (lf 756683904920027152) (lf 16174686377) (lf 16174686377)) (node (lf 8781650092566125297862) (lf 1135019264605519916) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 1080992019110461608) (lf 7674584199774221926408) (lf 1080992019110461608) (lf 1080992019110461608))) (node (node (lf 1269787) (lf 3375437) (lf 8781587028970692018232) (lf 1269787)) (node (lf 12953526425) (lf 83565836730392) (lf 12953526425) (lf 12953526425)) (node (lf 102762974726248130400632900) (lf 7822347338732888768584) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 16175194319) (lf 8781388846397831544844) (lf 16175194319) (lf 16175194319))))) (node (node (node (node (lf 1335429) (lf 13577312605488510992432) (lf 1153029266142167052) (lf 1335429)) (node (lf 1279072873654419468) (lf 3359067) (lf 1153052362060709992) (lf 1279072873654419468)) (node (lf 9224227823600260169882) (lf 8264979098121896673304) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 103367511432038938879508502) (lf 139651667968076) (lf 103367511432038938879508502) (lf 103367511432038938879508502))) (node (node (lf 110512261111943) (lf 17114833147) (lf 8707628896098669903892) (lf 110512261111943)) (node (lf 31338833174565) (lf 10939924496) (lf 31338833174565) (lf 31338833174565)) (node (lf 125907840344261) (lf 1008919572671741980) (lf 125907840344261) (lf 125907840344261)) (node (lf 15101305037) (lf 140752454795278) (lf 15101305037) (lf 15101305037))) (node (node (lf 9731956871) (lf 3293443) (lf 1062950677867495480) (lf 9731956871)) (node (lf 11879669927) (lf 13691543628) (lf 11879669927) (lf 11879669927)) (node (lf 1679437) (lf 9371783751342576058408) (lf 1679437) (lf 1679437)) (node (lf 7852564517) (lf 1044957721445335096) (lf 7852564517) (lf 7852564517))) (node (node (lf 14295408787) (lf 3326251) (lf 8781695104366632828964) (lf 14295408787)) (node (lf 16308986035) (lf 8855193839290336739344) (lf 16308986035) (lf 16308986035)) (node (lf 53331750395921) (lf 7600923351756606799930) (lf 53331750395921) (lf 53331750395921)) (node (lf 15772246187) (lf 7674701293364533772296) (lf 15772246187) (lf 15772246187)))) (node (node (node (lf 2483134469) (lf 141303419314353) (lf 855771899660582926) (lf 2483134469)) (node (lf 123705863954585) (lf 3342691) (lf 123705863954585) (lf 123705863954585)) (node (lf 17114341567) (lf 116558433779736) (lf 17114341567) (lf 17114341567)) (node (lf 1777753) (lf 9298239993616737894484) (lf 1777753) (lf 1777753))) (node (node (lf 7379454317793767399556) (lf 14020088513050675347548) (lf 1062939682751217700) (lf 7379454317793767399556)) (node (lf 57728186064937) (lf 138546787147804) (lf 57728186064937) (lf 57728186064937)) (node (lf 4899528711) (lf 7084306415907579953182) (lf 4899528711) (lf 4899528711)) (node (lf 1585320401457348696) (lf 116011228725310) (lf 1585320401457348696) (lf 1585320401457348696))) (node (node (lf 44531361898505) (lf 3211535) (lf 1044949473497514064) (lf 44531361898505)) (node (lf 12819161231) (lf 1080987068958376032) (lf 12819161231) (lf 12819161231)) (node (lf 112713566560397) (lf 8265069178910537269288) (lf 112713566560397) (lf 112713566560397)) (node (lf 7047274567) (lf 720652915320127496) (lf 7047274567) (lf 7047274567))) (node (node (lf 1253527) (lf 3359035) (lf 8707718980185845383210) (lf 1253527)) (node (lf 2007189) (lf 7379562399781945344016) (lf 2007189) (lf 2007189)) (node (lf 132505178595473) (lf 9371954898024021098554) (lf 132505178595473) (lf 132505178595473)) (node (lf 139104127639757) (lf 8559928838321111941132) (lf 139104127639757) (lf 139104127639757)))) (node (node (node (lf 1105927) (lf 2007157) (lf 8781397854696597929998) (lf 1105927)) (node (lf 352291) (lf 3408241) (lf 352291) (lf 352291)) (node (lf 1441187619047669808) (lf 1134993975837704220) (lf 1441187619047669808) (lf 1441187619047669808)) (node (lf 761883) (lf 950356287525617672) (lf 761883) (lf 761883))) (node (node (lf 7453250302387237781643) (lf 141304358985967) (lf 828755800662409258) (lf 7453250302387237781643)) (node (lf 101716705222793) (lf 13087604776) (lf 101716705222793) (lf 101716705222793)) (node (lf 99135164195684672269221896) (lf 102265185058846) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 876645) (lf 1004403882979688484) (lf 876645) (lf 876645))) (node (node (lf 114909770817679) (lf 3408153) (lf 6789149506826970382372) (lf 114909770817679)) (node (lf 62125695672337) (lf 5829855753602429288464) (lf 62125695672337) (lf 62125695672337)) (node (lf 1695823) (lf 954865381221548076) (lf 1695823) (lf 1695823)) (node (lf 13282160193960349040712) (lf 801728703729385480) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 88520954912905) (lf 3227973) (lf 1153029268558086192) (lf 88520954912905)) (node (lf 1107989973884518550) (lf 9371864802941729341456) (lf 1107989973884518550) (lf 1107989973884518550)) (node (lf 8855446076609772716176) (lf 113262583201856) (lf 8855446076609772716176) (lf 8855446076609772716176)) (node (lf 69826438324303) (lf 1044923083876270092) (lf 69826438324303) (lf 69826438324303)))) (node (node (node (lf 22541129293829) (lf 8523800691) (lf 792721505279934484) (lf 22541129293829)) (node (lf 15369281669) (lf 3391869) (lf 15369281669) (lf 15369281669)) (node (lf 141300197695649) (lf 139646432804892) (lf 141300197695649) (lf 141300197695649)) (node (lf 2056395) (lf 950363984375562252) (lf 2056395) (lf 2056395))) (node (node (lf 918813498284261508) (lf 141304224555201) (lf 1071953479075741744) (lf 918813498284261508)) (node (lf 15772115115) (lf 1008913531397734458) (lf 15772115115) (lf 15772115115)) (node (lf 8560262142083443769540) (lf 9298113863140357341214) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 1892547) (lf 1004403883784994864) (lf 1892547) (lf 1892547))) (node (node (lf 1204243) (lf 3195173) (lf 8707655926492527198244) (lf 1204243)) (node (lf 106114751733905) (lf 900799095143366672) (lf 106114751733905) (lf 106114751733905)) (node (lf 8781650092016033906830) (lf 13825065004) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 1080992018976014504) (lf 6494001586253917896712) (lf 1080992018976014504) (lf 1080992018976014504))) (node (node (lf 3959660571) (lf 3359055) (lf 8707800055974254477374) (lf 3959660571)) (node (lf 12416524441) (lf 1143997876691763224) (lf 12416524441) (lf 12416524441)) (node (lf 9003002018649834406084) (lf 116561655005256) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 140203773452495) (lf 6789167508031340363788) (lf 140203773452495) (lf 140203773452495)))))) (node (node (node (node (node (lf 155653) (lf 62129856946281) (lf 1153014972490792972) (lf 155653)) (node (lf 10671579275) (lf 3539279) (lf 1153052359242137662) (lf 10671579275)) (node (lf 67624193450027) (lf 9371657641756916432920) (lf 67624193450027) (lf 67624193450027)) (node (lf 729171) (lf 138551887888456) (lf 729171) (lf 729171))) (node (node (lf 79790579942186610048679940) (lf 17114783975) (lf 936836693356052500) (lf 79790579942186610048679940)) (node (lf 10847144904496058220550) (lf 3539325) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 614467) (lf 927847081589604380) (lf 614467) (lf 614467)) (node (lf 6510321749) (lf 140752454778892) (lf 6510321749) (lf 6510321749))) (node (node (lf 43431850270731) (lf 9482770506746634698944) (lf 882803394237464626) (lf 43431850270731)) (node (lf 24741897609229) (lf 900825489529700416) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 9298239963929923944478) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 1990851) (lf 1004417077924724784) (lf 1990851) (lf 1990851))) (node (node (lf 7748434236364146507923) (lf 3162407) (lf 8560118002699601379364) (lf 7748434236364146507923)) (node (lf 1466419) (lf 1134986279256293392) (lf 1466419) (lf 1466419)) (node (lf 44535523155985) (lf 14227767340) (lf 44535523155985) (lf 44535523155985)) (node (lf 7449960523) (lf 1153012773199069192) (lf 7449960523) (lf 7449960523)))) (node (node (node (lf 1204363) (lf 132507192107185) (lf 8707908114877520871436) (lf 1204363)) (node (lf 10551960982613777367054) (lf 3375457) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 16913006778) (lf 105563317338136) (lf 16913006778) (lf 16913006778)) (node (lf 1777815) (lf 9298113889528636407886) (lf 1777815) (lf 1777815))) (node (node (lf 110511187370117) (lf 17114816747) (lf 1153029266679037972) (lf 110511187370117)) (node (lf 57727649128487) (lf 10939990040) (lf 57727649128487) (lf 57727649128487)) (node (lf 117111747289221) (lf 1080980466318344220) (lf 117111747289221) (lf 117111747289221)) (node (lf 794719) (lf 140752454844436) (lf 794719) (lf 794719))) (node (node (lf 10671480971) (lf 3547567) (lf 1044939577892864062) (lf 10671480971)) (node (lf 11879637135) (lf 1008922877850550356) (lf 11879637135) (lf 11879637135)) (node (lf 59928820162629) (lf 105564391079976) (lf 59928820162629) (lf 59928820162629)) (node (lf 15638241445) (lf 1062972120357503038) (lf 15638241445) (lf 15638241445))) (node (node (lf 954846693886673028) (lf 3162419) (lf 8560081975002093977638) (lf 954846693886673028)) (node (lf 1466517) (lf 864770297587662864) (lf 1466517) (lf 1466517)) (node (lf 62128917192721) (lf 112162668904506) (lf 62128917192721) (lf 62128917192721)) (node (lf 62129722662989) (lf 8707800026287440527368) (lf 62129722662989) (lf 62129722662989)))) (node (node (node (lf 9463472261) (lf 9445818464107209818288) (lf 6125057700878335901710) (lf 9463472261)) (node (lf 123705863905425) (lf 3342697) (lf 123705863905425) (lf 123705863905425)) (node (lf 12819325087) (lf 131951596797976) (lf 12819325087) (lf 12819325087)) (node (lf 6510288921) (lf 131956428636256) (lf 6510288921) (lf 6510288921))) (node (node (lf 2885804043) (lf 17249050861) (lf 792724804620124198) (lf 2885804043)) (node (lf 92919941079177) (lf 13087522846) (lf 92919941079177) (lf 92919941079177)) (node (lf 13490512007) (lf 837756396002181150) (lf 13490512007) (lf 13490512007)) (node (lf 141302345474209) (lf 127558315409512) (lf 141302345474209) (lf 141302345474209))) (node (node (lf 10035244958226898321416) (lf 3408145) (lf 1062977066146562152) (lf 10035244958226898321416)) (node (lf 1071961176731369638) (lf 16107044899) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 130306155323533) (lf 116559507521576) (lf 130306155323533) (lf 130306155323533)) (node (lf 15638257863) (lf 8707493781512778776584) (lf 15638257863) (lf 15638257863))) (node (node (lf 1237127) (lf 3162431) (lf 9003074050948594499626) (lf 1237127)) (node (lf 16577454265) (lf 105562780467216) (lf 16577454265) (lf 16577454265)) (node (lf 123709085556881) (lf 7527172407557188288576) (lf 123709085556881) (lf 123709085556881)) (node (lf 9298240007368016167116) (lf 6493920523659648335884) (lf 9298240007368016167116) (lf 9298240007368016167116)))) (node (node (node (lf 10134560903) (lf 13724936101522781798484) (lf 8781532962685419290638) (lf 10134560903)) (node (lf 1466531) (lf 3195253) (lf 1466531) (lf 1466531)) (node (lf 12953575601) (lf 1080956277062172700) (lf 12953575601) (lf 12953575601)) (node (lf 1827037) (lf 1004417075240370184) (lf 1827037) (lf 1827037))) (node (node (lf 15944059559941) (lf 9445881521099197104318) (lf 1062942981286101034) (lf 15944059559941)) (node (lf 8560118005452542083208) (lf 112161125400620) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 110514274869385) (lf 105563719991326) (lf 110514274869385) (lf 110514274869385)) (node (lf 942187) (lf 1071979317867429924) (lf 942187) (lf 942187))) (node (node (lf 114909770817677) (lf 3440925) (lf 6494019616045590200356) (lf 114909770817677)) (node (lf 11215908654132547092496) (lf 7600743184681767469072) (lf 11215908654132547092496) (lf 11215908654132547092496)) (node (lf 100949364644900102929465414) (lf 1080969471201902636) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13282160193960214593576) (lf 1062937482117349384) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 119309428007049) (lf 3408201) (lf 1153051258790969392) (lf 119309428007049)) (node (lf 171528109367320) (lf 116557896908816) (lf 171528109367320) (lf 171528109367320)) (node (lf 1728707) (lf 131954281152576) (lf 1728707) (lf 1728707)) (node (lf 132507192090831) (lf 6272631652368769122316) (lf 132507192090831) (lf 132507192090831))))) (node (node (node (node (lf 155655) (lf 62129856913457) (lf 8707655913298387664908) (lf 155655)) (node (lf 837756402512576650) (lf 3424597) (lf 8781713136357328388164) (lf 837756402512576650)) (node (lf 11585104749883086422042) (lf 92369177608216) (lf 11585104749883086422042) (lf 11585104749883086422042)) (node (lf 680007) (lf 116561923440716) (lf 680007) (lf 680007))) (node (node (lf 79791760605869320014209030) (lf 8523849851) (lf 1098966279941685268) (lf 79791760605869320014209030)) (node (lf 11342766215) (lf 3473791) (lf 11342766215) (lf 11342766215)) (node (lf 1613893) (lf 13422362652) (lf 1613893) (lf 1613893)) (node (lf 6241820749) (lf 1004393985898496014) (lf 6241820749) (lf 6241820749))) (node (node (lf 43432789794823) (lf 3187075) (lf 1071954578587369522) (lf 43432789794823)) (node (lf 59926672416805) (lf 12886237248) (lf 59926672416805) (lf 59926672416805)) (node (lf 99740291179273090748661770) (lf 7084387486198430908456) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 7852597349) (lf 1099000916437008432) (lf 7852597349) (lf 7852597349))) (node (node (lf 15944596496389) (lf 3309863) (lf 8707718976887310499876) (lf 15944596496389)) (node (lf 11289920815357025861650) (lf 7526983229984559317008) (lf 11289920815357025861650) (lf 11289920815357025861650)) (node (lf 62128917192783) (lf 16107044908) (lf 62128917192783) (lf 62128917192783)) (node (lf 16846266603) (lf 8560081958509419560968) (lf 16846266603) (lf 16846266603)))) (node (node (node (lf 7158066364012550996100) (lf 141303419363505) (lf 6051198666989325418510) (lf 7158066364012550996100)) (node (lf 8191075032088930599054) (lf 3490145) (lf 8191075032088930599054) (lf 8191075032088930599054)) (node (lf 69823350956063) (lf 112160387203096) (lf 69823350956063) (lf 69823350956063)) (node (lf 1827015) (lf 138552290541646) (lf 1827015) (lf 1827015))) (node (node (lf 110512261177481) (lf 9372081034555501134010) (lf 792723705108496420) (lf 110512261177481)) (node (lf 31339370061861) (lf 107213658325020) (lf 31339370061861) (lf 31339370061861)) (node (lf 7822338331541218279556) (lf 16107044892) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1843423) (lf 116009886548010) (lf 1843423) (lf 1843423))) (node (node (lf 13892706439) (lf 3293449) (lf 140750240350270) (lf 13892706439)) (node (lf 16040468623) (lf 14228414548) (lf 16040468623) (lf 16040468623)) (node (lf 100344827939109294114947140) (lf 109962437656616) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16443547845) (lf 1099000917779185732) (lf 16443547845) (lf 16443547845))) (node (node (lf 1677910023) (lf 3309875) (lf 8781695105466144456742) (lf 1677910023)) (node (lf 1515685) (lf 9664036880) (lf 1515685) (lf 1515685)) (node (lf 132505178595533) (lf 8265096210403906191418) (lf 132505178595533) (lf 132505178595533)) (node (lf 68726792429613) (lf 8781695088973470040072) (lf 68726792429613) (lf 68726792429613)))) (node (node (node (lf 10000375941) (lf 8255348851) (lf 7674584203072756809742) (lf 10000375941)) (node (lf 1008894837821472912) (lf 3309933) (lf 1008894837821472912) (lf 1008894837821472912)) (node (lf 140200551866527) (lf 756691601501437980) (lf 140200551866527) (lf 140200551866527)) (node (lf 14564368537) (lf 139654083887216) (lf 14564368537) (lf 14564368537))) (node (node (lf 11476770955) (lf 9445872513900345131228) (lf 936839992696242214) (lf 11476770955)) (node (lf 128104984289447) (lf 864783498371137576) (lf 128104984289447) (lf 128104984289447)) (node (lf 1646665) (lf 10603560990) (lf 1646665) (lf 1646665)) (node (lf 141302345375905) (lf 134155385176180) (lf 141302345375905) (lf 141302345375905))) (node (node (lf 10035389090457605734408) (lf 3522833) (lf 1071986464424575084) (lf 10035389090457605734408)) (node (lf 1071961176328683662) (lf 16912769148) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 130306960629901) (lf 9298167911833444024360) (lf 130306960629901) (lf 130306960629901)) (node (lf 15503777959) (lf 8781289765007005958152) (lf 15503777959) (lf 15503777959))) (node (node (lf 10330428896601853558792) (lf 3440961) (lf 7674674293757002055728) (lf 10330428896601853558792)) (node (lf 12819161239) (lf 7600959357463881646096) (lf 12819161239) (lf 12819161239)) (node (lf 132505178546321) (lf 109964048269376) (lf 132505178546321) (lf 132505178546321)) (node (lf 1135037413930598604) (lf 765699906978791436) (lf 1135037413930598604) (lf 1135037413930598604)))) (node (node (node (lf 13355835527) (lf 16443662549) (lf 8707908115977032499214) (lf 13355835527)) (node (lf 10773096719422698307588) (lf 3342709) (lf 10773096719422698307588) (lf 10773096719422698307588)) (node (lf 12953526433) (lf 102258474057756) (lf 12953526433) (lf 12953526433)) (node (lf 1810587) (lf 87970326142988) (lf 1810587) (lf 1810587))) (node (node (lf 42333143932933) (lf 141304359002337) (lf 801737501433020464) (lf 42333143932933)) (node (lf 32438613270539) (lf 548908) (lf 32438613270539) (lf 32438613270539)) (node (lf 128107132035269) (lf 9298077834343338311710) (lf 128107132035269) (lf 128107132035269)) (node (lf 1892581) (lf 1004407181648838694) (lf 1892581) (lf 1892581))) (node (node (lf 114910844559497) (lf 3359007) (lf 8707628904894762926116) (lf 114910844559497)) (node (lf 11216124835161333628944) (lf 9297843639466133225488) (lf 11216124835161333628944) (lf 11216124835161333628944)) (node (lf 100949364644899552838074382) (lf 954875276826345516) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 128108474212521) (lf 6125057697579801018376) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7969822186296669536392) (lf 3244363) (lf 8707718987882426777656) (lf 7969822186296669536392)) (node (lf 1515689) (lf 139647641436176) (lf 1515689) (lf 1515689)) (node (lf 64327403610133) (lf 7600977402648716738632) (lf 64327403610133) (lf 64327403610133)) (node (lf 16175194343) (lf 7674584201973245181964) (lf 16175194343) (lf 16175194343))))) (node (node (node (node (lf 1106053) (lf 62129722499121) (lf 8707718963693170966540) (lf 1106053)) (node (lf 1279072873654468628) (lf 3359063) (lf 8781713142954398154832) (lf 1279072873654468628)) (node (lf 16845856947) (lf 1008889885857513496) (lf 16845856947) (lf 16845856947)) (node (lf 974919) (lf 131955086458956) (lf 974919) (lf 974919))) (node (node (lf 110510650499207) (lf 8523833459) (lf 7674584206371291693076) (lf 110510650499207)) (node (lf 1892519) (lf 864780748316999696) (lf 1892519) (lf 1892519)) (node (lf 97926681115941660810297348) (lf 13690830876) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 6241755165) (lf 1004407180038225934) (lf 6241755165) (lf 6241755165))) (node (node (lf 9731956875) (lf 3252619) (lf 882806692772347960) (lf 9731956875)) (node (lf 11068532859376786292772) (lf 13423108168) (lf 11068532859376786292772) (lf 11068532859376786292772)) (node (lf 15772278987) (lf 8855274917277769089064) (lf 15772278987) (lf 15772278987)) (node (lf 7315693637) (lf 1004407182856798264) (lf 7315693637) (lf 7315693637))) (node (node (lf 10182981046450943836164) (lf 3244331) (lf 9002947946860493013028) (lf 10182981046450943836164)) (node (lf 12550824083) (lf 6862945479326081286160) (lf 12550824083) (lf 12550824083)) (node (lf 62127843418185) (lf 17046683692) (lf 62127843418185) (lf 62127843418185)) (node (lf 16040943819) (lf 7674674271766769500168) (lf 16040943819) (lf 16040943819)))) (node (node (node (lf 2483101701) (lf 141303419347153) (lf 765699907113009166) (lf 2483101701)) (node (lf 8191210140077751713934) (lf 3195235) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 140200686117051) (lf 113259898847256) (lf 140200686117051) (lf 140200686117051)) (node (lf 1630359) (lf 9298167936022699835476) (lf 1630359) (lf 1630359))) (node (node (lf 7379454313395251101828) (lf 1711436586065756268) (lf 882795697656070180) (lf 7379454313395251101828)) (node (lf 57728185999397) (lf 548892) (lf 57728185999397) (lf 57728185999397)) (node (lf 1630279) (lf 17046683676) (lf 1630279) (lf 1630279)) (node (lf 1843297) (lf 122607493185586) (lf 1843297) (lf 1843297))) (node (node (lf 9346855575561) (lf 3293453) (lf 1071964474192019524) (lf 9346855575561)) (node (lf 12819193999) (lf 1144030862041055267) (lf 12819193999) (lf 12819193999)) (node (lf 100344827939107644646129676) (lf 112161460944936) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 1892455) (lf 1099008066416705644) (lf 1892455) (lf 1892455))) (node (node (lf 10268893331) (lf 3227961) (lf 9002803834970951778346) (lf 10268893331)) (node (lf 16443187349) (lf 7527109330774125920272) (lf 16443187349) (lf 16443187349)) (node (lf 114912858284177) (lf 9371900854828492554298) (lf 114912858284177) (lf 114912858284177)) (node (lf 110016382146554406048989228) (lf 6124958620587021942796) (lf 110016382146554406048989228) (lf 110016382146554406048989228)))) (node (node (node (lf 13221666949) (lf 16577880243) (lf 9002749776382260445198) (lf 13221666949)) (node (lf 1008911880453030032) (lf 3285391) (lf 1008911880453030032) (lf 1008911880453030032)) (node (lf 17114325151) (lf 927828389891653660) (lf 17114325151) (lf 17114325151)) (node (lf 1008925627771322520) (lf 122606285029384) (lf 1008925627771322520) (lf 1008925627771322520))) (node (node (lf 13624270987) (lf 14093884496544365527102) (lf 140748629737510) (lf 13624270987)) (node (lf 128104984289445) (lf 11274616867) (lf 128104984289445) (lf 128104984289445)) (node (lf 57729259970569) (lf 7527109338470707314718) (lf 57729259970569) (lf 57729259970569)) (node (lf 9445746397716005126304) (lf 1004393987374891044) (lf 9445746397716005126304) (lf 9445746397716005126304))) (node (node (lf 88520417992841) (lf 3326229) (lf 140753461575790) (lf 88520417992841)) (node (lf 62125695672361) (lf 17046683715) (lf 62125695672361) (lf 62125695672361)) (node (lf 8707854109071898132620) (lf 900822184887795756) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 62129454227529) (lf 747685508200841224) (lf 62129454227529) (lf 62129454227529))) (node (node (lf 10330573028832560971784) (lf 3547567) (lf 8707718983484380266544) (lf 10330573028832560971784)) (node (lf 1107989974287270038) (lf 8855355968876922372112) (lf 1107989974287270038) (lf 1107989974287270038)) (node (lf 8855378520966094717072) (lf 9298077853035035983936) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 62129856929871) (lf 855771899526365196) (lf 62129856929871) (lf 62129856929871)))) (node (node (node (lf 22541129293831) (lf 16443547861) (lf 738678309751390228) (lf 22541129293831)) (node (lf 10773348923200854310916) (lf 3187075) (lf 10773348923200854310916) (lf 10773348923200854310916)) (node (lf 17248559265) (lf 131948911886364) (lf 17248559265) (lf 17248559265)) (node (lf 1728715) (lf 792710505801580556) (lf 1728715) (lf 1728715))) (node (node (lf 112709673787525) (lf 141304358772929) (lf 936845490254381104) (lf 112709673787525)) (node (lf 90068884532266470469812234) (lf 139646432993324) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 128107668971721) (lf 8265096195010743402526) (lf 128107668971721) (lf 128107668971721)) (node (lf 1876131) (lf 1004417077522071594) (lf 1876131) (lf 1876131))) (node (node (lf 7674638256168252850316) (lf 3490079) (lf 6789194542823244169252) (lf 7674638256168252850316)) (node (lf 12953460881) (lf 79167790219280) (lf 12953460881) (lf 12953460881)) (node (lf 8191291231262545068174) (lf 1144026463994478636) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 8855486620552901755048) (lf 8560027915313891016712) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 2080612379) (lf 3391821) (lf 1153051259327840312) (lf 2080612379)) (node (lf 12416524441) (lf 918817891967795224) (lf 12416524441) (lf 12416524441)) (node (lf 102762089264516544363790356) (lf 8855365006862502707272) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 140203773485263) (lf 1153011673955860492) (lf 140203773485263) (lf 140203773485263))))) (node (node (node (node (lf 1597573) (lf 13577312605488510795824) (lf 8560226075896518934540) (lf 1597573)) (node (lf 1302559) (lf 3391835) (lf 1302559) (lf 1302559)) (node (lf 1581243) (lf 102264782405656) (lf 1581243) (lf 1581243)) (node (lf 1777875) (lf 9372081008709192351820) (lf 1777875) (lf 1777875))) (node (node (lf 84122371432581) (lf 16980599027) (lf 8707655917696434176020) (lf 84122371432581)) (node (lf 22542605918217) (lf 9664225296) (lf 22542605918217) (lf 22542605918217)) (node (lf 112713432342661) (lf 1080977167783411740) (lf 112713432342661) (lf 112713432342661)) (node (lf 16980386013) (lf 116009215361044) (lf 16980386013) (lf 16980386013))) (node (node (lf 113809185431687) (lf 3318163) (lf 1098979474886524984) (lf 113809185431687)) (node (lf 12819243179) (lf 13691805772) (lf 12819243179) (lf 12819243179)) (node (lf 44535388921925) (lf 7379562412976084877352) (lf 44535388921925) (lf 44535388921925)) (node (lf 6778560549) (lf 1062972119954849848) (lf 6778560549) (lf 6778560549))) (node (node (lf 10268876933) (lf 3457325) (lf 8781713118765142343716) (lf 10268876933)) (node (lf 1515699) (lf 92368640737296) (lf 1515699) (lf 1515699)) (node (lf 62127843418129) (lf 8855301948771138011194) (lf 62127843418129) (lf 62127843418129)) (node (lf 9224444023324234301610) (lf 1153025967338799112) (lf 9224444023324234301610) (lf 9224444023324234301610)))) (node (node (node (lf 4630618117) (lf 132506789224625) (lf 1044923084010487822) (lf 4630618117)) (node (lf 106113677910161) (lf 3178857) (lf 106113677910161) (lf 106113677910161)) (node (lf 12953575583) (lf 9298113859841822457880) (lf 12953575583) (lf 12953575583)) (node (lf 6510288981) (lf 9372026969911710318676) (lf 6510288981) (lf 6510288981))) (node (node (lf 1138699) (lf 1711436585663037532) (lf 1071946882005975076) (lf 1138699)) (node (lf 57727649128457) (lf 878294296917508126) (lf 57727649128457) (lf 57727649128457)) (node (lf 6912860231) (lf 7600815249972386922526) (lf 6912860231) (lf 6912860231)) (node (lf 1585320401457348688) (lf 122608298491966) (lf 1585320401457348688) (lf 1585320401457348688))) (node (node (lf 44533509398543) (lf 3244303) (lf 1062963872007028816) (lf 44533509398543)) (node (lf 16040583335) (lf 15033172003) (lf 16040583335) (lf 16040583335)) (node (lf 130305886871693) (lf 8855364989270316662824) (lf 130305886871693) (lf 130305886871693)) (node (lf 7047274535) (lf 6051162634893771505672) (lf 7047274535) (lf 7047274535))) (node (node (lf 10671546515) (lf 3391803) (lf 8560226092389193351210) (lf 10671546515)) (node (lf 16443023509) (lf 7527136352371890192400) (lf 16443023509) (lf 16443023509)) (node (lf 123709085556937) (lf 131953878499386) (lf 123709085556937) (lf 123709085556937)) (node (lf 139104396091621) (lf 8707502790911056789516) (lf 139104396091621) (lf 139104396091621)))) (node (node (node (lf 1006706695) (lf 68727329415253) (lf 7674611224670521081870) (lf 1006706695)) (node (lf 417827) (lf 3457393) (lf 417827) (lf 417827)) (node (lf 175926223028280) (lf 918826688060915740) (lf 175926223028280) (lf 175926223028280)) (node (lf 1007691) (lf 1004399483054063624) (lf 1007691) (lf 1007691))) (node (node (lf 1155085) (lf 141304358953199) (lf 855777398426681386) (lf 1155085)) (node (lf 128105521225897) (lf 1144021519011135528) (lf 128105521225897) (lf 128105521225897)) (node (lf 99135754527523827993837576) (lf 9297996769550045495326) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 942181) (lf 1004407181514620964) (lf 942181) (lf 942181))) (node (node (lf 88520417976457) (lf 3424537) (lf 7674593222366639472676) (lf 88520417976457)) (node (lf 35737416572945) (lf 684626311150501904) (lf 35737416572945) (lf 35737416572945)) (node (lf 61028331806795) (lf 1008908577555300396) (lf 61028331806795) (lf 61028331806795)) (node (lf 13282160193960349040680) (lf 828750301493657608) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 101715631349909) (lf 3260741) (lf 1153035865627951152) (lf 101715631349909)) (node (lf 1515577) (lf 8265069165716397735952) (lf 1515577) (lf 1515577)) (node (lf 696403) (lf 8855392024062220468288) (lf 696403) (lf 696403)) (node (lf 69826438291535) (lf 1062937482385784844) (lf 69826438291535) (lf 69826438291535)))) (node (node (node (lf 22541666230281) (lf 8523800679) (lf 801728704534691860) (lf 22541666230281)) (node (lf 1026913085091496068) (lf 3416479) (lf 1026913085091496068) (lf 1026913085091496068)) (node (lf 141300197630113) (lf 918836583665713180) (lf 141300197630113) (lf 141300197630113)) (node (lf 1663131) (lf 1004407179904008204) (lf 1663131) (lf 1663131))) (node (node (lf 112159850864778) (lf 141303419248833) (lf 1098975076840013872) (lf 112159850864778)) (node (lf 1053944578863022218) (lf 12482723875) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 7969930299079227113608) (lf 9371900839435329765406) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 1892515) (lf 1004407182319927344) (lf 1892515) (lf 1892515))) (node (node (lf 1543675923) (lf 3227941) (lf 9002803831672416895012) (lf 1543675923)) (node (lf 132504104607913) (lf 927820693310242832) (lf 132504104607913) (lf 132504104607913)) (node (lf 1712209) (lf 1135020364117164076) (lf 1712209) (lf 1712209)) (node (lf 1925227) (lf 6789149491433807593480) (lf 1925227) (lf 1925227))) (node (node (lf 2080595987) (lf 3408207) (lf 8781587032269226901566) (lf 2080595987)) (node (lf 1531963) (lf 711652306961285144) (lf 1531963) (lf 1531963)) (node (lf 8117540287063797563540) (lf 9298113886230101524552) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 17114718439) (lf 7010528436916257636364) (lf 17114718439) (lf 17114718439)))))) (node (node (node (node (node (lf 286725) (lf 62129856946257) (lf 6789194529629104635916) (lf 286725)) (node (lf 12550660251) (lf 3244369) (lf 8707800059272789360708) (lf 12550660251)) (node (lf 11584834533905444192282) (lf 7084306412609045069848) (lf 11584834533905444192282) (lf 11584834533905444192282)) (node (lf 729159) (lf 139651399532616) (lf 729159) (lf 729159))) (node (node (lf 79791760533807327459983364) (lf 2089207) (lf 1044923084413141012) (lf 79791760533807327459983364)) (node (lf 10847144904496058220550) (lf 3359103) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 1614019) (lf 954868679756480540) (lf 1614019) (lf 1614019)) (node (lf 6510321741) (lf 122606285078542) (lf 6510321741) (lf 6510321741))) (node (node (lf 43431850270727) (lf 1157564758318907584) (lf 936846589766008882) (lf 43431850270727)) (node (lf 59926403964965) (lf 954868685058244672) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 138549069316126) (lf 1663051) (lf 1663051)) (node (lf 8929278100447367282850) (lf 1044957720908464176) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 1220629) (lf 3211559) (lf 8707691955289546227748) (lf 1220629)) (node (lf 1378133375235407890) (lf 1143993478645252112) (lf 1378133375235407890) (lf 1378133375235407890)) (node (lf 53331750412361) (lf 1144030862041055276) (lf 53331750412361) (lf 53331750412361)) (node (lf 7449960491) (lf 7674611221371986198536) (lf 7449960491) (lf 7449960491)))) (node (node (node (lf 1335435) (lf 141303419363561) (lf 9003074034455920082956) (lf 1335435)) (node (lf 86441664369572064459407374) (lf 3408225) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 1564735) (lf 8265042148516679974936) (lf 1564735) (lf 1564735)) (node (lf 1728711) (lf 9371900865823608832078) (lf 1728711) (lf 1728711))) (node (node (lf 110512261111941) (lf 17114816699) (lf 8707800032884510294036) (lf 110512261111941)) (node (lf 31338833174537) (lf 10201096216) (lf 31338833174537) (lf 31338833174537)) (node (lf 125907840311429) (lf 14227767324) (lf 125907840311429) (lf 125907840311429)) (node (lf 778319) (lf 116009483894820) (lf 778319) (lf 778319))) (node (node (lf 113810124955787) (lf 3178761) (lf 1062953976402378814) (lf 113810124955787)) (node (lf 16040468647) (lf 1080980466318344227) (lf 16040468647) (lf 16040468647)) (node (lf 44535388872717) (lf 9298023796645367906344) (lf 44535388872717) (lf 44535388872717)) (node (lf 16443613413) (lf 1071979319612260414) (lf 16443613413) (lf 16443613413))) (node (node (lf 1237015) (lf 3195187) (lf 8560118003799113007142) (lf 1237015)) (node (lf 2007219) (lf 918813493921415184) (lf 2007219) (lf 2007219)) (node (lf 101553901283135817486237712) (lf 9298077849736501100602) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 68727060930637) (lf 8781587002582412951560) (lf 68727060930637) (lf 68727060930637)))) (node (node (node (lf 10000343173) (lf 9445818464106941382832) (lf 6272631653468280750094) (lf 10000343173)) (node (lf 123708011454617) (lf 3178861) (lf 123708011454617) (lf 123708011454617)) (node (lf 17114325179) (lf 9298239960631389061144) (lf 17114325179) (lf 17114325179)) (node (lf 5973286937) (lf 138553498501216) (lf 5973286937) (lf 5973286937))) (node (node (lf 5033517067) (lf 17249050845) (lf 801732003874881574) (lf 5033517067)) (node (lf 128104447402149) (lf 1134996726899245086) (lf 128104447402149) (lf 128104447402149)) (node (lf 15503843527) (lf 918821190502809630) (lf 15503843527) (lf 15503843527)) (node (lf 141302345441489) (lf 129756533358700) (lf 141302345441489) (lf 141302345441489))) (node (node (lf 10035389073414974177288) (lf 3440913) (lf 1071984265401319528) (lf 10035389073414974177288)) (node (lf 1071953479747289230) (lf 16107462768) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 130306960629957) (lf 9298113868637915480104) (lf 130306960629957) (lf 130306960629957)) (node (lf 15638257831) (lf 1152998479547695112) (lf 15638257831) (lf 15638257831))) (node (node (lf 1253401) (lf 3350935) (lf 7010564485504485965872) (lf 1253401)) (node (lf 12416508055) (lf 9298023783451228373008) (lf 12416508055) (lf 12416508055)) (node (lf 132505178579089) (lf 7600959383852160712768) (lf 132505178579089) (lf 132505178579089)) (node (lf 1135039063399416036) (lf 8707529812508821061644) (lf 1135039063399416036) (lf 1135039063399416036)))) (node (node (node (lf 11208302727) (lf 1675407238955302996) (lf 8560226076996030562318) (lf 11208302727)) (node (lf 1351717) (lf 3228021) (lf 1351717) (lf 1351717)) (node (lf 12953575585) (lf 11274616860) (lf 12953575585) (lf 12953575585)) (node (lf 1810643) (lf 140751649439752) (lf 1810643) (lf 1810643))) (node (node (lf 24740957921293) (lf 9445881518900173848766) (lf 1071950180540858410) (lf 24740957921293)) (node (lf 8560118009301034123400) (lf 112163272884268) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 128107132035271) (lf 109961766567966) (lf 128107132035271) (lf 128107132035271)) (node (lf 876611) (lf 140752454975524) (lf 876611) (lf 876611))) (node (node (lf 114910844559501) (lf 3473693) (lf 6789167521225479897124) (lf 114910844559501)) (node (lf 11216124835161333661736) (lf 8264825971336519286800) (lf 11216124835161333661736) (lf 11216124835161333661736)) (node (lf 100948774286038799349235726) (lf 12885426220) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 132506789404873) (lf 1071944681372106760) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 6789122479188201341064) (lf 3424585) (lf 1153052358302613552) (lf 6789122479188201341064)) (node (lf 171527639466008) (lf 123154966773776) (lf 171527639466008) (lf 171527639466008)) (node (lf 1990867) (lf 9298239982621621616704) (lf 1990867) (lf 1990867)) (node (lf 16175194347) (lf 6493992581253686394892) (lf 16175194347) (lf 16175194347))))) (node (node (node (node (lf 155659) (lf 62129856716849) (lf 1153018271025725452) (lf 155659)) (node (lf 15944730714125) (lf 3473749) (lf 1153052359644790852) (lf 15944730714125)) (node (lf 12819325099) (lf 9371702677753190219800) (lf 12819325099) (lf 12819325099)) (node (lf 974931) (lf 9371900864724097204300) (lf 974931) (lf 974931))) (node (node (lf 79791760605869320014209028) (lf 8389615731) (lf 140748226986004) (lf 79791760605869320014209028)) (node (lf 11342766215) (lf 3506559) (lf 11342766215) (lf 11342766215)) (node (lf 46734412161093) (lf 1135017065582231580) (lf 46734412161093) (lf 46734412161093)) (node (lf 8389369941) (lf 1004396184921784334) (lf 8389369941) (lf 8389369941))) (node (node (lf 9961376916589078724614) (lf 3195139) (lf 1098976176351641650) (lf 9961376916589078724614)) (node (lf 59926672416781) (lf 13087801408) (lf 59926672416781) (lf 59926672416781)) (node (lf 13893214411) (lf 7527109343968265453608) (lf 13893214411) (lf 13893214411)) (node (lf 7047258181) (lf 140749300195376) (lf 7047258181) (lf 7047258181))) (node (node (lf 46731190542357) (lf 3326247) (lf 8560226089090658467876) (lf 46731190542357)) (node (lf 1532083) (lf 7600770206279531741200) (lf 1532083) (lf 1532083)) (node (lf 53331750412305) (lf 1135039055815114796) (lf 53331750412305) (lf 53331750412305)) (node (lf 15906726091) (lf 8707655911099364409352) (lf 15906726091) (lf 15906726091)))) (node (node (node (lf 1089541) (lf 141303419347177) (lf 8781316789903305113614) (lf 1089541)) (node (lf 8191210140627843104918) (lf 3514795) (lf 8191210140627843104918) (lf 8191210140627843104918)) (node (lf 69823216705567) (lf 9298077831044803428376) (lf 69823216705567) (lf 69823216705567)) (node (lf 2023647) (lf 139651802185806) (lf 2023647) (lf 2023647))) (node (node (lf 110512261243017) (lf 2072701) (lf 801730904363253796) (lf 110512261243017)) (node (lf 26940786647049) (lf 105564055535644) (lf 26940786647049) (lf 26940786647049)) (node (lf 8412634141899923931268) (lf 1135039055815114780) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1827023) (lf 122606956314666) (lf 1827023) (lf 1827023))) (node (node (lf 13892837519) (lf 3326217) (lf 936856485370658884) (lf 13892837519)) (node (lf 12819194023) (lf 14227767363) (lf 12819194023) (lf 12819194023)) (node (lf 100344237589254090412032012) (lf 7600977385056530694184) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16443547813) (lf 140750642372676) (lf 16443547813) (lf 16443547813))) (node (node (lf 2080563219) (lf 3326259) (lf 7010555475006696325162) (lf 2080563219)) (node (lf 1515669) (lf 1134986279256424464) (lf 1515669) (lf 1515669)) (node (lf 114912858316945) (lf 8855392020763685584954) (lf 114912858316945) (lf 114912858316945)) (node (lf 68726792233005) (lf 1153052355618258952) (lf 68726792233005) (lf 68726792233005)))) (node (node (node (lf 11074117765) (lf 7852679219) (lf 8560027918612425900046) (lf 11074117765)) (node (lf 1008911880453079192) (lf 3342701) (lf 1008911880453079192) (lf 1008911880453079192)) (node (lf 1564831) (lf 86864371630108) (lf 1564831) (lf 1564831)) (node (lf 15101272265) (lf 139654889193596) (lf 15101272265) (lf 15101272265))) (node (node (lf 13624254603) (lf 2089087) (lf 1062940782262845478) (lf 13624254603)) (node (lf 128105521160359) (lf 864783491928686632) (lf 128105521160359) (lf 128105521160359)) (node (lf 40136939708425) (lf 1134993975837818910) (lf 40136939708425) (lf 40136939708425)) (node (lf 9445746397716005191888) (lf 17181179987) (lf 9445746397716005191888) (lf 9445746397716005191888))) (node (node (lf 79724190736521) (lf 3178773) (lf 1099008062188847212) (lf 79724190736521)) (node (lf 1450033) (lf 16913031292) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 131952670539816) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1908841) (lf 720657313366704136) (lf 1908841) (lf 1908841))) (node (node (lf 10330573011789929414664) (lf 3473729) (lf 8560118009296671146032) (lf 10330573011789929414664)) (node (lf 16577454247) (lf 8855337954478412857360) (lf 16577454247) (lf 16577454247)) (node (lf 132506252353681) (lf 9371846814931498893376) (lf 132506252353681) (lf 132506252353681)) (node (lf 1135039063399366860) (lf 792721504743063564) (lf 1135039063399366860) (lf 1135039063399366860)))) (node (node (node (lf 7305658333200028598407) (lf 139104664461525) (lf 8781695092272004923406) (lf 7305658333200028598407)) (node (lf 10773348923201055662114) (lf 3211639) (lf 10773348923201055662114) (lf 10773348923201055662114)) (node (lf 17248559289) (lf 112155286667292) (lf 17248559289) (lf 17248559289)) (node (lf 1827019) (lf 122606285062156) (lf 1827019) (lf 1827019))) (node (node (lf 42334217805837) (lf 141304359002305) (lf 828759099197292592) (lf 42334217805837)) (node (lf 10994520700901422022666) (lf 1597484) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 114912455598217) (lf 7822347315643144585246) (lf 114912455598217) (lf 114912455598217)) (node (lf 1925349) (lf 140752454991910) (lf 1925349) (lf 1925349))) (node (node (lf 114910844690577) (lf 3408159) (lf 8781415881189735350308) (lf 114910844690577)) (node (lf 12953460905) (lf 9371630615761105649680) (lf 12953460905) (lf 12953460905)) (node (lf 131405666967695) (lf 1080976068271767596) (lf 131405666967695) (lf 131405666967695)) (node (lf 132506789159081) (lf 6493992579054663139336) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 7969822190145161576584) (lf 3293515) (lf 1153025970560024632) (lf 7969822190145161576584)) (node (lf 1515673) (lf 9372080975723843518480) (lf 1515673) (lf 1515673)) (node (lf 51132995510293) (lf 8855355999663247949896) (lf 51132995510293) (lf 51132995510293)) (node (lf 140203907735759) (lf 8560027917512914272268) (lf 140203907735759) (lf 140203907735759))))) (node (node (node (node (lf 1138821) (lf 62129454063665) (lf 1153025967607234572) (lf 1138821)) (node (lf 1279072873654468620) (lf 3424599) (lf 9003074071839315427408) (lf 1279072873654468620)) (node (lf 12550758555) (lf 10200907800) (lf 12550758555) (lf 12550758555)) (node (lf 581655) (lf 9298239989218691383372) (lf 581655) (lf 581655))) (node (node (lf 92919001325703) (lf 8523833451) (lf 8707601874500905631764) (lf 92919001325703)) (node (lf 1384489) (lf 878307490117713936) (lf 1384489) (lf 1384489)) (node (lf 97926681115943859833552900) (lf 1135019264605519900) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 8389369885) (lf 1044957718626762766) (lf 8389369885) (lf 8389369885))) (node (node (lf 113809185431691) (lf 3260675) (lf 936849888300892216) (lf 113809185431691)) (node (lf 11068532859376786292748) (lf 13423370312) (lf 11068532859376786292748) (lf 11068532859376786292748)) (node (lf 13893197963) (lf 102265856147496) (lf 13893197963) (lf 13893197963)) (node (lf 7315693605) (lf 1004410481391730744) (lf 7315693605) (lf 7315693605))) (node (node (lf 10268876947) (lf 3260715) (lf 1153035864822644772) (lf 10268876947)) (node (lf 16308986035) (lf 7084306408210998558736) (lf 16308986035) (lf 16308986035)) (node (lf 44535388905489) (lf 1144052852273938476) (lf 44535388905489) (lf 44535388905489)) (node (lf 16040943787) (lf 8560117987306438590472) (lf 16040943787) (lf 16040943787)))) (node (node (node (lf 4630585349) (lf 141303419347121) (lf 792721504877281294) (lf 4630585349)) (node (lf 88521357598865) (lf 3228003) (lf 88521357598865) (lf 88521357598865)) (node (lf 1581247) (lf 9371873814539030609944) (lf 1581247) (lf 1581247)) (node (lf 2023575) (lf 9371954912317672259668) (lf 2023575) (lf 2023575))) (node (node (lf 7379454317793297612932) (lf 1711436586065756252) (lf 936838893184614436) (lf 7379454317793297612932)) (node (lf 57727112224777) (lf 1597468) (lf 57727112224777) (lf 57727112224777)) (node (lf 5302198343) (lf 1144052852273938460) (lf 5302198343) (lf 5302198343)) (node (lf 12986944728738600517712) (lf 116010826072120) (lf 12986944728738600517712) (lf 12986944728738600517712))) (node (node (lf 26939175854093) (lf 3326221) (lf 1098986071956291652) (lf 26939175854093)) (node (lf 16040583339) (lf 1144030862041055299) (lf 16040583339) (lf 16040583339)) (node (lf 100344827939109294114897932) (lf 9298077839840896450600) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7449944167) (lf 140753462091886) (lf 7449944167) (lf 7449944167))) (node (node (lf 10671562903) (lf 3277113) (lf 1153018273038991402) (lf 10671562903)) (node (lf 1351829) (lf 102264245534736) (lf 1351829) (lf 1351829)) (node (lf 132506252353743) (lf 8855446063959214129210) (lf 132506252353743) (lf 132506252353743)) (node (lf 139104396091627) (lf 6272532573176966791180) (lf 139104396091627) (lf 139104396091627)))) (node (node (node (lf 13221798021) (lf 16846315699) (lf 7674593210272011567118) (lf 13221798021)) (node (lf 303139) (lf 3342703) (lf 303139) (lf 303139)) (node (lf 1581121) (lf 1080950779503951900) (lf 1581121) (lf 1581121)) (node (lf 761931) (lf 1004392885984198664) (lf 761931) (lf 761931))) (node (node (lf 11476885643) (lf 14093884494345342271550) (lf 792727003643379754) (lf 11476885643)) (node (lf 128105521160357) (lf 11275624488) (lf 128105521160357) (lf 128105521160357)) (node (lf 57729796874249) (lf 7822257243650597011486) (lf 57729796874249) (lf 57729796874249)) (node (lf 9445746397715736690848) (lf 1004396186398179364) (lf 9445746397715736690848) (lf 9445746397715736690848))) (node (node (lf 97316511015049) (lf 3211543) (lf 140753864228980) (lf 97316511015049)) (node (lf 35737416605713) (lf 17047249022) (lf 35737416605713) (lf 35737416605713)) (node (lf 8707854107422429315212) (lf 918836583665713196) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129454227497) (lf 765699906710355976) (lf 62129454227497) (lf 62129454227497))) (node (node (lf 84122774184073) (lf 3178821) (lf 1153025970023153712) (lf 84122774184073)) (node (lf 1107986675349635222) (lf 112159850332176) (lf 1107986675349635222) (lf 1107986675349635222)) (node (lf 8855446076609906966672) (lf 7822347334334842257472) (lf 8855446076609906966672) (lf 8855446076609906966672)) (node (lf 62129856897103) (lf 882793497290637324) (lf 62129856897103) (lf 62129856897103)))) (node (node (node (lf 22541666164743) (lf 1135041812513980628) (lf 747685509006147604) (lf 22541666164743)) (node (lf 11342749829) (lf 3219847) (lf 11342749829) (lf 11342749829)) (node (lf 106115288670369) (lf 360476) (lf 106115288670369) (lf 106115288670369)) (node (lf 2056403) (lf 1004399483322499084) (lf 2056403) (lf 2056403))) (node (node (lf 79174300680324) (lf 141304224686305) (lf 1044931881311469616) (lf 79174300680324)) (node (lf 10994736881380117200906) (lf 139651063988268) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128107132035209) (lf 8855392005370522796062) (lf 128107132035209) (lf 128107132035209)) (node (lf 1925351) (lf 1071979318270083114) (lf 1925351) (lf 1925351))) (node (node (lf 7674638256168252850312) (lf 3522847) (lf 7010555471708161441828) (lf 7674638256168252850312)) (node (lf 16174817457) (lf 837748699420655632) (lf 16174817457) (lf 16174817457)) (node (lf 8781650092566125297806) (lf 1008919572671741996) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 1049465172316979368) (lf 8781388844198808289288) (lf 1049465172316979368) (lf 1049465172316979368))) (node (node (lf 1946378259) (lf 3457357) (lf 8707746012778725933118) (lf 1946378259)) (node (lf 12953526441) (lf 1080947480969052184) (lf 12953526441) (lf 12953526441)) (node (lf 102762974726248130400632852) (lf 113263120072776) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 17114718443) (lf 7674593209172499939340) (lf 17114718443) (lf 17114718443))))) (node (node (node (node (lf 1138823) (lf 13577312605488242360368) (lf 8707800028486463782924) (lf 1138823)) (node (lf 10551960965571011592206) (lf 3490139) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 16980123835) (lf 9297996766251510611992) (lf 16980123835) (lf 16980123835)) (node (lf 1827033) (lf 8265096221399022469198) (lf 1827033) (lf 1827033))) (node (node (lf 92918464454789) (lf 16980599019) (lf 1153018271562596372) (lf 92918464454789)) (node (lf 57727112241189) (lf 13087408144) (lf 57727112241189) (lf 57727112241189)) (node (lf 125908377215173) (lf 13825064988) (lf 125908377215173) (lf 125908377215173)) (node (lf 14832804045) (lf 122606285127700) (lf 14832804045) (lf 14832804045))) (node (node (lf 10671497359) (lf 3326211) (lf 140749837697080) (lf 10671497359)) (node (lf 11879669903) (lf 13825761358) (lf 11879669903) (lf 11879669903)) (node (lf 59928551710789) (lf 7527136365566029725736) (lf 59928551710789) (lf 59928551710789)) (node (lf 15906709733) (lf 1099000916973879352) (lf 15906709733) (lf 15906709733))) (node (node (lf 117108257235077) (lf 3178801) (lf 9003074047650059616292) (lf 117108257235077)) (node (lf 12416606357) (lf 9297915697060171284496) (lf 12416606357) (lf 12416606357)) (node (lf 62128917192777) (lf 105565599039546) (lf 62128917192777) (lf 62128917192777)) (node (lf 1941613) (lf 7674728314962298044424) (lf 1941613) (lf 1941613)))) (node (node (node (lf 2483200005) (lf 141303419117745) (lf 1062937482520002574) (lf 2483200005)) (node (lf 123705863954577) (lf 3211625) (lf 123705863954577) (lf 123705863954577)) (node (lf 17114341567) (lf 9371900836136794882072) (lf 17114341567) (lf 17114341567)) (node (lf 5973385289) (lf 138552693194836) (lf 5973385289) (lf 5973385289))) (node (node (lf 1006739467) (lf 17249050875) (lf 1098968479770247204) (lf 1006739467)) (node (lf 57728185999369) (lf 10603487262) (lf 57728185999369) (lf 57728185999369)) (node (lf 5302181895) (lf 92369580261406) (lf 5302181895) (lf 5302181895)) (node (lf 1585320401457315920) (lf 107762877620292) (lf 1585320401457315920) (lf 1585320401457315920))) (node (node (lf 26939175837705) (lf 3293455) (lf 1071971071261786192) (lf 26939175837705)) (node (lf 16040386703) (lf 15033720928) (lf 16040386703) (lf 16040386703)) (node (lf 130306155323589) (lf 113260972589096) (lf 130306155323589) (lf 130306155323589)) (node (lf 7449927719) (lf 6272523563778688778248) (lf 7449927719) (lf 7449927719))) (node (node (lf 1237139) (lf 3473723) (lf 8781587021274110623786) (lf 1237139)) (node (lf 1098979476094877844) (lf 7600923328666862616592) (lf 1098979476094877844) (lf 1098979476094877844)) (node (lf 132505178579145) (lf 9372026955618059157562) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507057823949) (lf 8781289767206029213708) (lf 132507057823949) (lf 132507057823949)))) (node (node (node (lf 2617319431) (lf 68727329300565) (lf 8560054940210190172174) (lf 2617319431)) (node (lf 1351843) (lf 3482023) (lf 1351843) (lf 1351843)) (node (lf 175926223028272) (lf 927833887449874460) (lf 175926223028272) (lf 175926223028272)) (node (lf 614427) (lf 1004403881100640264) (lf 614427) (lf 614427))) (node (node (lf 15944059559947) (lf 141304358887615) (lf 882798996190953514) (lf 15944059559947)) (node (lf 128104984289417) (lf 102265520603180) (lf 128104984289417) (lf 128104984289417)) (node (lf 99135754527527676485877768) (lf 7379562407478526738462) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 827459) (lf 1004410480049553444) (lf 827459) (lf 827459))) (node (node (lf 97316510998665) (lf 3522841) (lf 8560036937906308562980) (lf 97316510998665)) (node (lf 62126769446953) (lf 7084234350616960499728) (lf 62126769446953) (lf 62126769446953)) (node (lf 44535523139599) (lf 1080966172666970156) (lf 44535523139599) (lf 44535523139599)) (node (lf 108807456308923179341512744) (lf 882793497022201864) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 101715094446217) (lf 3293509) (lf 8707908134668730171440) (lf 101715094446217)) (node (lf 35737953443865) (lf 8855364976076177129488) (lf 35737953443865) (lf 35737953443865)) (node (lf 942163) (lf 116561118134336) (lf 942163) (lf 942163)) (node (lf 13503584177088541573222) (lf 1071944681640542220) (lf 13503584177088541573222) (lf 13503584177088541573222)))) (node (node (node (lf 40133852274697) (lf 1684415537856004198) (lf 828750302298963988) (lf 40133852274697)) (node (lf 1368103) (lf 3441021) (lf 1368103) (lf 1368103)) (node (lf 9445602264933327044768) (lf 1080966172666970140) (lf 9445602264933327044768) (lf 9445602264933327044768)) (node (lf 2056347) (lf 882782498349154316) (lf 2056347) (lf 2056347))) (node (node (lf 112159649513604) (lf 1157564759124345056) (lf 140749300826160) (lf 112159649513604)) (node (lf 26941055131685) (lf 12483584058) (lf 26941055131685) (lf 26941055131685)) (node (lf 8560226109437932765320) (lf 123155906297886) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 1990891) (lf 950367285326413872) (lf 1990891) (lf 1990891))) (node (node (lf 3422724115) (lf 3260709) (lf 1153018272636338212) (lf 3422724115)) (node (lf 132503030800529) (lf 1008885487810871312) (lf 132503030800529) (lf 132503030800529)) (node (lf 44535523156041) (lf 1144027563506122796) (lf 44535523156041) (lf 44535523156041)) (node (lf 7449976939) (lf 7674593206973476683784) (lf 7449976939) (lf 7449976939))) (node (node (lf 2080595979) (lf 3440975) (lf 8707908142365311565886) (lf 2080595979)) (node (lf 34638576115755) (lf 6862900447727854010392) (lf 34638576115755) (lf 34638576115755)) (node (lf 9003002018649834406036) (lf 9371900862525073948744) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114718415) (lf 7674611223571009454092) (lf 17114718415) (lf 17114718415)))))))
set_option maxRecDepth 524288 in
private def p43199 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3e1c377825f061e3d0c06682fd081e3e6c9648f9307fa1cbc7d492bb052e07c422c92aa948f1cfc972436d84b20a0c140873f00c23e9c19c8f4a83e309744278388800f4a347c583b71ea20db40028007005e00e40208f431f3e291c7d2830303e23e1a523c54b24fd07c61dc8fa907463e4c42792bb052e4a347c5825f1cc6399406680f701fe04cc28d854b0a9214ec0f88fa48a730cbc7bf436d876e3d449468f8b0a723e9418783031e863e1c02780cd01ee03fc099851b07463e4c0bf83b91f52213c12e8fa5019a4aec14b928d1f16097c7318e6506da17c47cf85490a7607c60f8877d0f321e5c3409225082e4ba4427825d0e26115c21288af0f624b54523436d8a36213c7d28713019a4aec14b928d1f16097c7318e6525ae151c7cf85490a7607c43be87990f2e1a04912841725ce0db422b8425115e21943d88a6714e2292a973c17f109e09749734539876e3d4429c8f4307720e8c7d48f9324fe146c2a58f9f25ae151a93fc3b71ea2013c1dc8fa925d6398c73280ff24fe230646588c1243d49fe1dc8fa907463e4c42783ad25760a5c9468f8b0f9e1f343c58fa725da3e8c173870d10c649fc978ca6514ee28fa976c82f1f554bae2f585f11f3e4afe24384b38a9612ca2a3c4830e3217c424b4539876e3d44956885b251a3e2c1808f8704be1e4491a8e631cca061c95f83a31f26213c9708f9f25e2151c29c92ed03e2034c7a5813702fe4baa978c48709661f3495286a125df192c2ff52ed8a8e14e434052eb84ba1e4495d8297251a3e2c46084190f8e1094401845725d30db4973d2d5133d4b860bf884f09061c642f892d7092e146c07787cd115e4b8295fd28d1f160c047c3825f002e015c95f82fd1f3e3e4c1fe84830e3217c412e884f02fe0e344d2890d129e275c0ca80ef092d257e53a89a4924b074c492895ea5cb0cdc7d352e38cf61552970c865032a247648e8a6aa5bf26a45388994a5bb121c25952db93ba29a652a8a68a5b30cf47cd52d38576342a95dd2871f3e0ee47d48719076e3d442f883a31f26213c95d83b71ea20e8c7c9817f07723ea4427825d25a54b5e0bf884f04ba275c96ac90d25a726941c552d181820bcc4ca891513520e2a527c921149d4b3e53a8984a59b1d043b952cb948e1ed23a4c915131115c63758921147501b6244806d0ae21d2426552c98606104c7c352c78f060bc2962c78d0f1e1a02961c98514ea267a960c1c507b14afe0278f43002e4a347c5825f061e3e9494fc413253d4af61458f7ea52b29dc4c9528da52a4a3494a92c1257e4af2960c25b25714afe95c929987fe4a6295ec3b7252a0b049438f9f07720e8c7a88fa90be21c647c9884f256e269495dc90d14c6218a95cc31b1f0d4ade0bf8386a56b030417b877d0f0e1e0c7d38fa525672094958c8c90f8d4abe7d58791106e1f1a48cc91913554a5694a92ad87723ea2955c3e325532694953ca75136124c694b8930a54b121c02b8731095d4a8e2f585f11f3e4a8624380570e6212c294fc79105f94a5694a8f7ea53b1cf494dc2590505254e0c9891d923a254a94ad29525330e8c7c9529794ea264294ac259076e3d440bf884f071626944868a63252a4a1c7cf87190be2218a94ac259109e0edc7a8817f0716269c4888987052e0b547d1873d05054a4e14183892523261c947ca77134d4a361918f9a8a0b097415485050ab300341c545538ab219a42a9528b8a26155249aca231269276e53889daa5130964144528784be015c398827ca50b29c44be52838e2e00fc13a52818f36036417e4a37922a28dc375527f858e0ee47d18fa9101a1c3439b875ca4fb1a6432486d08f971f2c37787cea4f7096c030828497bf250c5e9ca8912d92f3e39488cc979b340c5f481091c552f2e5e68bd3179616542bf8bde979b49ec5e58bcf0b062f3293dd27b1bde16146fa527b8b3a16446f64bd38b46165c2c58e0897972f4c5ea8589179549e602f85049f43120c021849709263e8426885f11ea13e867d484d11f4149de68587591ad149d635686cb0d92238433d85728ef71dec67352738d5a193c2e586d08ef732fc3ac8d028ef320e4376c77b0dda1de2938c6ad0bc6192431c526f854a0a647ba526d8d5a16ac2878574a4d71abc92544f1819a03da271c4f109c618e277fcf011dfe18e273dce7b1cfa18e2934c7931001499e45588a90e0d4996918823524c7081401645058e7a0a1a27fc5050c4213fa3cac4870bf21cb425947938f2a1e4c34052618ca607b292fc65303dd4976513876594fa282a3b1c7650db21d8a92dc6910bea084c92cca0d14e6259292bc68b04261ae492ac96324a729f451352518a1214ba501c5170af5248e4918a028c27186430988d2a49f1abc260850f0b5215d2926c6ad0b62492e2608578a493130435685b10ae9491e45388e4a48b1ab42de869b0d9d490e287854ea48325b45448958a47f1aac1008899044648f6469923b92ea28bc547523983f6102291bc79b0d0107c691a82fd08321a020f3c1f10c4a079a91ac41701ae0bf2919c7370f0e1f82918c1bd040608d2917c7210ee11eee3dd87c30e0d48b61b1859d01d20522915c207045d48a6352863d0d0a1aea913c6870b3614ba912cfa71f4a20247c552238d4a169432286bea4431a1c352859b0c8a1ada90fc0cb019e1a0290ec25704e1) (q (ReplayFast.packedGroup 6 0x213c2a586eb1476271c4c782888a971c7c7318e6509063e7c2a580510f9e230407f4a6d8012001c7b9831d065e3e2c14c8f7e820300240038f7304ae29b4538899502023e2c14c8f7f067a0cec97a4a6d800e3dcc12b898914da0c8c194832b1efe3d2c7d380610e7e0a22536c009000e3dcc7c582ad05323e541e18f7e922b00240038f7306463dfc14d827187623e52004c0071ee6095c0048f7f06460cbc19e833b1f163e1c7d38f4b05fe1b6c4ca8a7112fa1e52004c0071ee6095c48a8f8700123e9438b8783060e267c538899505e6000c005827125760a024cfc25712fa262413880010501002648a8f87000e3dcc12b800907fa267c17f8f8b06520cac7a58fa7018a1e1c39f8ae305ed0026004899f922a3e1c0038f730f2a0a144bc8f4b14ea0d044cf4009922a3e1c1b68f93000e3dcc12b82ff1f160ca419584651e963e9c3c3873f24f626144c38a7514ee25e451a8a6d1f521c6c427827300121baa536c8c90849277e4648fa8922b001c7b98263063a0cdc7c58fa70e7e4a6c4c28a7512f21e54185830d1e863e9420792f88f2b001c7b9825704da09bc0178043007e00ec38b871b1f3e3d447a18fa51f52152c3ca436da5d23dfc5368fa112f229d44c88985073a3e540038f7313be3e2c156825706da0a0c1408f870dc22452974d2e91f3629b47d0897914ea26440038f7304ae0cbc19e833b25ea3e1a536c9df14da3e2a97cc79125e7033417e52e9873a3e544ef8f8b08b2001c7b982ad1f4225ec53b89b307c54ae639f92e8a55b232439387cc9f430e747ca80071ee6277c7c582ad2609035e06b868082030cac52380071ee6095c19492f881fb03f400b810093bf0e3c00392fb255a0e741728297260a25e453a899113be4bfc7d280071ee6095c18d83251f0e3d2c3c192f293bf4bec14b80071ee64ab47d18711260a260451189df073a0b9495c8fa506363e1c1828f431f5620dc46287cb074e0e9428d854b1f414ab614b82cd1efe4c1c0038f7304ae0a0c140873f00c24ab297dd309073a3e540038f7305363dfc15a8fa325f64c0c7d25309800e3dcc7318e6526123e1c6858307060a3e947a18f6108e2058c1c184250f82230407e5309873a3e549739307930a29d44bc9305800e3dcc12b83a7074a3ea47a8871b007e09ca97fd2ff1f554c0e419871f26031d1c1668772a5ff11cc97ec8c508494bee0038f73073a3e5412b829b1efe0c947a592b906363e1c3c180c505e62654538897d25060e947a852b9800e3dcc18392b8a5f34bcc7a552f7874a07b297acfa71e961b6e3c392f2850b018412b86db050a1b64370826f25924bca36dc257130a261c53a8a7712f2264c13786db25e549d6310862324e94bce06282f2a5d71a642ff52e984ae0a6c14152e7800e3dcc18d8f7f05360db2972c6e105114b66241852b092d4b56340921f0a7603fa7d0cfa11f3d4b2694b8978a57b288c4ef52bba59e25e229ec53d0a9a1a02956cfa7065a3d2a955c4c500594a8e24185f109294a7e4ca929994e225f413a528d818a0bba536c265000e3dcc18582ff061a3d0c7c38fa5019a4a7a259c727000e3dcc0178043007e00ec7cf8f511e86121c2fc84b2933f3e9c39f8787133d24860038f7305fe0bf47c342ef84ae0bfc177490d8c9618e22acc71f0ee5001e00386e107464a8c7c94539924229b2003d2bb0ab20b1c7d1890d0e6e3e9c96c92bb0ab20b0c7ca85391f0e096c0038297251a3e2c22c929905e20f8c953d2a7132124361d1890d1f254a8e29c8f8704b60edc1dc8f511f5205fc42792d52545243695d8559058e3e8c29c8f8704b6001c1db83b91ea23ea4427870d254624344c88a3305e6004437552a3a57615641638fa30e1a0a5c51e8a630ec2218c26692a2a4ff1e2c3e34d6584160824016491188de3eaa2acc5391efe3e1c12d92bb052e15641d18f930506261c48889a70a723e1c12d83b71ea205fc1c5884f2559267e12d898513220a1448ac00b05e5156637192bb0a723dfc7c3825b052e0e8c1db8f931ea215640bf800b133d156629c8f7f1f0e096c00392bb052e1b8437182f3132626544888915130e26a42ac828095c726543a4927a948f1e1c7d3499f87164a44140490b9216004a29cd2bb052e4a347c583ad1f2a14e422c8f9b076e0ee41d18f511f523e4c0bf884f04ba267c7bf838b134e24444c38a470505267e1d68f95251a3e2c29c8459065e3e6a29ccae31f3614e45718f9b000e4a347c5899f019a034c7a181731e9604dc21b8ba4933f2b8c7cd800725760a5c9468f8b066e0db44c2890d133e0d9c40192e524492b8e571890d130a4aec14b836d25792b8e00392bb052e4a347c5899f15c6200c1b34ae3933e4b2495d8279075a001c9468f8b04be4aac6b28ae325ca3e9491288130f2e3e8c17e87410e0e0e5c163842724fd4b9695d827904be1e4417e84210f8d4b2600392bb052e4a347c580cd01a63d0c7a5813706c94aae955899f257609dc0038297251a3e2c1b38365244a04cc19c80f71e9604dc7a152aba57609e412f879105fa107c3e3529385160b9a93fc88307a5299e12c838883e3243c0094007a5760a5c9468f8b04be001c37787250e561cbc7d18fa51f520c3c1818f431f0e033417e83fd25923e4c12e884f03e23e541618f7f0e7a4a4a0f8d28d1f16001c3958fa50606) (ReplayFast.packedGroup 6 0x2694140800d070d0a26135836502023e2c0048f9b08b23e5436e84b31f463eac1b68f93000e3dcc12b83af05121e547a88a7112f205fc4ca89a314ea0da44d2880d071a3e9c372833305e23e1a259c36d1f26001c7b982cf09651b760048f9b02023e2c22c8f9504d60db47c980071ee60a5c1588fa309670ebc7a8803f02fe12ca2a6c95f12f112ce3a3836d1f26001c7b982571cc639941e383c9070e138c4d58f9f14aa1c741b3c97f04e90d9613581011f160db47c980071ee6095c2a68f4b09663dfc19f83311f4e3e1c3c382f1132629dc4d0836506d60a5c158880306cd12ce14c8365134629c4259899e8a9b04047c580071ee6095c2a68f7f053201841b292c3050115367d5854d14e20a222a6c26b02023e2c0038f73132a268c946836506d63e1c14b82b110060ccc1b3cfa3244a1d1c2ac428984d604047c5836d1f26001c7b9825712fa26a43ca82b11f461d1c1448795052e0db47c980071ee61c843b9882f1f4a1c5c3e742899f521c6c4278275000a0e32141c7210ee509ae0048f9b06da3e4c1ff8f8704d60ccc1988101050605cc7c580071ee63d0c1858f4b026e0a241568f9506ce3e9438b92250076095c2a6836b2532268a2a6c0071ee600241358f9b06da3e4c1ff8f870662040414181731f163d0c1858f4b026e0a2414b82ad1f2a0ac47d18367066610a42158fa50e8e3d0c7318e65078e0f242718f9f0aa614ac5c6854d17b5138e39184e30eed1536474867f04690d9e7cd836d1f260ffc7c382631cca1e4491a83c7046a2e24214891117490a260808f8b05063d0c0038f7306161e540808f8b00123e6c1b68f9307fe3e1c13583311e960a0c7a18137017e001c7b9803b06160ccc7d3897b12fa29dc53889a112660da40788803244a203428d87911f461c7c3e4428380123e6c1b68f9307fe3e1c13583310666098c1fe81011f16001c7b992f904de3e94912877d0e2e0c34141897b12fa29dc53889a114961ecc3da88af0a360a241b3854b88ae1092144cf8b000e3dcc1568f95084a0a2407e428382023e2c0038f7300123e6c1b68f9307fe3e1c13183fd25f23e94186825705060ab47ca9283075e3d42144c46d02ed0a0e0808f8b000e3dcc0048f9b06da3e4c1ff8f8704c60ff42a5426b80123e6c1b68f9307fe3e1c13183fd02023e2c0038f7304ae3dfc14c826b1e960ce47d3873f0506261453a897905123d0c2a5d2f91f4a0c343ca4289800e3dcc14c830b0f2909ae0808f8b000e3dcc7bf829906da3e4c0048f9b07fe3e1c1fe8257020601841a582810f2e261453a897904d61e52137c26325e509ae13180071ee60c2c49080cd1e8504060048f9b06da3e4c0038f7304ae04047d4871b109e09ac1ff8f87063e0c6c1908f4b1efe3e9c030873f051226144c38a7514ee25e44d3838b000a05fc1398f5105360ebc7ca426b86da3e4c0808fa9109e001c7b9825704de3e1c1358f7f064a1cd451d8f4a84d709bc7c3836d1f2604047d4884f000e3dcc12b8389135629544c589970a963d2c1968fa70f0e1cfc135454b818a018497282f684df0db47c981011f52213c0038f7304ae0c7c18d83211e963dfc7d380610e7e0e2494882888203001c7b9810104de1c2438b87111f4a3e8c419854b0f224ac22a5c10104de00247cd836d1f26001c7b98f8707fe152c4ca8a710965152e0048f9b06da3e4c1ff80071ee6040413787111f461c5c7d286d904ae0bc4182854b1e8512ce36e82570a9904063be86e109663e9c0808fa50e4e4aca259c36d1f261cd47bf86e10dce1df40038f7304ae1e1c3bf8f871f4a098c18f84b31e960184144898714ee243c4c483fd05fa02f4009817f122926260038f7304ae1cd47bf86e106da3e4c3c38f87063e3d2c0308289130e29dc4d386e507111cd618d8327148e3e1a137c26f0e6a00247cd836d1f26001c7b9825714da3e9c1908327065a3e1c7bf8f4b07fe1cf403080c51f460bdc3908829132a29c44c48281052e1dca536c6e300123e6c1b68f93000e3dcc12b873f1efe0c6c1928f871e960ffc51dc0c505ee2654538854d93520e22137c54d1f4a04041378fa6820300247cd836d1f26001c7b9825706420c9c1968f871efe3d2c1388061020109be1378a77134e3eac51d83fd118611cc2124a3b86da3e4c0038f7304ae4adc48ac3bb1ea11f3e12b8387000a09d2138c25707fe0c1c963426f9f56261c0038f7304de3e8c390883b07623e5495c93011efd09be4c3854d1f4a09c40048f9b06da3e4c0038f7304ae4b9c15a8f8707fe0c1c96392c904dd15360048f9b06da3e4c0038f7304ae12cc393854d1f4623249578f8707fe1f3c7bf83251e96031417b899514e225f448a82b504e124560038f731183095c13947cf8a9a3e8c25980071ee6095c14f8283130a29d44bc82728f1b054c07b454d90661c9c25980091f360db47c980071ee6095c46487c70f223e1c1ff854b1e860c1494f92b48a9720cc39388c90f8e1e2c3c687910f96398c732854d243e152c9818f7e8a9700247cd836d1f263e1c1ff80071ee6095c13f834d02a603dc0268f51256e26ac52a898b132e09ae144800b05ed04064ca8a7113120a22004c0071ee629b47c38101060e3e9417f8f8b00120c8c7bf829f1f4620cc1958fa70e7e1e1c1948f4b00c20c147a1826b06da3e4c12b89151f52))) (q (ReplayFast.packedGroup 6 0xe3c9ce45fb893e17ea977c5e30d4221cc97753a9888a48ae0e1922aa74f0d7423089d1145e28b435e9229264e15f42d2858f0b3636146b48d8d1af635c435084990f82490a915c2070d6648ac9918234a74b19049a8533f8bc61a8499f53a3945a28bc4e88460a7430d74230539f831e0852372c6ab0dc94e761f7853ca737178c99f480b900a202c8fd46e1885206ac22e86e113554e664e289caa72f10bc91ec6a92479282e3548a0aa72b061c0e753938346066c01653918d66070c1038234a71f18d431983d4a71b03a4109538b910e04063588100a713143c3404101888e0404453938511d14e1e33e8556a70b1fc448443d383760fbc1e883d50c464dc414981ed033a00b21e8c3d10c6e0f4a9c1c969145e2a0a91ed23d044123be44388eea70306ec9acc64d03d523be35888ef26b1248644c89208bff178c43985fea6ff111c080537d8dba117a9bdc18704293e2e33686651f154de62238b8ca6ef29f44b18214a6eb02ac92f53738d5a23f49a45371813a0244016532f87e64cba9b7c65303d526f653e89bca6db177424785f2a6d71fdc9b44a159512285430d53699102221438353678d5a172432786cea6cb27544e95363951a280652f8a00a6c31f042e38554a6bf01fc7ae535da44e4d6e32f8216a6b3226c471535780fe074a9aac07f1f114d4e1b18460a6a3063c0e8534f81d23f8a9a6c0e91fb94d2e1fc81e6a693173c36a534791f64d029a2c6b3089a48aa9a1c8ed26831a74369533f834217fa490c42f0402248235bc6430b3e1ada99ec5e70d014cee3a38774a67301fc00453378d36170c367533580fe073a999c48f225d4cc60fa888d085e0d9610a836512414cbe0f581ef008e4caa996c21506ca2a1a992c6b326494cae35984392652018c11953298d6610e47c98289040600b2993c6430b421ae2992c433245528363458a0ca647047c12a53218fa20d22929c9c913a22a24517896d145a494c11052eb8bc64baa98fca0d035628c4110897793aa25da98ec44307a94c6e34d85c50da14c663458645141a0744514931794e6257298aca8912414c4e53e8a7b11714c464e489d1151228bc4b68a2d0442196c35d46e58dca088236ec6dd150d4b1e21592c6a61f1acc224922aa58f1aa434592c6a61b1acc985c44905e14c263f78572a44b489423f53078d621104117867f11c53e6e7cd896ca60b22944518706a603009407f52ff8bce228c42c52fb8bc61a7c2ff52f58bc617fa979c4990bf54bb634486a51392289453c845f0d7a205445c52e98a0e155a973c5e30bf54b965178a2ca58f191473286baa57307ec10a52b5842a4ace373895aa56307d40d584310441490692081d0a55f06ac4d552ad884e117a05dc6b108aa1fc447340b98172005405d529f8d621154471529992da4a36544927d9392117a929c60b0d75489619383d89f5727545184fa98fee1ff43834fa588a2238a7d0c7f111c124460c785dd12213e7e44988b68fc71f8c3f487069f0f1aa47c34f9b95122892490c6a912413e4e35984391f17070c1174f878d762894544892192da2a1c49049758d2e25d27bfc205022608b27a5d2291ccb1174731ca2d145e27425d2ca89150d2e361c783d495c704d41094a47888a1acc5234a6d944a48a2523c1c3245525d6216897494770a541ed4a0d8c8a1aea505c8d3150e2a244e4845c930b10b435586890966261453d860914fa289c35d49df8982140a4e2ca7d14f526ae3558429040208824d3ca272451269607487a71fb9267e5058a7d13c9264e3d99228932329cc5064989874e0f524c2c6a9111a12cc4698a7b14fa2a2a4beca0b14fa256a4bac6a9111a12cc53d8a7d12de2a2c490c2210c32234a48ac44711c524462fb890f941a29cc4b282148f9322dc35d87b3a4a629ea3cac1bb03d51d3642d88b68e9728bc4ba4735884e0882373ca7d12c51b9622e86e192da1b7654489c88a7b06ec44383d48967223445b4431842a0db64b6836595122582178c1b724550bbe356927c8513081411742738d3e12642fe426b8e9a1d2c31c4101914e010e44388e280130db47c980071ee6095c7318e6502023e2c135800905fe0c341858f871f4a3d0c131879125f2033491a84190a7a010c7a8803f02fe0a24177827312f229d44d2838d109e4ab47d442ef9cca398c0808f8b000e3dcc004830d1f4a0bfc7c382630f2248d41858f4325f2106429e87090e36277c3e6428982023e2c0038f7300120c347d282b11f46399473182ff1f0e098c3c8923506163d0c97c84190a7a1c7c97687c88087013407f400984d604047c5836d1f26001c7b98257051204cc1b28f7f00123e8c158879512f229d44c889a505e20e34007817f05de010c7a84367809a03da178c1011f16001c7b980091f460ac43ca897914ea26944c8826b06da3e4c12b86e5256e3d441b28f7f051204cc13581011f16001c7b9825705e2010e7c383311e9604dc7a1804d09e10026144813304d604047c580091f36001c7b980431f2a0ab422c879512f225ec53a8a77138a26cc21883e1043a071c7b08fab08ea092a021c36d1f260ec47d4884f000e3dcc38d83651efe09ac167874706da3e4c0038f7304ae398c73283c707920e2427189ab1f3e2954021836685130a247bf836582023e2c0038f7305320db47c9826b04ae1e544bc8a75130a) (q (ReplayFast.packedGroup 6 0x49163279244a4631acc918542d824649b2a15c04b0aa108d63598234a8531e9c88d5427898618e2a12c21f0cbe159aa11c5090a5950862878554a83f0114058541d82d602e22fdc5e310de17eaa06c6af098218e29f2c9bd12dd3dfe3598f7ea7bb11140e183d4a7a30374246879f0aa54f3e356869b0b7a1b429d3c1bb24c14e0634b92b8a6a32a0c4fcca2f13f14d165088a82a66f1ab499b533f83ea0852963c88d0d2e22da3e4c6a50f91245635888a712294a364cf84d8941b1a945064119822604640164fab91e24dfa7d2c1b726891aee35286ba950f18d42814a7ba56a0732178c6ad04760bc24b6ca7d14f622da428c3ef03424e022ffc5ff12da21444768d8a90a3359c685885127ca10846b081fb182e3e945438ccc9f4b06ac21486e497bf1aac0d58220950f4fec2ff4a2d8d22063c95c496d90a22f7c6b38d0b12da36324e9c58727b125b69f286a506be118460b89d31f562832428c5ff17be359c42886230c7619443298d8b11361ac468586a50d1636341af86bb145a28bc4e88a6108be109c4748d6924ee1f444b1c59f103d21466b3842117be17fc428889b1b1623b47d2485191361ac468586a50d1621441ee8aef15d636346b0835f0376221c9e88a27145a29f4517896313a2298495c845f030e109c21481ed11d20f6466687d10ffe0cfc1498d7b24ca16340529277103d214634586a51ac221446c693a708c22eb44e489cb13a22a2453e8a2f12da258c51692b90d6e1aec0c38d690c16507c4d58ccc90a30d7c6c645ff97be359c2108d0b10a217fa4aed31703a517fe2ff92c71ac2362c327940c8bff4b1c6b08d8b0bfe3652490c18725e917fe34e93e5113210ac6c68c1706be116c50589cd0c321824539895d26a207446c281870bfd214642889210ca2362a490cbdf1ace1084685928d150e0f749e78d951b1a10ac1af81bb267e3614348845f1392272c5448a7d1242258c66692b90476061c0f54a879ace4a340fd885117be342c9ee8d950d5222642158d8b1b1a1ab434e835f08c2282c4e4861915121b945438ccd11aa08ec3ec86d10b6235ea9eecd8b0d3a365435686ed1a1622642158d691b1a1d641af8a0b0c321b94666823b0da24f7487b85b907054a362108d6090a32f7c6b384211a1650743268d611b2a1a9444c842b10a2182431e88d31b062a1c1af928c913f227c44e8706a83b359c35a8421279d279e53989e68beb17740c792b924b217d23dec7bd28414b4632381d29f431f441a24f418c12282a5efcd670842342c5ef861f0c463d0444d88eb1f413d0631d92d10c9e3d02a0cca31257225ae4ea896aa5a34b449638d611b16503632493e5182e35a46c280830d22063c0e692b325714b4631d86511e834b446c54bdf9ace10846858bdf1e82504c9de92c71b154ef634e93bc9e83342c6b38bdf08423d04a0992c728324b1c6c5869d27d13d069ff8bdf1ace108468592c72832342c2108d6717be4b1c359940d1b161a7436793490b8602e407e8bad1ae2305c6ca807d01d210ac2278f40a81b342c96386b3182235546ae80830d3a1b3c9a485c301722e8c07e940d1aad4b1e9f28d61182e4b1c6ca4bdf9ace10845ef9413283950863db8706a83f06dc11b80ab03d15076a0e88f7279d492e3f9924aa83b4f3c34e9366a79f362c6b08d9510a218f49e7541b823e05daa07c8eb113650423f1c86b10e21f8a5efc4211ace503c5ef941991ee362a5efcd0b0842359c6b081fb1b161ab434e86cf27de173c2db85c3199a1aac2148bdea82f1ab434e88f70da5505654486a9150e234a9a0c6ad2681503ea079413913623ac44394118d623e82a07cd690c864b466b08d9510a307ec34586a5113210ac35d8a25144e2a2453e89bb150e258c204840b11a6235495c821704ba05fc428878725a126a653889a8a81b03a47a3540b8d162264a04c1fb085e3e1e7c3860b280f182491e540581d23f62a01c237036e1acc1bc811f02ee08b4048809d0406498aa00c1b70d6619b408f822ca6931ab411f9348a7ff226c4758042a7fb226c7d2c6b1110e3e929f5c1b7046e1acc22993eaa7ef1acc9fb53fb9136010a9fcc64d267d010e359845300854fde22a822ea7eb27ec4f1524b8d66492a9f9c0f50059492e097924aa7e317742fa53ef8d661a74328823b0da54fb62848532a7d7047c11953e98d5a1b4c36793e78b9e092a9f2c3df182d4f8e040814ca7c31b9c4e553df94b2207a9eecd0b1b1a35ec1af92770fb243dc892832b228d2f7e5d68d7b1ae20d74084822317be4ed29edc691273d4f6625b84dea7af27ec4a1538d8d2a4e329eac24524e54f4e4d6891b8026288c48d53ab888e4eaa98fc68b03ea1aac98f53d18d7648a431d93cf9b0a4cfe439933ea79b06ac0e847358d5621e430c873507a94dfe358937ea797289c53e8963042d4f260dd925ea78f06ec31c530989824c229e2c653015605e40bb80c901fe014402684fd0c6a07a29e1c6e712894f060919248942328bc5084f83829a25364ea894c9eef3eb47bb829f1f0527ee54489faa77f0d7c1ae8baa83ab011407b41cd83aa182c0e653bd91ee4d9a985c6ad04764c2a9ddc6610cb208529dcc1d1276f4c5c4e652f38bc64bca9dac0e90b0a0522139c5e304e54ece02880f6a763207c52eca5f14b94ebe35187c111994eb635188cca757) (ReplayFast.packedGroup 6 0x542e0dc80b4aa13032407b5507914e23a2a82c1bb03dd540e2608572a74f02bc1fa93a6aa03197429954ff95064b9435e54fd8a12271aa7dc051095953e62568732a9ef18dc0f554f58cfa1552a79c109044553c625b93bea8c71a1431e8593091e518aa77c055096153b625887290aa953ae11a94e9824a04ac01654e7820653962d6850f24b9490e2d69242a5971bac96554e38f02271aa70ca3d0eb90a36146806ea9bf02a40f345e78736179a48fc91f0025537639892dca9b718dc0f754d9940228aaa6bc1b703dd535630b8566a9a716049df54d18fb215ac2b48617299f197c10f54cd89fa12349f854cb974a27ec44687d911a218542b554c980ce0b8aa63c8ed27f553163738212a98718cc2bd54c180e20512a5fc10914a152f62178bdea9771fcc2b954b9a5620ba2a5bc1ab0212073ca5ad31713fd52ce31b822ea95b070ca5654b1896e0424a5889fe92fb25f42fb54b193ce137aa57c9e709b552b6227822ea95712340c385fca953185c0e954a781ba155aa52c88708a623a2a51c533294327d44b3529f91364a7aa4fc063016552763d380e92051526e2b49499940225caa4bc88d11a152560818146a9270fb4a1a5491809601142a9548f8a9e0144258548d8cbe14baa45c8830726179aa44c65d11a1521e33088d2a7fb23b49fe526f8c9249ba3f2c7070a2a1f942b95485840e08d2a41c0470165514e1d383d0951306fca2949ff92e227fc5445481a6d22382a3fc61709b551f600f80b2a863061ca18492190b62482a3dc4b70acd51e650c8a3ea8ef012c25654758a221a02a39c0c901fd496e0e2925aa8e3048c2bb546f824605daa36c1ab03ea087a92ec7f30aed17ce92e85f2a8d71a2c35d81f528d328945e9821ea8cf084c1b6821ea8cb234430c81ce941f123c9f8852d13ea283aa31d3f10eca518651386b8a51b1a34247928d27e1517e2b288191247248c530545d837a00b2a2dc88d11a5516633e857aa8af123c899545590e6180aa29c3910309514639684aea147123c851544f8a1e15caa26c65f0acd512e0de8184933f267c26d5449884e08d2a23c89b11c9286e48d8a1aa88b15341c55443910e238aa20c8ed26fd50fe4028564a87b192c97a543b8d2e3e7aa1cc3fd084925f64be81cea86f0a2c1a5543585160f62960c28f258150ce9c784fca863216c301542f8f2e0bf2a12c89b11c54f3e44d88e0a77f14242b253978d164d0a998c38f07a14cae97392f5034612ba994c52d0cba22e2993c055095d4ade95b80f0a633047c97f531185160f42984c7d90ac94b66289802ca56f244c49952b1808e012c2fe5283838a01a60348638a4f3061c300526f8d321b3a932c79f1171496e0df802ca4af160c3d392538a5a159491fc9fb13e52a26353942494fb070c9944a7783864caa53ac697266129ce352931894e31a949884a6f8d564ac2488c69112212996352925294bf1acc9324a578bba496a52ac6a524ad2946217923e949316cc9844a4586a24efa51cc6a5264d28d638a92d894670a8c9374a2f84ba4ada4eac2ab24f1095e12b928284471aac111428184b20a0235fc6a50d7d0e2e12e838a871309741c4438d84ba0e321c3c25d070d0bce12d82f285eb096c17a42f784b60bda249c483092512562418494892f120c24b427584ae09d22b3c6a70acd17de2ee85f68be717742f946bd8d4a1af2469c6a911a5089e3558226843f1aac10f42258d56089246ac6a911a9234635488d091b31aa446c456d8d4e15b22b5c6a70ad5159635385648ad31a9c2b4426d84ae09b24e1c9d51385285e5178a1693db28bc4f6494b945e252a4b4ca2f12d127a651789e8922729c4489492b94e224aa4daca711369286653b8a1883e329dc0f84a2394ee29924ecca7713b125ee53b897a93ef29dc52449f594be27da4ceca5f1339252652f89488c3729cc30d49ef94fa27ba4f8ca7d13e9271e54489f093772a244dd491f938e247a510c9c714ad287e4e38a4493c3271c4f0450d9446143249fca23127d24b6511892c936f29544db495194aa2542375ca750dd5242e53a890a943b29d4528493994ea24e243fca6f10fd1bae51986ea943728e43754a19946a1baa331ca210cc5285e50f866293e3286c33149ef943a198a30dca170c3527b650c861a8a1b27bc286495793da143248fc9f10a1906ce4ab81b28027247c0094917922e004a489c91300254dce44c8201272d4d1e39e828784b20a1a35bc6a50d6d08863558220a687191435cc6a50d714bce325869f25e5235e35488d68bf71a842fd531b8d5a4c6a925c5b324950a263598288a48f09249b952358d624d0a7b9c6ad268d151e02085468db7096c36d4a038d62491a42cc6af140512ae24384aa8963121c25845e78bce21622f4c263246906162f4818484fb097c13e46d58d5a1b52369c6ad0da51b4635686d08d9f1ab436746038bc6180a2fec5e30bf918062f186008a33122c28c44ad890e12b2257c487095d15d635785748daf1ab436b44cb8912132a17ec26305f915de35785768ae71abc2b945798d5e15e22bdc6af0af523a635888e891c31ac447048e58d622392003c0071ee508ce3598232845b1acc116422f8d6608ba118c6b30461238e35888e291cf1ac447353918c9e4f3a97fc445272123be21d88ee9103220497f52f984c64be2940c2632501)))) (q (q (ReplayFast.packedGroup 6 0x21bc5e792e6a8c3256c8cfc6e7042145f63739460a2e345c48cf830322f946868bf8ff5061e4682af9c3ff21d557c694087970bd21a02af7c307211157b61559158abd713ec05a55e9a43e572407b55e78d2a03bc10c421b8d32192436942118422196c10d55e58ad2195c35c40bb8c4602eaaf1c6870d7157862208118abbf1a1c2cc86b8a6bb289c4f886e70d164d72aeec0530c05576e02980570bf9576634486b8a98b25bc07486952989575e32e856489c3123427055d5846619f431a857aaba70d6c7e755d18d3e180a982c7f111ce239431188850cd617f497a872d2609573e0748597028d48c62ec82730bad132691895cf046a297c33e84c90ae9573e31a81c10aea145c01655cd8af215dc31a95cb8cfa08d2139c64b04e5572602680510bf90466adc811924c756e411982310382498a9b4d36911cd027e08a811b0059024e04f809300594dae471936b11c9571e2d987ef108d571632286baab6708f4ad95547aa8e1d7aae1c2070461570631286350a0156fe3e095bd8a9e19ec9d7411d899204742ba55bb861a45a2ac6c0ad2b194f969f28408ab73080c0de822ea3b7476c249544b8406512a219c43304614d6e9ad8532a8bb19ec472543f83825172984c5950a1212dc9844a0f8b2a1424a1f8a0eab6f047c11855a58d365692adac5b90da952ce47a94b2ab6710f4ad8c11f046552cea5986d30c46189498354b38cda19ac22094b32b5f11044714be38d521a9c5f155ad887a08caabbc69b2aed56ae32785cb0dad56a60c7908eab4f07d45ef55a58b8a1b52ad0c7a72b41568e0748695042d568644988b8ab3f193c2e486d6ab3b04bc118559b891e44e2accc5190d01565eaaa8226ab2b10fc4735593942e2a0aa5bc4b7296d564617e8339114a23a2ac7c7af117156363b785cd09fd562e31286d2a48306ac9208bdea96f01fca5b44f58cb21aea273c4f509ce18e23a2c7450e8618e2ac4d5870c7a190431f8c26ab0f30ec3228e32ab0b123c9f85345a68a12caac1c7af091e47daac0c68f0d263832abfd2e50d7155f62db86d4aaef170c36a52958c9e1b4a4d0d295134155ce0fd8697042d55be2d286bca67f1a2c99f53c9815e0fd49e441d183a23612ab2c1fb042d07460e88c16aab3123c80d54678f82490a0e8cd672aca09041248c7703a23634aac8ccd28ce55baaaccd672ab233343209577175a06ac0fa8641031e1a446b38d9310be55f44b789710dce1d9498b821327e24e940e780e501d255caabed4bd2ac5556647e95591b2955ee7cd953caacb55942118d66934f1b9c4d355798d461f042a74a73831e29caabbc1f51221556e348955b245155966b38c77182e362c6c992292aca289aabac5c702e507460e88d84aadb27144b74c13802e02ca0e8cd67182609041248c7703a255bc60b8ccd28cf19040c788fb0d3a1a440d58bad083e3584a3394bd1ad255b44b8556f91de36520e8cc171ace31dc609824104920744666818f1b262b8e53a956292fb06ac0fa8641031e1a444be85f71412284c5e9896b15c6087a0e8c1d1199955b698b9334a93b271c4b041d1835607d43558641031e1a442ee8d67293a364c5d68d6111264e04488896112ca25a442f89c7262e264454181cf03a24fc445c80790a3e55caab5c8f51b29519e0fa864f248a1b3c6b885b101d2519c6bd496d9126216c4b6549d9006364c5d68ccd1b2a23d4453843511c6188cab587cb01fa52746b8556b8d3649143678d690afa16ac03f8d7b096e52da609cd85182e304c6c5556793c2004a609cc77031e304c3489229144e1d949f884831ace559c477956f047a36545d6956d15d21a440c79229144e1d942fb93f10e3228a498b86e7144a1a946b3841d1ac207ec10980e501d255cc0e78619035206b4ab5557380fa01fc1f1849313b226caab6c23d175a23bc6ca8ae9245228a498b8a270dce2894352818f14e6073430c81a9035a01e4ab6841f1ac155c602780f6aadf31dc6c5818f0d2248a451386e72add55ae2418ba50d2217740fd88990426271c468803d01861484ab5556fa67e33324abca3712ad55b65d286910bba07ec44c8213138e234407480df2ad71f643e9891eaacf31dcab38d84aad304bc2bd40738ae201cc00955679b16359c9148a271b26305cab2c6e7031e4e04ab1c41d1ac15586a3c8760aabf4954506555d831e1a44506955b944e1b9c99f55598876555e4439548aaab52642b555538fe22392aa8c6690d9d553e98b81ceaa9b16b42bb541f80ce507aaa5c48b0d0155263f888e6aa8f287c00955458102052aaa1c0dd2a8312342a8553f8f221f32a9ec6850d7154ee3f78572aa7310fc3ff88e6aa6f080421788991f0d54d61b7953385160b8a3b6c76d093613eaa98c33f07b1533e08494cf0ad154be0848146aa5b042410f54bd840252f28e9c7a718dd360615791d2982754b460986451b0154b6320863d1829476e4f089828ff7476c2f8909e8feb1fec3fa8706aa574bd497388cd033e1ca42575529805a0814093822caa4f1f644468ba5299623540818427046554960fa8220aa47132c31c54678212519aa90c10928f5547e44989c6aa3b1e7c2468556aa3725845e989fb29ab535410f5519899204b49365517a76a202429955158c322342a89c7a7205154464e18a84a63b0e3c98e550fa4aa1aeaa86d2e50d75) (q (ReplayFast.packedGroup 6 0x3c8e4c484571dd71ab431886b30c3e093cb2292f71771383e127964503d92ee631786312c91262622b89891cfa39e422c8e772c8a3baa4c4d44513123cac5c9cf1108b23c824c4d44508ae19bc31786ad0c621acc3328f23131259b421088c504a2093c9fc966b07aa0a2c1d183a51972395c771816b2c3215545dc8b931c1e10b42158cd4acdb115c76149898c5e18c44c44f23a88a115c35886ad1e46240ab2ac0a9049d3c8e77e9631118a3c941878f231dd54b0e02e92c313013c8e79286ad0d66093c337866502d602a479185550bfe14a4637544588ae3c64b1852c3925a021278cc16908ae3bae35686310d66187cb1a862f0c6220ae1d283d48273115c737882b1da604e478c9654827304e44158eeb1da53cce2ff8c769dd739bc22b862f0c62187c7758eb91d863ccc1ea8371074a342c2ff81eb07be2fca799ceb90c5e18c41b883231a163aac1eb829b1e653bae1d683af073a0ec47548e9f1d6a3bac766482b9da63acc737882b075a0ebc1ce83b11d523a7c75a8ecd00760c2cb2e4e59909e5112415c103027205d475981331cde115c35886ad1d72116475e882b118a3b241878907100620e47628e591a164b0c1458eaa90571ac43568425120a103c401882b10723abc7658e591e2f0c04b134edb855a342a761c6b10d5a240a09cce6f08ae1ac43568f171d6659b476d81391d863b4c41f8906acdb39bc78b8eb31e3f3c7cb2ac62f0c6259ac18d8eaf060a3aa41d183ad07a94bf635886ad106e2412799c3a31d513c7e22b8ed31e333c644628ec906120c747574f198d621ab42128905081e20dc75783091d913c5e22b81371db60c2c18783011d523b2475783ad1d72116475e8ed3081e4bf276dc6b10d5a1acc5c48bb116ea2ea40fa842d0d16502c7c38ba3111a10845d74e5f9dfa3c5415c8e609caf397c72b8ed90566397272bc2b9055a395a72fcefb1db60abc72f4f0d9e420aec7994f059e2a0ab476e4f019e020f0c75e4f019d560a647544eff87de350276fc1552c613a8e128815d03d93a86b2a8eb29c1f383c75082ad1e0a149c73b4ea19cf2149c78c4e0f9ce2149c7704bb98c5a18bc318861f1dbe3bfc1568f169727187c31886ad0d66093c0f6866525ea19bc3588b9302d605747bd8e0f08b239e478f8ea31e2e2ee478c4e0f8cca187c97a86b11e1a3a847808f051cee2ee62f885271c1d2e4e35886ad0d660944759835d172610a45dc566b8c5e18c41ed839d07b159a636d8995250a095ab33c3cb07860efa775c03b2cb93b5676a8efb1db20a6c7744ed5acce3b541568eeaaccf0a8414c8edaaccb4b7c1c55663909e05fc1c5565d909e05fc38d965cacc31e0c179565fac8a3af2b2ed44504e9596e1c3854d04e959667558ea9053a3952b2bc1971511595675582a11d71396676282bb1d710a8e72c82990546395a72cce59055e3b52b29c77f0f6958a62b092329a831ab4359824e9a7701740444d11838e021265ec0d32c51317e35786b10d5a1acc69d8cbd1a22317c6a056298d5e1acc19882e102aa58a295dd2bb1a19594614582e0ac9f0fec127564dac623af2694c71b109e2182635c6ad0c621acc30f824f04a202440f64c63849e3b4a630c6ad0d62187c6318c6b2a6e1a24343868518d23174630887325f5330e19783d699731ac43598cb90d621acc6618cbb085e34a2661c6b10d6610a42158cc2ac9705540f64c0f8c5e18c419d83d68e931d2494d4ba18d6218c430f8ba1181e2b749b881eca8131a5c44994089e373c6c4bc92970f06588ab24c32307ad591e1ff8388ac8b1ab4359816904a1590e02f8286ac771ac435689069e171abc35980c9029e58a2776ceed06520c8c7464eed9d2a0a161928eec8017002c785833d06823ba41428e9080171e1c36d82f31d22002c19d963b1dd13436030963a9973343465c842d1a3559060308286ac7f25e49678280ac7b0fbc0f7563b8e7e0a1ab1cc6ad0d66093c754553387da54cab1bc1f50d16084a69ec58f0b4a34f2b1ac1ed049d54f631e953cac674f2c35e4c5fa816317ab18c6ad0d660942b17c2872c5b1d7cb15ca1f131d58a603181309e3700ec1364ee39dc63c6c77d82b11db53c1e32886d29dc73b8c78382b51db13b8e15682bb1dc5589e0608368a43b00ec90e49a189de4a921b4c78706d2268417952c380c21cf41b492c3050d589604489e1125d588e06082f2ab6f10f4adb56218ca2091498d561f896e161c2b3561d8ca2091c0f555b7847a56da704c12f25fd37d63218e029bdf37d46f785871c1137b62cc858d0b3e37b26fac5810b2637d23f5c7eb098e15cab0dc69f0a1e16b43df84a30a9d58662798723009612c2a97c5852a5d585e32185870d7158560c080d10059576632195d8ac27190c35f5611838610e411e8232ac1f193404e819f03d139963458e650d75299e4278a66ac1b012c39184f3095d582e8a690fb1026451aaf6c04f01fd3dee0ae816b0aa13dbe35086a325b9009e00d802701ed3db67b782b1054a0af47b64f6f9ede0adc14f8f7a9edf57b47b75277a4ee3632b04c01500420692b03cba318da03a46ab5605841a1a02b01c1db016158064a68a30abff08e4117557b8c7a55eaafec0e9029957ee2d586ceabf3091c7b94c7d98fa03bc0738bb498fb2ddc0758c7cabef32040738bb6abeb1e5c1374bcf8d42) (ReplayFast.packedGroup 6 0x4e61ee813907de1acc60b8ccd0dc2358209cc3ad001604e476e816b1dfa094c0b18ebc84a7115cb2641e188ae597a0b5c30d05fe3c9497c8ef282730eb400584570d621ab41f7816b25f204e40f089031dce3be417f8f1083c30fbc22b86ad0d662314631413988ae0f0c1f7816b07620ebc1ce8329065604e47528f131e723bbc74d8f3702fe213c030873f07164a44944416b875a115c35686b3049e05ac7548ec9061a3aca0b5c31d1d523b241838eae8273231497e400b88ae04e40f0826d066a002c748830f1d320cec74d400b866a09b412981e1001604e422b86ad0c621acc30f828506822e4c19d83a908b23c241888ed9076e0a8c0b543a99df60c3c78e433b8d621ab419d434188ae1ac43568efd061e3c94795833b918a240a142cc6b1dbe0a14b36433584da094c0f0800b0272115c35686310d66187c7358e791cee116473e8c6b076e093c151d64b04a109b6129813908ae1ab4359826d075239aa136c25308ae1ab435983a904a60784005813908ae1ab4359826d1e320942136c26d0cde3a2a129c1e1001604e47438e6f1e3e3ae4759845906023af419a8eae83c3002c09c81e104a63a1c7378ebd06520a8c19d8ea085470cd41a0833b1d5e3b2c75587870e7e588c3a4899484a7115c35686b304a60a8c1d4c15904a10a8e12981e1001604e422b8eeb1d29094e0f0800b0272115c1298e951d223a6c15189051d261ab4359824f080e2e8476d8e8a85473a447498e9718c24b4a129c4570d5a1acc1298efd04a205541d4425388ae1ab4359825302aa0942129c4570d5a18c4359861f0546093c0f683b704a50ea660783cb07463b541708d0a8547115c316862f0d5a18c4359861f1cf63cacb1a8e61027e397c68583b7197a0b847798ec3067e23147938f251012589a142c3a9181d094e72b8d0b06760b820f0c139001600ec0f084570d621ab4210825312062e4a129c6ad0d66115c12881591d863a6a0f0c03b08ae2b4c769416b88ae3502005c13900162ab4743403b8d621acc129400b875a002c22b86b10d660fb41f7803b02d60784129c25319a210a46b14253885a10ac66241e188ae002c1d683ed07de00ec0b58cb906a259ac19883251de239dc1828ed882d719cc338838f2cd60cc420d403b8c5a18bc35686310d66187c75e8e7b1dba07841298e6102b200ec0b58efc80770abc14e82851df9002e1d6813908ae002c01d83291d1500ee22b81390016109c01d8e6b1d0e2624729826d0546342c14e8eec85471ab435983fb06e2094a136c305063a3a3a01dc45702720ca4005cc6b001639bc7358cc31ced002e6358d2b00760a8c7598e9103c23974005829d06763ba2005c26d12f24b3c94b833500163bc2151c6ad0d660a8c7438d432c9e342a707c84f0719350e14c83c31d190a8e2138d431e02078419d82a29a870fb46854d2b9d523a2c6618ed883c31ab435981e102aa094a661c6ad0d660f0c1f683ef1a16094c0aa82a298d731ac6618e8b1db20c0419a8ed699870c2c1828e91066a3bc2635ce6b1cee39c417f83351ce505ae1858d0a827305ac5568138957b0eb41d7839d07623b9c7528f131e72213c0bf871b0a9b0e342a688c0955b115c77f49898d5a1acc0f0816904a50cde1d7839d07623a94789965d1e7105ae09c862f0c6226240b58337155a3c447428abd1a1631ac1858cc31dcd2af619b89890c5e18c414583d7074a2af2635cf111d0a0c0477c4abd87460e9c1e58e851d4a3ce47738eef00721c6c46080612c7d2ab609c84572c8a04e422b963108ae04e44c4816b0cde0cdc35686310d66187c099824f038e07b41dd8e851e723b9c734871b007626fe96188c08cdf58c40b4966d07522ee219bc98908ae0cdc33783231e423b9c14d8eee8cdf1ab431886b30c3e0edc70743379312115c19b82970d5a1acc128824f080e3b5472b874707962b2405583bf0e421dda203c6310c3e0edc56e81ec866f3c34788416b8272262422b86b10d5a1acc791840704a2093c0b58ee3120e240c4628d2a82d7040c09c89891e46101c0b584570d5a318435889bf1a2d05ae22b86ad0d66093c0e382510266318433986710cde18bc35886310cca187c1fe8425118a230c9fc948b120e34ac7718d4307ae09941d2839118d607b40b5809d0156155442184ad0fda1f9c19b87330e0e036c55e8aac9a8719cc33782612cce0a4c197819d032e036c56d802c9a5718bc318861f07460edc1eb81ed067a5862661c3a319852e8635686b31741318635686b304a2093c0549292880f04e479189890206115c35686b3120a101c5d0d65504a1101e5d08457027226240818f23120a2b2456e8ad30cde1ab435986650c3e20bc41c88270aaa58342fe8251049e02ac2034ad38d621ab44dfc4211205101e21384570d5a1acc21288c3077e599c1c28ed5068e342c62f82eb1a2e2b4c0fd8407137e27044fa92e518c2350c6988d2b0d2203bc247857f24a131869148d449743115cb1d4add8e4a5922569cc6118992af635686b3005a2e84569940b15792b2635686b325ed2416339866f0c5e1ac435686310d66187c6a081ed032e0edc1d29631033a395c0b98839120a10841eb832f05160a4c13080db005a2b745698abd1592502c556566d8d5a18c4359861f2c69592616c9444ac3305ac4215445809209f297bc1db049d))) (q (ReplayFast.packedGroup 6 0x17cc35c4ee78ffe23a433d85770af613042ed47938d021e4c3ff8518814f029c13b82e09dcb4ac40f44ee394ba273a770c1ab26e53b7e34995a11dbb4e6422f49df8c9e16c44ef4edb948a0d5c6854a539432294a76cc5090212087ca4c85669daf0d7c1ac8d0a9dab0d5c2304ecd885a1b943308a0a9d97485c85385f1240d3b2676288b89d7b3af488d4ec58cb25402761c7a7065d3af68fa86cd23e13ae622193309d6b0804755c42919793a9647694249d4312242f2863899173a842c08c8a9d471a1c35b4ea18afe164c64d4b93864e0c8c474439582360a4c5c94185872a061274dd1711d360c3417f91c49d37478c18391b49d33401c29391cc9d2f1bbc37b8776830b06d40c24e958c4653da037c1b900dd0a36262828c9d27099413083d697271314037490581562e4c4824e918a0613f439192dc811f018c02280b4811b177434689ee80030234000808e8f4b06ecb1e44918b2a1e94248852c9d1f1fcca814e8d8402547a745c1bb01520fd40f74e8788a2221c0dd83f528693a161fd94de90b304a442c4e7d8892570a73dc231046619b4ac54e799136238c9b58623179d39de32785b10da1332e3d387af199539ce11982310c4a19b43684e718386113c1194e6f82461ffc2bc4e6b8fb2160c40e4e698b721b4431086250aea19f41164e618d1a561272fc6fd04c2098c3818801068931f663e96069cbb1a4cad04def81a656426f6cded1bdd395e02396028a1b1214286497583ea25d219bc72d066d094e16582529cab1a6cafd4e53836e57fa6ddc0cd2bd9350e0e193f694931ac45244a35807a28d2631c1b718c50d0632483409a831944afc4d2b848252ca2fdc64b0bf50e5e1cb88809a030fcc0dd961c99b31f64aeb88d4998722342168f86917b10244e089bd0e962a2c45e4cbda532088a65cc6b70b3e28ac52e882098d7091c10d4c6384724c92486c5e3121931865e986ab112626ac1008611138d317e4439378984314249294c0f8a121a4c92b4c05840e1acc45086a30d012ffe103822c97731424b0f4ba191f6086a5c9c6fb0de61ddc48887729633171c2a84b13aafe2a0a588c6490d324b9a569c48b091216e409185749593121c245869b0b8a153a55ec48709121bec379864f0b9613ec27e80ad0ee526264c48f7705560adc8b04aad887e11fa519c5c10c59283e243864d034217f24eac63f166126fe169827c93133eb48d6829d233524462e6862c8bf33db42fc8a3322be0abc7c04905890e12243298500917b080445ac42f11a61fb630c82208c5f171c31747498d6217942448673910e4f1a337c42f29e519962d6862e8c6318c42c08593162518c658c8587162118be243848b2af118b624384890156194c27e461f8b76122c244953a8bf33db47c69179053a46922a6c685279654f228bc2d50509101eabd82208797070c1ec4117822e145c2ba43a9896e1a54323848f031e4fc49468a0913f6283a1a0c6990bf90cf607380e9198d0cee145844307b10cde2fc84b0866b190448842a386b60a8a197c8b50cb222f2151c7a910390966328923482d71af47cd822282cb1fb43f3870680770a2c1eb400b801600ec31786312639002e01d84570d621ab42108903001504e612c89d48017002c14b803b07fa05aa005c1650016115c35686b302720a8c0b2800b08ae0cbc0af804507060eb42788ea91d563b4c757883710763b247628307053e342a197c2a300160cbc7558e552cb20aac1428ec4865f00ec1fe800b0cca187c72a83ad075e0e741d88ea925ea3a7c75a8ecd006a0d040bf884f0a990a8e0b2803b0ce619c4191831b073a106a129c15f283d05961d6803b08ae1ac4356816508420ebc4818f111dce3a941a8803f066d059601d83fd02c907860b080f682cb05940b5cabd075a0ebc773803f1d49059601d845715a5058e13182fd0e0200b209cc16304a100ee0058457007605ac15181c702720edc1dd81a102ca3c5476e825303c20d040998ebd02ba054473083cb1d290596005845700760a8c09c83a5076e2ee40b28e5715923ae475482ad1d6505963598457007618c4317800b054604e41d283d705160cf41978c0f177206841dd83b7038e1ab4685833504a20574099816507523a2c772833b1dc10ea61a083a91cba3a441e5c035137d0ea617f8e8f1dee3bd419dc56118bd0cd619a8ea8854705ac00584570cca187c151833b07460e9c1d292f51a823af41e58e9f1d523aac01f8341118225e4967828100be018472a8f0b1d0d0d06384871d0e361c5c7968f3500a24afa19dc2a302d600ec00584570c5e1ab431886b3049e0cec0278ebd17720f5c145832f1a1609f47598eaf0e560c0c764433b88ae1ab4359824f1d7a1ab4359824f0c5e18c45dc83d705160cbc6859639066b3acc17f8eae83c33c140f042a38076115c35886ad0d66093c75c83df180230746258bf928163102142c72504db013c13e41e19dba3bf415981e11cc105ae01d800b08ae18bc35686310d66109c1ec83d505160e9465c813902d60f7c1278eb882731ab431886b30c3e3a8c0f5403b88ae1ab435986650c3e0f741d783b125ea04e401d83ed19720d4414282a3085633641368cd685471ac435686b31a0209b467e42858d621ab421684291b7636d4136d3a3245105ae358816b085a10a4610416b8d621acc5ff842b1809) (q (ReplayFast.packedGroup 6 0x37627d1cfa3231e0a748d554db88a22e4c1ec53af8d16543cb1b406f852601ba6e3c58d1b8d3a461fd966e898f131c31c4a3b8c6a3a4402a84fc91d7188ca6d41b5836a065c0f448e1888628ea3f1c89b11d64ebc3f188e0adab063c2fb56d3831e4cfab68d5c901fd5b3e0c392eead9b4bd4301864b25495b2e0819436ad930dc4b284dd98b0e3762b63c0350e2e2302b56d6ad08b90cde02a8336ad8b0d6422f56c3862243e2b60c59f0d7d5afe39884b0ad7b28844c756bb830e4ae2a28c5fd28a24bd2a69c4b72c2628944fd94d2ad7354344e856b793961182b5ac1970309035606a8170ad67194c0cf84a0a6f74dec97a56b183ea085ab57c26504c20f6ab56c9cb0dce4eeab55c7c10b8e2112b54ca6508b95a9e34e88f70b9e1b52b52c87325d55a8e42d92ea90d321a42f352b58d224e940c792b49e3f071478f56a18206493a1cac4c11cdd025604a81c507294ebe475889b275d047608e8d64ad3f221c223950707b60ccc20d569d896e15fc26d47298e521c9c973569b809a0692b48ca0512ee087aa7bc7710e3e5a425c6c6250c462e32a08d4f70daa188c3359410ad331a5c3d7965f2d2f4e0c45c56958cd64712b49d55f2ae55a4637b87c6ad1f5a3c2cf85871c415a3e6fc858d1be50dfe054837ead1b1e442f4437f86fe05e2381c7030f8d5a2e2528550ad13170424c8550ad0f2a0c97286b6ad0b21b4a455683906e1f2ab40c3ed2bfd59fe1d283d0acfb03a4b3c567b920244b2b3cc45f27c2085ab3bc0fd01d23f4ab3ac0e9091e295ab39c035118106161048184a9db53b42a856718cae085ab37c0a3033a079ab36d3e12cbd59ae2e282ee94c71bac531565f8d2a597ab33c6692491597e0778216acbb0e14204565988523992b2ac67f2389593e10088bcac9b171c2a9564b945e254e0bf8952ac931e043da51c5910e11448e2564590ea128c301563f914e5642b1dc385077d36463d38d90ac734d9422f563586c6117ab18c69b0b861b42b13ca451db63b5c5cd479587de1e52b11d3ab1201254e4a989ac8cdf0804337561d86ae117ab0cc0e7042d3ad608483631d693aae1b181091d5558361ac8460abb74c4c4e55299ab9203e2459c52d242e22ca250c4a125625724aed805884434a64110526ba4d61fbc2db86690cd615cc31988e0ac0f1e9c34b80e90b3a085c764c96712d627d45428ec8a9e315fca7856039f524a42affc28b110e11441ec54a18a12528429755fb92be28ba76ec8931dba22daafcc363021232f2af6c5ab0da1575e2e582eeab8f128c58854afa95e28a2ae1c7070f721e7628882fb0f39568634486baab231fc4948558b91e255da78fc8871e3d561617c841aaaff289451386e7138a085c34989c70a4622e2abec7ff0ba94ca63499328aaf74e0c10b557994ba2a02aabc48d2585546e08485092a36085aa9dc69501d20d8c10b9521a7c21182a8fc42d088644b2a80c35f08c153de2e788f10dad53ce07494a32b45537e4a68a12a993110c14583730695509e4449426a78f042428493c6a967221ca4cc4472a0d52560dd83f503d95206349958ea8f31a4c7cf487190e221ac383546f91ee16dc93754438f563f72a1ac64f0b621b3a9e3c22529324f1aa12c88708a24a323cdc79b0a3149462c29250a83f499c34053f78212142434986ab040210a444982231db225bc30889ee9dbf10a476f4535a6a214d29e3c5850acd4e8e90b8534a70b165c2849520a6f31e9c3d58baea5d71924975531d8c9e13042d884fca557122495552fd87da4c4297bc94302954b4e1f6828b1d714b0e0c38340a57f1924ae48f2aa52703ac8145291910e1144474412d898204b2946c8f12a9149d62ce80eb0f5614ca935c8f10fde16dcabe92750d9d3b663558ed8a4af14242c1852c9db3142408485851db2087c30689ef12dd494e7a18f470d9a3cea917c5b90239485e246885b162147d6443845111cd1dc638f8770a3e3208c1a351e38d263bd28efc35108c147364e5866126254716471938511d121be43792f4a36b0a2c1b88342a35b16d4935519ba57a12528b8c0ad0a05429e28489fb138e18349df4fad8a160da27d0c6f30df61dca37ec6f50dfa1dc27cdc6f30df61dc23a2c7450ee13e0637a86fd0ee53dde37a86fd04c2097c7b6c77105c53d9602b94dc895712b425592a500961c8c1744f3981723daa79bc7ab10413cd62da946e9e5b1bbc37888ac9e5719249759451068112be27792b1095d3c9e3d5835b01d64032792d25b0c713c8e94086808a6f1e4417e45318a62195c29b4f2185d20b843a3922e9e3f0a4c1ed4f1d8f4e3af278cc71f0ee21bdc3e24d918f5e364278ac6230c4a0f52429c85311593c4e21791ec9e2323d4786c43b28853c2e784911a9a37224c4468d1a84db1cbc1364f09a112072c7b24f0586aa477a780c1ab2a5936fe449888d1b7d3bfe44388e69dfb167489e4efb86aa4752746c6ab1d193be62c095e28a2b23cc28a422797a6089a28ac7ef0a292d861458fa0921b16ec3f9947090b31abc260890c825b21642bc812d0059280e2c9859b16c1145652495c70cf614543b49480886b10d45014ef39de60ba277bc7b31f3d3bd6449958e9de753240594ef180e25252777c43b11e6555a776c89128f13bae3d780eb0a653a3e2d98e8e822f130408b4ee980ce02d22f9c593091e) (ReplayFast.packedGroup 6 0x43143a197a12196010401e97a30706431449bc83b21a900f63a197a121961564867813302ae057c0b690331f96433405f8527126e200c414803d15ba0c4485449378e2a1bb43b984cd0e4a124c85489e1062224dc07857a388f243522acc8330ab10b3e16e82cf21895e862799784a5774aec460579f860e095abcecfc1123a3f42bcdc0f7019608b2bccc01f002e02d2bcbc01f002e02c2b29c8072ca55e560f284f901715e4e0bf8192af23213c1c5578f8e3600fc460493f822224fc4cc52058e2223028fec29b118144a68fe91290d9a4812bc6c1c329125e2e33f8234af1310b45375787847e56aabc2c7230eed5e0e2e5864f0d9d5e061228f06a6af191c9ab4f39826601fc79c559d887a5672bbfc0550aa15df647e86d6aef704bc12a8e70aef31e9c34b888d26124c4c4fe5777848e3c1ab0bc9fb17a607d4b0b54a18d2a4bac5888187091a52841084e698b7239a2a85c1eb2a16079abbac1e7095e0bbaaf9d12d2be6444248ec17f0be2213c0c9891d10c95b960c996e5092d5dce0c0820caee328943ec96a28adb06ec2b6576f8d0a1a1c3458c90aedb07d4a3486bc8adb090c2b6576b8dce289c35e416b83ea05aa9a5c24301564d2abb4c23f24e55d9e2cd80eb2e8b5d04b00d60102911d363a692eaae875d0cba25765a59e257cb2186e307155d8e92a9380aec3444c86d83ff220158560f781eb00c6011cb0a575f887a11fabaece9507a956b60db82392b593b96326819f1dc95d6e0db95b2aeb303d40bc517d8d2603a48be9572aeaf1c2c39e84d710221d7abaac70f0272124c4ec8986aea7163cb935751a7264baaba7c60b0c2e137a0e4c6470c2e072426f539b8c9a4e6a250c64b09415d36150929a8f331e6417e574b944a28c44dd9365081211741c29700ae93223421681f50442117c30c8a70ae8f4eac12556a393f62e942b451a98d1e5caa8bac6970dce27149c0905b1f3d45864b08a79270250ec82dc1872d45292e47a821a807b0eb438a852b007a416c3bf87b514962934942893501e202fc13a9044a0b71c54295803d20b624cc49b9285149e09d43da877f22c1416e8d4905b007a14ac05f80f0854b45d48c282a522b55d1685690b1057642e2ba1d74305620ab488c5743a1ee0ad48775523a17e41d42f890b484d709aca9155e593f62f4caf257418d0e166c35e573f94b229844fd92e50d7a1afc32b86070ac95a46353868729f94f5e9eb93b4ac6f1684b1b482f8b7e12742a78551105e011427f5489910e23a22b4c56b0ad21854a444e65941a28c49b28a270dce28945d289bb0d16191444c842b03f623542058e6508be085c1ef8f169cd30484734823f0cd219b42ba8635045923663f996ec8adb0fcc9ba4225844a088c30b86190cbe19842b6936311b1545e284858502121a5407481f5043e5a444b7897313e22524a8b573d836e08ec119403180621c2c295973b89aa124ab9cd11f08e643bab9bc1f504415cd61218e8aae6708e40dd83f324be029453b57318d161aeab97c0fd1fb95cb607e934cae57063c5375729840210a41115715885a2e945e99714adaf27ec5e996d6aa8b0d74aa254af92e652bc50086070ad55c9e34486bca99f04245e989fb2e16109c47387d1299d5c965139723938a0a3634496e28137026c1464e69847e39a2aa9c43f2aa55c8644185e69cc318fc730408f829e023a970c03d25c157a62f195e8aa571a84a954cc38d12330a1d4c58307515c7e2d08e02ae3b530c473571b8d123bdcad057198d125b9a45ac201174a2f4c44c88b4ae2f10b43ec88d6ad230424b488568ac7358e45185315885a4c52b8ac223044a198430956138b42584ab50c839105e154aa0ac7bf109132e61398e0494e350544e448d797a62e9446a88d70cc21fb227ac42d139227445388ba525ca13d4309447d8eb232e223dd6a11c4511de23e847708f645fa23ed18b08fa45d2b89c88d11715c465ce807f1a595c3e1398e06ae1b1ffcb764a6394c6218266cc8d70c2a33626ecc2f901b5372e1bc970c9b8f371c6ec8dca9b8f167c6e3555391e6554ab86c09f02e55c2e4fd8bd30212513611282230c2e5132b84c1ab04495c1e3918842ae0b217442f8a1aae07221c22896af2c0516d674b8842872b16d41ca41178b6a045a3b3c7690ecd5c061ee83d48ecf1d9c38356ff8f5e14cab7ec7c30fe9552e2f2954aadf721e41ec53a7a50e1cc49d384b0ade75bcc5dd85a51b955be62ab85530a1e1762b7bc1bb07ea00eab7ac09729295bce2d0859f178512ce34484b286770fd419d4bc785263ae25e0cbc727f22f02b78c0a524c15bbe04c9260addb048c2d796eb8a1e15dab74c62329255b9e3d988b8adcb25444ee56e391265b863d488b88b5b143c2d68554adbf0d5c1ae8d0aadbb01c40f6554d8ede13eaa0fc50f2a991fae2f186af0a1e16b43f5941ea7131abc9c454d593f62f4c330865d29a95b6e25285fca4871abc28785ad0fd6490c3df87b92679534608494d0adb3276451f56d78212533a79bc35b1e6d533ea6786170ad559be3d4835b104116a63ff850f0b52540a6f7cdef068958de03f814aac37163c34386b9144a2f4c4fd9616a83f586ca0f533d8e0e499c99e5595910e5652b0bc5092bcb0424a6a550f82064972a57c97317a6280451295e4a6c31a8c9b051ab8b0e52bcb0b4dd98b3e))))) (q (q (q (ReplayFast.packedGroup 6 0x235e21688d69f4f3e9c26a9208afe71a2c0fd963381ce58ca91ec6110c1e48f22b4c977152225cc50081090fb215a2aa8c64f0b625544a814613951625bc44c861313555fc61f9824708fd51364fe896f28995d2e0fd974aafdf18240e940798856113c896407380f201cabecd7d91cc1577602b95dcafdb11cc87857eb9a8619fca5257e9823e39c2bf3c691031e10a453757e580fe162c0a357e387e6221c1ec527d885a22d493e57e1840208822b5c4b70b1615aa775c5091dd5227644e948aab1f1a5cac757df8d16039c1ab9600afbb063c9f857db885a4c7abecca0913f653c2bebc1ab03ea10b491e57d5a6a222e29d1c96712d627d454288b9065e19749d157d3acbe1984a4056d58d225b52b8ec461276f4edc0e65617891a136aa2ec7ff28ba5c72a97c0e92c2e250ca9757d183461282be7c0df1216275c24b57cd808a02ccbe5c01f01f15f260c38210af8f1a440c78212a8cb1f44a3257c58d2a03a492857c38d521a442ee81fb145a2264a4e57c183ea330abdfd383258d5ef64b086e7174a289c46986090d755eee10381b7046e08babdcc1af05e95ede3cf971297ff06dc11b8bfeaf6b06dcbd9c44929095ec60fa842d042e25845e98ba52a4a1864a2d57af899a123c2cb8fd929f644ba38fc2470ca20fe40d0871f03cd5eb61ba847ea7c70d4c9f157ab814607b2b00d6010d795b76230814b07ba5b72956c103026e4ab411a57a982065e9e3ff89c2aa3707d407485852a355e963ff88e4af4717c445b57a1815207b273ec11f1cf94e861ef93a09297252c4e845c18cfa19b42e0849d01ea154227ac1b709e95cee132826107a14576387973a9f475e848ae82ab1f455e8613382b71f455bae143962b0eb94f5e21681ab278d486e28493d70acd3d36837906509aa3d32907cfaf2436135490756e188aa04bc474867b0cfe15ec31a8234a4bf0fec057925e81af4a043c880d705f95ae60c392eaace70994131841aacd314b440284d8acb71bb416e82df03cd348eb138d672cb6348c1ad8b96acb70d4c1aa8bc2aca71d6487b46738d6219ca034c1b900d15846b0890aca2cb0c248b25611a1ae0c147e755ed8e3659caa86c5450f951e4e35888db0f25521e21681f5111a282c30c86e4a8eb19441228e8aa8a30484b08535b896e162c0849596a55306ec0f683d9012202ac13547cf8b225b5a24ac23b0ab10bd61f392a92f21003e019870d09aa17c424a96d90ec1000e3e7899505ea000c007965a8f9f4a144d487ce8867090421953238d2e03a4b898a8312d227e49ad530793f62e949df861511a1360e3d787a71b054c0e34d95eca5bf1a5cb7052db91fa567a964c8fd2aed48e62208239036e394c11993070c4658528d5c7b32bc5466e47a912b9e2219acbbb510d912648e2885d6b908bd4356304950ca1a326f454588d2a19b216c963508b88ae471281fd4750e0d40ee09789c38b565baa27ac23b0ca213d4b9e46db8936499a27ad615045d05f64e484f514ca2e943049486813306e404c925e81c710a4284869503ea1aac4e3866313de25844bb89c313fa085c95c97291356102ca78803901c605f408686db1236266281cc6e72cbd3ace21688d724f93a7e1c7841a9d3b112411a49378f7e1c1a419c643096e46aa3a1d2b128a11c7e34c92b11e551c760e183b28b4f1604af1969114490ece117932304690b3e38c85a684e31c8c25842578a4a134c249403d859e0ecc1d6803d04ae09c438e832506360c9c1e090af2072436488683072cd11c761ce90c68ab3194436b427184e215622d3c5f125464b6c43344e38be24a8c96d886284e34c0c1e0910a84af41f41e09076807b0b3c01e83b3075a095c83a907704e24c0c84443c7900e169a138c3c321021c5c3a383c706360c9c83c908b060e09c44cd8a4f1d3a3a7c41984e3210a420c292965284af0b3c01e83b3075a1c7438f82570e8e1c843b9883b064a0f0c18d90eb126e43022d3c5610b4d095e38f825707860c6c3a14833907a139c37642578e3e1c4c42783250e8e05fc191831b106624dc7578ead078e138c86f85f12f2226b44d7895f257a14e44bc854710ca1ebc12b4e5982ce03f249bd79f0f060c1c4bc929704e20bcc062903a906740c485990ab0f0620ca3a1d0bf225643a4bcf92c904e11c7e3a1832502fe1c8438f914f207e213c191831b064e449c872914d0f0e20ce06283ff05ee4b7c1c647438e8e4c0c3b9883b22a11c7616783b30e3a1566867871f1066156437b87c7118a435238ec71d0762434a38ec2cf076605fc72c83ad215200fc38e90d108d65e7c12b90c306223f2c86a883b0dda0e0c18f8167235a40cc86688070ac238aa38ec7412f410ece01e82cf20f6431438e83c121da1c943a38777099a3acc75883c709c643cc020817f076643f4bc887190be2466c4d6471da0f642b4862803d059e1d1c7598eb1078e0f0427190ed21e61c741d890fc8e3b1c740bf803f0be2213cbc889ad135e257c95e853912f2151c24a886504ea13343d787770e3e43e201ec3c9059e41dc862803d126e3d5401987430ab2433c31986230dda1dcc26687090e4a1c8c39090a9219613f486985f1092a4af44c0825706223f2c0b3846b07055e862ac90cf10521bb43b984cd0e121c9439187212152432c86985f1092a4af44c0979f0642430a01ed077059e) (q (ReplayFast.packedGroup 6 0x99a1a6c04521ae057c1a680f683b301940ec80b0869b435c16d815f07de5e5a13fc82909d200f431c827f04cf0f141a640cb853e1cf4030962e80b70c3418390d706223f340ca8f5702be01143cf82672266016c002803f04d241e41dd83a501fa03dc5fa90d9004a0e2497980cb03490e2600f80b30197071c17a405b84ce44cc186830721ae0c447e681951eae057c0228eaf0e2e1e7c5ee805b20f20e9407e80f70a26032c3db90e305be5e64bcb84f309f213dc274914f03ae18e42a792bd0cd61a8c4c091fd21860f3c20d838908491ede3cf830700b641e41dd8bf5074a436442783111f9a06547ab8045061a435c0af80f704ce44cc38b82b5118225e44bf8983259e257c5348a1f0a0a34a486187a905961d8c266979880b7099c8998307032a3d5c1888fcd061a435c38b879f030e43ac4bc898113064b3c95e8a1f21ce1edc15a805b099a2d642668307032a3d5c38b879f0f56204424990e109de2d8a02dc05b0596430c39e815f008a03dc06496412069016e0af8045016a016c03393472185439e38b8307061a435c1888fcd032a3d5c133913321d6260495e815f008a1e7c16f933b229e02d40478067206a430cb2d829b257620a4873514f860e06547ab871704ce1e7c26684f309ee453c870852509254cee02280b92f2e133427980fb229e457628d8492a1d7057c02288c123fa0a5c15a90c321c6019c12981bb016a13e40f5438988e643aa0cac267032a44cc159879f0712453c01a830706223f3418690d70e2e5b1c4bc8981259e4af412b90e102ce0b24249915d099a438c41e933b20f20134a84903500ba1bb4166828121854cee2a390e90e420e9c86c817f2eca430c96ec2cd26750b2628d80fc832b0c3418390d70f3e11ac1338389229e0c447e6819505ba0b241c192dd02ce134c87052dd806a1c5c1c1813302a6059caf7903521c20a7412b85252186276c1938a07078e439a164c83b21d506563cf82670712453c01a830706223f3418690d70e2e1edc15b84d5059257bc96e851b03294b7626a82b7006a1c5c96e8492abdf04cc0a98167206a438402e962504ad0b263cf82670712453c26a830d060e435c235803506223f3440187ab102243840b3838305925d548614b598ebe1cf439b90c3064e439a1c4c79f061a0c1cb2195ef07122d640e590db07622fd4bc7897912be0e74b3190d8ad0705fc7074389861a0c1c1888fcd2c8657bc028803521ae1c5c460897912fe29a41c483bb21d10e264af81c7074a43641c485eb034a05ecbc84389909e219445790eb071211cca1c56438566590c1d790daabdf0c1c1888fcd061a435c38b8051006a57bc4605643856e0acc14e90e3007a436aaf7c981125a57bc042813300a203f4a848541206a04ec87055ef80ba40d43c6c0c90f1950f6045800100ba04cca849034a5c3146c72c514f96c642d2899d0b1060e436a763d2cf2c853ab64ec8a1f09261eac3af4bf5a1d20c1c8a74bdd9d5a0c1c7634b63a2660c1c86f4b59abde41e251ac5f122711ede8718307228906562e98195146a0c1c3db4a538e7a5baa3dbc0fd1fba1edc7f14a3581fa3f324dfc5eb10c5232e83c90d90be24b5c51a4831809226fa3dbc8c52d051e3eb1587608f174b3c09c477d8efa03ac0778b588efb2d8c0738bf48ba71df407380eb1929065607e8c910e1a065402485d306023d5c09f877d97ae03bc5c145d381fa324438685d307723f822e9c0fd19221c340ca8057300a3f3442d85d28e1b1c347e682ff1f911c36185830121550656c02872b04fa0a5c64880fd07720edc1d181951fc23f447e6884f0ba64a94a6e84cd0bd64bbc3e588030ede3f6c38696d90ec5174e7f083a31fa2213c12e872b076e3f047eb80410e324b5c2a392a30ba61f344628fe28ba713347f08fd70e323f042f884830efa1e2c3c78fdf0f6e0d0430086030c42232c3e585d30ae63f642cb857f0b262f722e9c8030ba620c42ad8fdb24661cdc52947b797ca0d5c1ad85971fb21edc3e588351fc51ede21187b71bb90656c0283a30e560edc1dc827d19220c04874907921b24b843c590e7032a17ac2f89802a5c341e439587cd25c2437c95292ef29b90656648830107464364c0283b720f243a40ca88c521d506560bf884f04ba00e439587cb0f9a1df4a1e92a521be120c38c92d70a8e03bc293819521c2253c41886eb0e6e438aa1ec803052e13343b790e30e1a1cdcb6c875e992303f4c0290d71f9e0c14856872b1922232c3e587cd10061e2c87d83b921fa50f4952928700ae5374266876f052e17ac87b83a30e1a1cdc876875f109e5b6651f8a2310c550f618290ad11961f2c1dc90fd21e60c1485683b720f60e8c87692d70a8e149c87a883521fd4b76b6c876299233f3c18290ad07721cac1db907b19220e8c876980725ba50f49525807a1fa41ec8798603300d324687e95dd00ae43cc2f88be501ce03ac64858078be24b5c5f280eb0a8d6016c0080fd2ffd600ea6e90deb0036004187830921ad6006872830121f15ffe7e78fdd06063f32b38c10903ea039c1ab814912862514af286e72ce109ae149826aaffb08fcbf457fb939a279c98b974f26ad54a6a748a5ea4bf06dc74883fb24be07bc0f585d5012e065ca9457f9926a03c2bfbd2870c015fd611b97e8ad775aec97a5209847e291a19dc1bb0675) (ReplayFast.packedGroup 6 0x4b3c14b929d059509b6301869f01f9014e00784d5099a00c418483030772014c87e8f6904da3f82029c00f09aa133401883090606014c7ae90ef1fa609b616980490699014e2f883a30082003c26884d5099a1c54018830900a609b479d8fd91fa20b4c0b692d70172125c0e387af2f3909b62f8804f0192075c7ad82d3016a02e4a8580670c9a0af486341d78be2010438a92d70592125a064c15f02ce3d82029c5f10082003c26884d50e2a00c418483030f3e3f3c7ac90f521da058496b98050a36125a007c0310606016c00790ad07720edc87e82cf20f5003e00780310f06096c06484e3009e09b41db83a3075a014c1e781d706460f1439e80610586423488e8041055213cc94442c38e2a120c167907d20fe213c161432382be019c12980b503764dba161c73d05525582029c0c9001e138c1d683a3076e09b41618f5d00a63da2161c0c9001e138c1db826d06460b0c1e24323801e0324271826d076e0e8c1d68323211a014c83f4323801e0324271826d076e0eb419281d700ba00c40628327064600dc1d187150906096c19b910f223a454c0bf82bf100a1cdcaa3433781920eb41d183b70e2a014c19b9761220257ec4eb44e38062032418483b707723f041678fe080a70b3c7a7907d109e014a1e2d077059e434a0ebd043059e40aa064c0310612016c7e480c92152075c271832520620c9c85e83c50a4a396485b43c58e2a0f1424944e3806e3d4c0af80fc83af016c3a7800f00620c247e480c921520c948188715091a146c1918327217a20141e28493005e00dc0208f5320ea057c0338253016a075c32981df249e08cc1d2938f09f616fc5e643c58e6e20143c189d7257a287452687df24661ec486088cf0ac222bc2398901107e42da1c4c4732181032602d80c91ea60b0e15581388193032439e805b00620c247e4871502be0f3c81880fd0a36018424989d7259e4a2207dd5092061032639e805b00620c247e4800f0e2a00bc01b80411ea641d40af80f72a125e5c81881df22660aa4064400f8e2a00c4184805b052e003c017803701f60b2c39e82c31f923d4c0af9509019240c2168c3bb217d0b0e07d82cb0e7a0a5c38a830906060b4c064838881f70a5c38a8309060642b47ac82c5078a431439e80c98f1e49ea007c0310606016c00786e30e7a032485690c505860b141dc90ef1eb2014c87e40c9801e1cf4371805b0596032416882c121920ee402990d28193016c007873d0e6e1412007c29700620c24181805b0e5e032485683c507120ee487e800f076e41ea064c72f09c60a5c38a803106121edc1608fcb20661d8402780c902a628fc07d89d922b91ede02d872f09c640c43adc32521511cbe14b84f30e2a00c4184805b24f61cbc51f8a4313b224b4249851b0eb60b2c02e808902661edc16080fd1f911ede07e8fca8eb70a5c018830300b642b48628c91058a04cc69d8f588e5f0a5c38a87608a0b42a427cc32721790b2e1658f5505823d4a165c2cb05a642a2279c715130e3ab44c744e3852e04e401883090606016c1c483c505a63f2481883cf808a057ca8443c5a15a3f3c81b8049079d0e267a98f591e763d24027878c82731cf426a80370e2a5d5409c87ab2c590b3e0208715066e0b3c27192bd0f521b8c521875a857b0aa46a240538e2a00dc15f805309261ebc3d5886125e21d8a029c9dd257a29a452188610f521d8a018c2bd21be1c5401884cd00b6014c855433780824a8a029c053076e010483c42bd8062133402d90ab0e624a1c14b833721b60af47ab8add10620b1487190d721861c2c409873d0ebe28f41dc83a3259e257c87490d9109e141215ec337057a436a19bc05b075a42aa15ec05b2156015c9438297006213343cf82bd21860b04163980121ae438cbff88130ec60edc5219079125a00cc0e5943c857b016c8559287052e00c4266805f057a41e401981cb0116249c1e282d782fe5d9215ec05b076e42aa018c05b21560e247ab82bd00620a5c16082d12186436c16b90df076e0cdc874907903960e8c86c84e982fe0bd219bc0570e6212c42f58337075641e486c8033039605fcbc99765129d0b5e15e805b215600c416a90e307121c2c7ab84d5006e014e1db83b905ae41e2018c05b21564a1c86f803121c61c94142827d1f9a014c1dc852b20f243a427485468063016c85583b707123d5c02d90ab250e437c26a803720f213cc7e6803109d30ee427490e889e74a1c86f871504da0b5e87484e925450af61c48f5700b642ac3cf980121ae5ffc16b8285250e438c86f83b7075a135415e907921b6079c0e58c0885af016c85583b700b642ac3cf98012ffe013c1dc90e90e260e247ab907900660b5c86f96bf0bd60e8c1d690d921b605fc42781cb0326255429c886285af016c85583b921d20b5c274d2d7078b0e8c86c42d78066016c85583b921d21c4c951854709aa1ebc87182d721b60e8c0e5891d21b10e2602d90ab0f3e012456e90e30e160e24c0090d72ffe204c1e28297058a430c39e875d147a4b3cb209035079f053ca8443c5877243a4c0097ff15ba438c94390df07460edc86c9079109e010496b84e30a8e134428d90e102c260121c4c05b2156012441882d30e5e1cc487490df069a3f341d183b711950d360af8195af3203da02dc30d060e0c447e681951eae0d3402d42679052))) (q (ReplayFast.packedGroup 6 0xcc83a83a51c1e42ba07dc81109ae0afc3b140c9818a158449f82f6817b03143c18919132e0bda045c4cd09ae42e4391882925b90186062805d04b60e9c1dd90af20ea05fc0198061010f265417b40619352244c374838c8083016c0188309000e3f2400690b500a20c0c8568ea91d4e1e0c07e80f70a9202f490f804104fe03ea020c3fd082a104485790b305ee26544d49647145e213c1689074800f003c006803106120c0c00390f31fae44541dc9137008244bc0b383b721060e8c882806108e644e2030c17f227220fc1c1829705a60bd40e58f5e80830edc18190f306123f5c28b91311022013c1dc9137222a1c4c841804107464414427817f00c23d7c19190cb0e7a0aa40644061857e021a020c3091fae0c0c879851722620a5c16982c11ebe01048654007801e00c4184830300b6015c94383b707720a5c1d180071f9e43bc87e907b21da1c4c427817f00c243d40ca90f705b20b1c7ac90c5039600cc16b805f124e253c0458193099a17acb5f419582fe213c38982971022021c7ac82c5218a1cf4064c75d07164a3c51f4087909e135c0e58763147a28fc520895f144626dcb41886107d20ff4034c8af0a95018602b9287052e150495294dd1342324426685eb1eb204cc43181cb000224b453540078e620e8c943829707720edc184883100c2001c01b8f3b1fa63f847e080691fa1001e88b91072282001c034908480c34a1c16a873110620e8c14b83b9076e0184843914922123d8c034911880c34a1c16083a3052e0ee41db8061059641dc86990c7219201a60e584e880c3204438582970e7a010416194e080830324bab403782ce0102007c00d00620c24181805b075a003c8568fc9216a01a401b90b70083150407e403780d201447548ea7006e3d4c16d81d9008242a40338253016a079427283c90c71010616d846b079e40c41c1881100c21cf4944898f144258a402090bc806f204438584d7006e40c404383252152065419690bc832b1cdc3af80c98f1628f2043c2ab0eb500de0388103018a017409d803680d31c2c099815f02a6059c7a99031216e031402e8811006f01a485e8561246600dc08840699ea640c426b803d00a70c9c8544041905a430201ec73d05561d7cb15927a801f1e0c02083ad215a3f2485c90b508d60b743918087216e0ebc01e805f001e04cc0a99031018a01a402992cd2179014e403805280d3200c41490bd00a71cfc2b081110fc200de5108940801f014c1c1400d80620c24181805b001e01a400683ad006e1c543c190ad1f9242e423582dd010e42dc29284d304ae275c4ed9297140e014c1c1813302a640c406283c705ee42f419590b307fe0e748574087907a059c1c1400d80d201c4007803100b6032489990b9010e079c83a83091f920c0c85680370e2a120c00683a70e4242bc0bf819513ae095c85b883d02ce03f428d8493099a4b7485482a704b6017c1408987251e07c41768386832b05ec818832521520a9cbb2400d86123f2418190ad091a548c0ca848d2a4642fc83a81cb06123f2418190ad006e1c544ee89e112a224bc0c9800d04ce075c1364267860642b41338c3d0f52014c61c426793ba29a4457886681f70e242124087801e016c06490b9226600c403483a5077642fc18190ad06123f24026878d2062017407d8ea91d4e00dc38a90af109e099c07e80f70a36033c043883d0a86487c1438497092617ac26681a5038e1bb414b82cd21520a044c3898b251e26dc53383e107fa430422b88bf08490a1e42789d712be591c85984650822109413fc8bf2181021e02e80370e2a12343cf90b70a9e134c09d82570d3e27840d2892f038e021a133c04d006e1c540998167216e134c12b89dd13c229a44978087038e26fc0d241d78266059c04384d3216d065601b871504ae125c97090b682f7096c062805d121503ee01b87150906096c012817b01ee054c0b39031216e031402e956704ad0326034800f01920edc1dc9149223200dc84381cb01f60e8c88440fb8be21c5407d40c980d200dc38a803106120c0c1db81951fa63f040e583b907463f847e885f12f3a05fc0644195876e00dc38a828507720b541d190ef20f643f487681cb0be203ee0bf891d01931ebcb724069801e00c4184830300d203247ac8f3b0a2e3d8a064cadd21ee3f6c1dc815f22920edc1d1908703ae4422034c05b1ea6016c00790b900620c0c85683091f920b7c0af806907120e0a034c00f00b642e40188303215a014e41d90c080830eb47538ea9215a3f247a990b908d60b6c022815f03b25e541c183cf008202e405a806704ce01a2020c3af04fd003e38a848300620c243c1830300b6003c26684d509a2014c02083ad215a3f247a980c905b601140ca405384b60edc8568fc91ea6032402680f72a125e6481882970596018439e8287130e28641dd90bf109e0e948574041801e1354266803106120c0c02d804120ea3d3c7e0907b05a601240af80b9016a0e8c74a806703720f5a020c00f09a21354266848d090600c4184830300b6010402990ad1f923d4c89980c9008a0b2485783a7217e548c13680fb016a019c15e90a881f70c247e48f53008a0c0c8568297059603ec39e871500c249ecb7589870f5627642a342c982fe3d4c022825b01ee542405e979920620a5c16580610e7a246c4c6927a8587) (q (ReplayFast.packedGroup 6 0x10446b940afa722014c32885c90da219b407e84ed015e0ffa276cd671ae233345d681b7045a08bc07496df09830ca47e743ff999a06dcb1e4053919e4e442e593c506f24f5434e89012b5500066b481670a2e059c6b4805327221944000869d282e48d43688c7b15ee2bcc668925f0bfd00066b4939101fa059c02981c709820ffc10d959f0ab23f8c3e591510a5644e47b284ed09de43048a58f6b056e1c4490e8981125a00040748c750f4e31e21ffc0530a722e241ff8bb08a734e4402984c101fa14e4668930d084914e69c888f10f96150429c84248a8303a47ee854107fe333a2a0c3ff199513066ba8cc707ff3e942124053a72235c46b385430cd21a742ad8053175a36342e593910f960ffc6c940539ace150c34e855b0cd24e4409980fd00a616c426085752a060cb42a0859d1b1915067ec90f501d20d8c63a405382661f2c029854118e20f161e28d7c8ab7567c4788d948a8316142a045438ca239dc9ea86d10afa17246c68d7b175a150663b853b82120d8ca8b86172435089621682248a734c3462745178156141632887a489f3160c3d3888d2e261f649838a7889e727cc29944e9a722350440187cb0b6239dc3368d7101d2167480f87a72b3a333a23cd5d708f1138eac98e5c88f34e4432885cb2b564f14055847903de28ec0f344d1a79217fa24bc1b70907047c116446586c64d4c22f83dd084e13d2112c7d90ad2042411243d78f4e1674991416782ce35a21c3c7ff2fd50cae9be88d482cf0e1c9c8864f02ce0f5c73b92730656364c1958c7701fa2eb440187cb134a35c2195d23501fa35c463b85ff175a359c07483631f9e35ec6ca87d925a63f7c6b0832b08563f521ebc3870d3a0f5c6c94415809a4c040d244118b3a50121f4d3911ae656ac07e934f175d0f5e40193910d3a1f2c1eb91510f4e35c21ebc3e910064e4434e87cb082203f46b887a707ad10469c88d710d82200c9c8869d0f9619a41ffc7a7227a160c9e08d7a87d3200c9c8869d0f9619a463c8c6f0f4e45443608efd16ea44f42c193c118e10e1e1c38c76879f0e0cb138fce870f059c9c88d671b1a567c9de85c911e235c460b8d9505de1a546c2818f2f12333419bca470849059e6b481671b1a0cdc3278f731b250cde1e78c7702ce0e1c3d3864f1ee64e443e583e9066e5da21f4c0fd07af4d345d643cfa72235c20b3c45711fa059a1e4c66d1f250e1e63b8387182d0f163d382c6870f193c7b9939108ae0e1c1e28cd1071223d41e443c58c9e3dcc22b83c52ad60f221e2c1ab078a193c7b99391079e23f447a87cb1aea364416343cfa72204cc07e8fe301d235c21e2c64f1ee64e4422b8d971ae623d436b8167079216c46c795171af90e1e3278f73070e33341e28d9287934e440b395ab0f962eac5d383c7a6f245421e2cbad2bae36140c78ae2870f193c7b99391070e0e2609980fd199e0cf46638fe311fa1f2c6658fdc870f4e443278f732ac607d445a8961070e063c6c991612b4635b21c3c8b512c207d453a938d1ae50d362db977c866f19b4adb43238d22191c4cf97dc85eb12dc3ec81092aaa54b2176c64726690b7625b93d685b7114c77f42d98212162c25b81ab296a4d5a16bc18128ee079a169c69b2eed0b460748fb0859f16e403042cda4ee52e477942cb8c8e01fca5842c9831e01fc73094df2bf90b1e099972c858707d419a42c1a4aa568a15ed23708350a1e3519466850310dc23f427fa566073a136cf891efa0a647b8426786ee5d7a12bc2fb0835094e51681e5a5664e920ecc7692829075e8d382b12345065610f8a250c161ae20c9c6252449060e0368234830301542564167ab3e4d9c34c81d082bf1a7c3f54153846608c431b867f2b5d043e014802b041a552a07dc72110ee1be43bb40c98206517205ec2492b69022e0848089adae4bda042c241148d0186122855880b71a44b95405398ea2eac6b78d7900831a54a8d403d8762233201bc1f5248100c610d93e724dd003e6b785b71ad5003642988ad10ae0efa003c05125a9001602d80310612001c7e4800d216a003c8998303215a00dc85b804102be054c7a990310712001485c870b09ae204401e90a901f628f450e962909f100163c18037216e04cc0af8f5302a640c40628051000a0ff421280531d523a9c3918f6f00c203fc13f921e80c301443918f6f02be3d4c0a9903100ba0ff406281331d523a9c28d853b01e6018449789410222043c2ad8561043a42f441487410109018645783fd018a01747548ea70f06018485e88290e820224494893b0222043c2ad821d010b022cbb99075039600cc042408b8d02226c93440898f0622bc03090bd0a720ff4062805d1d523a9c12d8089218222fc4618681011600cc83a83a5215e0ffc19590b2811742fc02e808b20ea0e94bb98181215e0874427810f10ca24f42f5892b1a220692045c05d030e072c1df80850306249c1068939043a043a044c6df0e2642fc1d383bb215e41d40bf803303e101865108a4f100e15840304053915e017402884871d523a9c15f82a700a642e485490bd0e461d1c13088070ac23dbc44f8111243e24ec4a080ff13ee288428d80618fc21b643d84005818a01743c18061217e02f406490bd00a60014493929705ed014e1538052800b001404280890396022c83a90a9074a299c8574005800a) (ReplayFast.packedGroup 6 0x2c42082c10511ee50e2082c5cf24de01840828aa916625f9c58e8ac5047e5692082d26f00c21a544ea8aa91662123c2fa4073a84a25443e6801d005203e40fd84b70d4e121c240802315262c7454f8b570a1215fc34a80e92b46546c44c8961158a22744fd89c7214e08ec2b385df0bc23a0473f87dd0fb602cc55481050e2a01cc72849e18d2a53ca3e6c79f12a207ec38086f30f9a22bc0078b1d0a1215fc34a965f01de528a4a8c487003a122c014895093af2c5c5878b211686190c4eb85090d0e3be451289fb177253c408187d1156e07ec5038b5713c226045624a079df228945d288990856234c30785a693c354dc6308b5728262d3a4edc0810011275e5908b4313ae161c3218ab703f61a2c35f8a270dce085c54f89d981ce2bba4ebc3fd163a18bc21249d38d3e283a4dfc5e50912193433949a5a7fe13424c6c5670fa226324d0c0b109f9267e2f284890ca619ca4c7c5cf047e0bba4c6c1031303114cbc6497f87fa1ac44abc043021d25560e1968092a31a6c2e1894f81ee15424a0c4870912193c2e4954c927f114c02181c32f1524e6b9f881e926307ec345939701ce4f2a497c2011e0124b6220823d023e054a495ca251df12046408917722d20c047f5492986ea2ab2168c10905a1249e21e8e52923b216c7cf48cb83563b6245fd73712de0d6437389bd138a102c45ec8930d2e55cc9c088b90072030407889312cc1227609986a70a36142434a95a301d203e44b08e6d138d21de215886690d71604b488a252e4d219e44c87d911a921961ef950090c7228441e485790125c4a429c6510e9120f635982072a9520c634c8a0e905308f4bf446318d66070c750462d8afa18b4318467783ea5314a9246718cee19c431c48138c86274a408c81106160c148d74811a0120bfc7fe47eb9fd23fec18390108fbf2fb43dbcd091c36010471747b18d361b3a165c1ab05951e3e07780e717b51e3681c8a268f171a743674783915e10923b1c4b7091e303a3aec5a52fe512e625b84b912ad1d6e4b095a289e71a9c28489c709e51cf625b848f0a125a749fa85668e5f07ec323848f01d2063c52b46f983424d62374d5a10c12516a371c87928b51b7e11e811f1cfa56dc1ba834306960814a1746c19dc6207230bc7d10206270a29cc7d927bd038e34e93e90c46503a007cd93001e038a1a3c50309fe127495540e3a7fa3652007cd930a72185c6b386c107ba0f7c685828b18ee4b4c6b0889903f610ac00788f71b1a038c66681c3089e0f441ec838510f2434420440e3885607ec44c8aeb15de06aca5e97e70442184c4bb8d85069e0d8c4de8a912d4a2eb420588d50346066c17587d1013e0d1a007c6171ace14e436083df1a164b4c6b0842b18ee0a2c1ee800f0d3a1b7c2278ccd01c65f9c3248d848dbf0f441d296a52142063c6c240e38d9e1b4c6b3842b03f622645768ae9199a092c91e97830b8a16e46b48d7101c635ea360c6170d823cca36cd283256202c2360c6171ace14e414592d307da358444c86e10856333450581c3089e5bea30bc00f0d82185c47d83eb223d1b0621b88fb0a72003c34e83dd0d82000494a847f06ea0dbc79c8bac8d83003c30bc2490482185a333c12f29c9185e211824a8ab705cc17c96d08a73003c60b451791ee4cda255c29b239d003e6a08c770bfe0fd429c81f51ace145c21693f925a6358444c88b5117a27241c2845f2dee0d8c43c8d8d03ea35042ff81330ca21a749de88f7266e0dcc36784ab0ab622d452889610212568c007455b81fa35546ab8c7d2ab2356a2a1c86b1139150644c964e8a7331dc6a085ff199a0fd4227973b15de13d228bcbad1a8251d479944efadaa5f7438c8a6289db226419544e9a5fe081ca5988a706723a7a268c453038659541d944c191e249aa23cc79f294d1046160974087ff03a4ba0925504210f1e1f99504878b235c5364389910e536a19ec1b7046e4c3a112c6bb0c1626aa0b3c591044902be0978e7081132e944fd87d90b223362029c10325fd00060b38d69000231dc9c8847901fa350496d87cb00a602246b880e91fc63f7447a8d911b2d02263e58ba717622eac47a83c680a711e45d6939108f203f46a092db0f96014c1c48c63011202bc5738ae52e6502be34a80e90a1239b47ee80af0f4e364a057c6a91b1e357c44681fb293a55ca044d3911a820e240db92db0f9602240748fe31fba02bc73b866d08d208ba057cd790f4e35f2044d2db272235bc2748d6a80a74e4423c80fd25b6350432881f507e606ec9e48d0103de342c0c380710112014c2d88e7707fe199c3348683111a5034a8188790fa24cb44684089811235bc2c2952e811304243ec83610b220222029c7cb1ad60f146bc40019ad2059c6b3800100a631dc05784d10ca20cf4ba493c907d35b7c5d6433da72203f45d783e9067a39dc3688d7d0afa17241128d8e867b2ebc9c88d7301d219a436083ff1fb216147478d7c815f31dc0298d6727224f542e593c50d3a0d3cba48d9280a731dc0298bad082202bc029939101fa359c9e485ff079e0cf41038424882313449c88053015e10442d88bad01fa359c2768d8f199e35cc1b181b7045a08bc07484c089db359c44684ed198e35bc6b581b7045e0d8c3ec8427065513b646780e912023f8a208c0af119e19442ac86d10d3a24021ffcd8f175e)))) (q (q (ReplayFast.packedGroup 6 0xb445628b43156e1a2c54f858f02125db454f858f02122adc0ca87d10d1607d430586b9144a52cca6a8b57262a107458741958d1607d42c78109295e5b5c0ca42d196422a7c3ed8ac50212008c01481310e02179424486fb0ca2281c1688a3b2c62288c8204a3b8ca20b44b188a3b16950b4655b8a9f003a00a41688b1c940f2a7c3ed8ac516422adc5038a3b169625440208b1c947719442f284890fb228863398b56940f1f6c5628247161e19445908023005204c40398b030e02179424486fb140e2884511c6731001288655b81f5153e04247d5895116ae2c7421685090b0a526c1114a07956e2a7c084801d0052281c4a88b1d01f203a47df4a078212121c5a583630b2214ec3e7906b163a250c2de814b162e3e6c0388f4c934316f458b47db80e62c0c3ed930b16851f6e0398b0318c62c3c5908a9f0b1e4bfc55b81032fbe2bba039c07308461f6a429c1091e911f6e5a7807316422adc3ed8b4b13422d0c47e8a211552281c9239367153e254458b8853163a1cbc5984a07955223f455b8487003a00ac34c869b1662069458e818f140e4294562848f04824b6c58b4a2180e623f455b8b21003a00a40119777048e19b434d85591f262c742e78ac502622a7c168c0f905a126865a7869703f6224c2438a211552288c51d89d3163a1af45128a272d2218144d04a3b969e28845548a2303f6224c59885dd0c7a169c58e8b4f11261a5c598953d144e271445c879f03f6121c2a680dd15de5934bf98a9e944307ec5108a0d1662289c3738a1e90a728ec5a1821b10a609045624a3b8b1e24c45774a238b1e161c54f8911162d281e2ee869703f6224c353818f270225845e989c7125e142454f8b1d04925692429cb4f090e086c418834104922aa40c38a9f140e4e023edcb4f156e1a5c0fd8b210fb6214c41889d316862c7472e84e31506181497295de90a71f6c55b8b4f00e62c845548a2110a62d0a510c1fb1126121c3228a0d144e268458e869f08f1214e24388528fb7200c5a78ab70d2e07ec5908487003a122c38080290de62cc42ee84e3163a1f6c5a1869b0f8e2b2407b85568fb72d3c34b8b310c7a16343ed86b8943f1a2c9cf4a1d847211040e197e3141f5fac19f823288f3283423c8a26940f25845e9892e90a70d04588818710b6214a23cc697090e122c37389c5042e11e445c49d780fe3d0a4dfc48709161a7c58c49a1938a1b9c34581fb112655cc2d388b90a563cbc23a8ebe8f9b1a8424387cc933f221ca67494f8882394a482c6531d16241238ac487003a1224011864f128217244d045f3890e007424580290d3616f44a7407380e62c3c59085f316621c545a18685156e26fc5a5858d0d7a28945138ba50dce21dc5168b57133e2aa24dfc1fb0be62cc44df8a9f0b1e27642a649bf92222aa444ed55f145921ae1ee83df2bfe2b6a38acb21161e01cc2f98b3110d62aa42ee8ab70d221c544df8b4a8e2b2adc0fd801d005224449de8951153e2d3c58e8715112608ec44e49bf956e07ec4018abd153e26fc11d8eab158926fe4018abd153e2adc0fd801d00524e4458e80f901d2138c44e8fe3169e22644768b5690d701cc3278b21161e17cc598886b277a2d2c55b8a2d2fce25845628ba50c62221c43b8b5690d72c3c0398b210be62cc45a78ab70d1e224c2ee86a7090e122c0fd8a2d12c225ac4e38a850a122c7434d85bd24ca153a2f9c4870be62d0c1a08b11030e216c4ab8b4f156e214e34b938112d62a147cf468386c6226421587d9065517ce32585f3156e07ec3418b4f13a6224c58e886b0b021814b93917d144e2a7c4e289111cba2d2a341c487156e1a2c35085fd030e4ae44b086e7174a289c4df8b570d762264215860911a517ce554864b090e17cc0c386830d421f3643992e68d0719145a786892b42506455b45f38c96121c2fe8601156e1a0c350885b141a3bdc5a74073890e01cc3e688530be61a845a58b43162e190cb608a270dce2adc34592b9030e51524bfd5df29b253c22f9cb0f00e61f3442983fd1642121c2458b4316962c5c598858d0d0a54f45128a27174a1b9c43b8b570d62226c2f98ab703f628b410b8aa901ba231c08781b708aa25fc58e85510bb2275611b95b092ff1634a9e8a2913ce289c4f886850c8612dc284848f2cd2534a2f9cb2116962d0c2c68b312a7a28945d2887716ae226c3428b170c8627542f98b1d0d462c845a58b430b1a2cc4a9e8a25174a21dc4bf8b5693ab2c845a58b430b1a54f451489e7144e1b9c3428b170c8612dc55b89d525722b6c2f8875909b127565908b4b16861634a9e8a25174a21dc5ab8a270dce28b47438aa890a71f340398b4b16422d0c58b8b4f0b1a576434487db944e2714b718aee8f9b01cc5878b210f9a2d2c42987da92af121c4ea47db8d5a0ff458b85890fb61a7444d88ed12ad27564398b108fb72adc5548b17003a00ac0118b4f110e1f6c0d28b312fce063c56286312ffa2a7c059807f1ea21b1c3648f6a8fb719248ba863112de4abc56244e391261a9c28484e28f9b01cc5a5870100e61bec4008b0f16422c5c55b8b570b1207ec21588770fb22a345009309163a1f34562844f22511f3643b8a8f0e9610aca5e95f91552588454f4073961e2c844eb8b1700e62ada38acb1d153e2d3c9fb8ac4820b23dc2124073820a01ca240c3410776) (q (ReplayFast.packedGroup 6 0x1acc11882330cda19e433f82052d1a17a431a81c12be21bbc37b857b02c60d2c1ba847306de0ddc73d878d01fa0144022854f0bb21dccae047db98ca352460589311a291e3623992810c6a15ec3ed85d70f1a2e6c6328d491a6634f4a0247db8aaa17643e2c49d0aad1e368aa9143100e45420b5c68b02d51c563ff96e08e03397445e46fb8ffe06dc22a812f2dc208d431994588c5f08fc2e28e728c5b02fc08692b684271a440728191042517ce1fd97a08bcb0624489441f8e021bcc20f45698b1652da29dc78d1df114be34e86d50f16194412544fb8c464f3a23cc0e702910ed61a083b516210ef697383bd0bf911360db89d4886b0954523443387de3ae2107c44d040e040431b83b2811b53c44fe89f10d2a1424353848f2fb20234107852e883f1f1c564437f849256aa111c1f504450b7e2c8856885a3001487c42b181d6407a13ec69309f1065605592608263190ca7889fb125503e64fa8a81290102160c7821080e71d649ec402b911a5b9a00ec085003a2b1403993191605007655b819502622aa40d580f9010a121c00e848b005607d413e8b430b8a4c6c34d966b272218ec2a88b31034a2c5c06e818f14ae5f1c842896509a6553a13ec13115521a2c15881f502622aa407c808500e62c0c590827d16ae0b443178b4f111a287c23c869f16610b460988aa916ae5f6c58786b5032a01cc5818b210e021bec5a588010fb2455420f88fe84fb1ad455481f5114e09f458782d116964714577868b1552191435d8a3126ca583450f886b166218943e642d18d16287c10b8b3101ba26fa13ec6b505a106560988aa9043a03e4042807316062c8455b8195114e09f412782d191de2d3c45382d116861a2caa98b4b0b1a4d0c51389c515de07d424387a9267e287c19781871662216cae842d1aabe2d0a158c6e7144e571213ec7010de62b24ac893fd0f8d06565ab8131155203e40428487091607d40ca8b430b8a1a6c1248551161e03742168bdf12de016c3738b31258608420cac131043a1ad41278073083a2c0a098c0f9010a01cc5818b212c4228cc5a18b170c86161c0988243161e2adc34586b9144a4eac5ab97172f822d2c3178b4e826301cc58193ab1642021407c9621168628cc58b85870df61bcc0988adb0eee0b7c00e86f30b8e0de413e90f522760ac485b41319642021407c9621168628cc58b8587015204c42e3837f156e274c06e81f50a9a2cc2098cb57162e2c8424387010df62d2c7cd88010fb244d48a384d51ecd03e6042807316062c8458e80f902622d0c3168687067a2b140ca8b171222194c5a589050bca122412186bd161e2894b8b8a20832b2c8458e81311686190c77c8a270dce0b4455b413181f22c74042807316062c8424386fb0de609140988b170afe0654a3a8adb0eee0b7c2e782ef26662cc216fcb5716421c0437d8b4b10021f643ac9146832b09140988b170ca22c7424387010de63eac91a8b4b169e20c43e287a728ae2cc2098c911157903e6590808500e62c0c55480f9168604c458e8581156e4e5c51386e71cfa2b140fa8ab7032a2c72098caa9163a2c8404280f91686160455b9397144e1b9c098823d158a0b460fa8195acbe2bba098cb2100e62c0c04280f92632093a07ccab715522c7407c8b0f049204c45a58abd162e0ea4598895714962d3cbbc8b568263092447e85cf25b6086c58b857f026103e658e86951552121c24480f91696173c0ca8b310c82063c168857f162e193c4a084fd15b601c41ef81cd12b61b9c3b282110a4e5f72168caa9032a2cc40c7801d005606942e78695090e12240989085162e08fc327894109fa2b1456d807103ea0f7c53d41958b9e121c58882ef24de216c11f88f1158a2d5c4ab8975169d04c65548487003a00ac59881a5031e428a07ccaa9163a121c4018abd162e0ea42408b30810b01cc5818b21153e06541688ab7010a2c3c2198b4b0b2203e40988b1d0a76291c562413181f22c840398b03032a0b4454f8aa9003a00a40119391162e02cc03f8a47158a04c442940f9810a2c840398b03032a0b442198b4b090e007424587010bca1bec011824b01f2301434d883d114e17cc5ab880112022c5c0598f9b0fb2483a07cc195010a092c54f8b0f164201cc58182d108662d2c1b18591156e007438080290de62c7407c80e9086a193c16f86c30d9a218c5a787c52a250b7e243801d0912008c80584fd09f60b7c0584435956e2a7c58e80e9003a00a407c8b21032a0b442198b4b0b222aa40118b17016617544eb4433953e2aa455b801d0052008c4a88715163a03e458b80b301d2161403f9252810b0b440118029086604c40398085160510ce590807316062a7c16887db032a2aa455b8433158a06ac0fa821f12e628044ec8b4b1342545c5ab8b1d11ea491421a8b170fa215aa4ecca9f12a21c5458e9385162d26864678ab703ea065455481ab153e0b4459087010df62d2c40085912a2e1f6417a906b13422c723edc10302122b14219c20708650b460398b0305a22b1402982d1158a2a7c0ca8aa916862c842c780731606122c2f287db169e30144318ab7163a1a849cb80e91662289c0c7919e8fb72aa45a18a9f0b1e1a249a18a31129a2adc9698adb00fa27640a342d1953e06545548b431642163c08481ab156e07d4a349396832b01cc5818b210fb6) (ReplayFast.packedGroup 6 0x1dca549c5a5228529ee345976b042129b632f86612faa14ca535c7cb2431299e0fd960694c721d497a4a4f8b7251c2452d5870c7a19046204655914622947d4936889d713ac32a4a4da3de11d48894a4383f61a5cabd943a948309841318344947716648d58e5c94670a343804a2385220f62398c25f0e624a84a13870694431a5cad187a701d23b22503c07f2bf9280e479878d88761e34aca49d9adce1ae24ebceef195927561f8953493371ca439188408f6b23d4bbb47238e461c84973478d87e61e34193847e8f0b18f471f450d910e54e212ec25d03f61a2435286e7137a27144f796192b46102c45b88b9090a1e1406382f3109e1c4c4ca8999133628dc2868a4f0fae1ed24e9c23b1e0d254e22b84d082ff05fc01c89532f2126fe719823b19f126de9b881e892431a5c445866b0dce271410a8921116d26864e5845e931719fc6a149878386047c11a497b8b56143ca47942092e7113c27a495783f6138a4a0c42d0fdb1fb4a2d493990121e42495c44929d5244644c842b08ba282c86a89d0920b1e0c00748f987de07b2470c803120121a622c8eba90a70aec6a742e385c607046854843867e036a41cc99513525a0a3f0c97b24091cfe14e873f1a1a5af43f0483190620c2c187830122d920c64188ff105fe4002418c303061a3f92400c63f26d9164e2cb859317cd149e0fa8cbc8a4b149490c852720511496292852b20451fee29782508fc75c6435f470d8e1a58423edd0b3215a1164858447986b611e23e2c1db2f96520a0bec42d02f91e6e11e95e08f2f166c8be46658cca1f8a1f0c69307c11e4634b97128ad3191c2b441538882054a3c6c1bb2fc51df632097dc8eef0accaf647758c825b52231c8a908c5026e0e2809a8ecf114478f471795a6007206cc0d90f35187e30f801c8ccb199400e46f78b22534236fc8a72d3d1b7635390a68bf31934a95405780ae4e9a2bdc6932dfd13de2ce8f368957190cb604463910621a21f1c88911c10ce634f968885cf1a6495f42a98dba516a153c8d126c615aa152c7670b7e210c2a7849b02c90a862c68938853f166cba2429b8d2a0a6c32f865d2d2e568a14dc69501d214cca7989f50cc22a0445c429988525f8213bc1f52c3109b60229508845f0bac990422b91525c820f0c045019a07820ebc3b92fed04e6186830f1f91029e34f96da805f1fec8f44029805211bc2358463107900a6014843d0dbd00a60eb80a70456070409c82972ebe11a4014802305fa1bbc37b87910f1a03f401790a9218a0ab4864402f805e42b415090b0805f00bc0e08297053a0a6414d826d23a2401c02580b90e2e0c448e584cd09ee09d474c91da84570c7c73841d7887a0e8c1e84139879204e20e0c1d703820a9415082a922f1075e11581d7055a0ad48d2422ba2b6456415d915e83830a6414f84aa827304e421e802384c656e40148163004604ac93141398456029c14b9281002e1e6417e843d0dde1bdc3c887970272155c2aa87c5250e012c0e08233063e11fc2fc88390ee908ae05382972502033413792f90f321bbc37b8797087a1b7c07b8051008a013c2a78139038208cc18f847f0bf220e43b941c1887a08ac1a58473038243247cc829d231507060e0829b05663e120e0d163054e3de209cc6b30d0218ac117402984c6005c01480d324c5029e09c843d2b720704069812b02c60c7c1f880a705c6012417340a7887a0704081812f023e0c7c06995b90256058c17e86ef0dee1e4409c92810eee108c1f8827708fe15ec1d182e106723a4405383a71f1601c4022804b107215543019589192a0f8cbb78c8b2bc6289c51889c5129a1df40a3913d0a5644ba3becb75170a3bd45bb457b887a04e41f883d087c72dfc6398c9b01d616142bd427784ee0b8c170804b008a029c748847f07c620e4b5094531f263e2c0f986030efa1f6c4009405269a03a42928fd690032f945f3818f28c62f423edce1117ae5dbc5068a270dce287c10b80e71ad91df6ac48c2d0fb61df46c98c15182245f45ae477d8efa15ea3edca0316ce165c613477787ee11fc47e83e384ee0ce60538f6c8273070406982fd0f2210f4adc812b02c60c7c19c83e302721bdc377877725b63a5c42047778ee6214c6a741398dee1bbc47e877302710f8e0e080d305fa1e4437b86ef087a56e409581630f320c7c08f812f06724a0440088310fb6554c47c81390eee241468583e3173e31a468c8d4d1a6e166cbf943e39a16346c1f18b9516e62e64435c1fb2d310f8e68583e310d524167c5882e90d731746878d2f1a62218e2c797f287c7146c07587af2e5d0f862c28eea8273342c1f09147229a04e487d43e188de342c22b83e110c64314877873f2536262c4db83e290c70c3418781392172013c7ed4139861e0c3443190a91f9201440228f53027242d2431c0570092013c7eb8fcb02723cea1f0c02f219e43e488d91450e7e5d344c3898b12f626dc90283e12176012478547db9a16034c17e87910dee1bbc18f811f025e0ce43b987db10a7582c4298809101a4512429d0f9100a43da418c1c1087a0c7c41e47db9736352469e87da9003070421e831f036e2004311883108de0f6241ec3eb08fd1e360db878d0eed20c61fc847e900f4774811830f243120061f981ea8f1b194c05281e88af7402c7f6830d203d070621e95b92502))) (q (ReplayFast.packedGroup 6 0x1c8644c88931c8511ee0bf8c3c84eb09d4653433b86c658e4ab7427584ea36c2172c5c7280509d634582750d6a383420e847b19f24bfc19e8e0902062f945bf8a4b05ca4e2c19d97df1b090cee49b8dd685cb382400e92ff02060cf410384430d6a2284460967307ea3a1c19d828b2622241c314888910aa0e6460287bb15c614449d680a30e0e0eac39082e491831a2c2ff8d2311812dfe7068cf91c12007497f8207088606ec35a963f2d6a4b4c1f7838f08424cc4481973b27ba3c541f1833f06620c9457188830f722114420841b033a16fcbc2866b0cf607b4022855687a7110cb5a838f07a503ce0798513041604546ec4a4b8b4a163c71049379bba3784bb886bc8f731ee449b447b883a09d46ef93ab08423904be08e3e843f07d43458e3f1b0a09dc4b086e717a6289cb9897272c26182c2c78dfb08f6087a4afc5a52c65230607396008eab143c3ff94c329311c6ea738e2684eb329c6d8875518761ad421093a90d6a4e2c525403f88b2447c1d683af0762430484791570e3600fc517895f12f209d41a888c09497377c72097db19f11e661ef91de83b316fc0ec4755883a36c22f2c18d0bc91c8e07993f28e3f5e5c0ea42adac32198496f41ad81ce08420d4d353139e25244e6931706c601fc1569357039a053455e8755035206b40c697ce890708fc9a485cf0cda1b5c3128482895f23f41bb84ae8a331ea48a844af886e5fc2240c35b01ce40321ded5a706f748ec3894047847619441e38a77008e34020bfd10d28764e040bf957285c75ff45f240f981f20f82156c07f2ff6118206cc1fb11265a6206ac5590b9e2f94020892719f9034612495d70c921a645bf83bd06ea0924aeb8699248e0dec10d8b7f1742192406892b12b9205c406a846f0dda1f2c19888311a1649dc1578f8d1f2e0ab47ba40d58d32192406892b1049257240b895d7248e0dec37682ef0b722dfc5d0821b0bc61ab423784690f960b8c41880d901aa104c1e840d58032005c3cc811f2c09034612495d716fe3cac1dd86990492292c38b82ef0b722dfc5d086492bae178c35692eb25ce2b6c02a86ef0dea120420e8f2d1afa03443408519243e0352240c24905de16e4525869916fe575c56d86ef0c921bd497392eb00aa0dec38f871717421ab405b801f0042146453b85e3083a3cb4b02437b8d32491c12482ef16fe1924aeb837b07e20ef424084af15b61c8ca9944af877a21d42578f20877b4a941de471f96fe0924aeb871e9afb10f408c4d79886e5b2a459c7d9111a1a4c3d38509260e27cc53c88b290cf10bc4334d738c8e020c0394d6f8f563c126b6c651047606dc0f44d6b8d364e2257bd76f0d751fae57b91b90fd60c148c341df8c9a077c3a14d498916352206dc6690cda036a1a2cd4d06890ace159918b22fe0ae47bc42b385663e641568f9085670acc6c045738912122c2b9801c9aab1224245801d0b7652ea3a0c8450e8221226a4c4891a9200726a6c7f3003a05920f2c1f503560794be34ccb9996424a6a4c5bb0ae934f692c95e69a770d6cb9c4d37a9d2498a645d73b28a2007408c4c6f98de322a298c595091e14c2699cf1525f534c60028d331a6243e2699c00521c934c617f90ba9a5f0e141e841399a5e04e485d830b1fb934be85696c31f9d34a601483311ce12d9e022826d2f3520c64188b669a3704bc00e4d199ab610bc6644d158d42180a688c1bb03da188c1ea4d0f9a1e0c04184909c9a1f3f141818fc6999f10bc02d44f185160b84667815d008a13c2686c2ff06164012651cca322fd2d9e5b38cd999b20c448b24cd99fce0c1c7fc4c8b991645da667c2e1068605741364ccb98ba0c0c84b4cc79132080421793e529790096012801901ed328e8db8305201d326e188900e992322d44b04c27984e4022645d1d5060e46ba63ccff522fe0c048b94c73861e461a637cc6f231a0bfc8dd4c6f860656ea632d6d71945318e183909c98bb426c84c830d212109c60288270987310bc62c4c27a02a0c347f54c15869e4684186830b2051303e607847508e643e2607d15108e24792605c7fd110a526227dc4fb2681302644381c3141e0f625fac1a103cd2f7e52c881c97bb2a0c4b48210962716945894bcd9ca619b44e94bb9848602740f341b983725bba4a0c38f05260f42157c2af05660ae48bc42afa39e0abc8c2478183562834a3593af145204d4aa74713885a516c43d887d0c1e2234354869703ea25d4ba489412f6225bc4e289ef0f221e04389830f0a464b2a4a0c1f512810f0e3448e5d0b3253fa1e0c66d0cd60f0c1e040d18cf25dcc90f80d102e12ebe2ce87a714d92e9e07393e297371a2cb0c961d2fbe07cc5cd4b9f9122538c45c4b9b820651225ccca272e812e56bd1922696ff0924b354b73914e106a5b3c83122f646cc182900c96c703a44b489f9291a568a5aec45f139227445accba525ca1ba25a7c35706a22e72590cdb9245236c258ec5e91e452c66c0097fe962f2c5c58c916906123faa58cc311060e3ff258bd015231a0c148dd4af78fd60c24188916695e71f0c2ab486f8d4221ba573c3fb2f552b9610084292d512b8e0e1844f29d52b6e588932725d52b4e92c8e60959311bc23690fe957b191c4f393172952136a556c8e9105a238a1e0c3c108351dce35185548e4b00147ee90e5060a42ea16ac72505aa) (q (ReplayFast.packedGroup 6 0x1d6e449875b087e1ffc1a482eb1cba29e44dd840d070a14f61f9853c8eb738dc6ff96871cb9160670685811c3e38846d483c31c49160671f856d1c1a16041ba8243195217443ad8dad1b5e368432187a712fe43d489e8f19101a44ea3adce0d0b021a54449875b1c6237e43218ec10b4d1d6e3d384e30f963cc22c0c5810b0638c209ec13d194d1c7e2d886d6827b1074211813c879322d43ad42e38b0a1b7209ec13d05c61c7c1e4871f04824b6c47e8c3b003637ec7068be501d201fc7f197cd1ed50f2612088fd07924d221b5c9a306d50b8e71f871f027a006c70682e30e3e09047c981f30036383444696992ffa30f2171cd2b1c7a36d453382e2827b30ec654801b1c1a04f471f888d2d321c7c41e8c8b17ca03a46ad957312c222d46644ca983ea07ec66b4c8b87d623f41248381050104f600d8e0d0e3e20f46458be5027a390c67d84c10082389209ec01b1c1a2f94074871f11fa03f47f18471003638345f280e90e3e23f422b80fd03a2403c3d7892f053625bc2c2813d28da33f42608cee9917491c3358f111c8130fe0919281069120f600d8e0d1c7e20f45f28db114ce38e241ec83d0e3e092471f801b1c1a1f2c6c18c3f08d2454261fce0d0f961a544468d831172449c5418d1912d25a6445181f519ad20f638f801b1c1a390447a883d17ca03a45f2801b1c1a1f2c07e90291fc6360c2388c3f1c7520f61248e4108760dd447a883c987f364c3e580fd0f560d6c8064c3d97ca006c70684570f96360c0e8972c926f1e9c2ce829a8e3f107438f492f938a1b9cbe9471f9b62329c61d8e330e3e006c7068a0d144e1b9c45184231b25024e1c88092914707ecb2f47218b02388a38fcca71b62006c706889303f65a646c2437d86fa154c38f84fe8037107400d8db083271f64579401b832624dc00d8651048e58c471c401b926e064c00d92c91c711c6e0738fe28037006c653447b913210bc45a88d512c229e45458a8f137a1d2ca5e847a8037006c49b824917ca0904211872101ce1c6cab98e3e8e37258445a8cf88037006c61f8937048233f40c98e3d195209245f284230e4238fc073957312c22f4c497871b28d91fa617583311a5e103200dc193187a23d400d95771c71006e71c824908e2119c47a92450d36170c99b89510c46238c473867b11461fa413887b90036009ca7642719092153c1388554987b146c22681931dde38c20c9c1931b091c8622b81d0832724dc34d81932c4219441238be50da215f46458ca68327329c21189370326348c61e84690e4118be08f862e8e431c841f58e3f03f64b7c53c89bb1c8236446c08be49b234c6c78a8385081210bc6c7d7fd19f130f639093912b4a2f941ad8d81187a37f479c836f21fd36060fd89d89a4707ec211846708e211d412482410e422f941ad89d923ae33ec2178e428327064c6534af3a5be55e41514193926e23d434d8887087656541f58af303261b4a579cf11111623bc0fd824915e62f9264cc9c525bd322e1ad80e7048e194468083c7030e01c4602c21116134f0c0a6404787e610e4b9d8046960f23d47204af393b238fa153c7d9054d292e44989d98d2e4b7c9c19618926f146c398c44d1c6513ae344889313b1113610f8ca685cb32642c686be84eb23cc91c421f84ea3834275821f0e620b9435a8937089a221c22981b712120b6c021867f046a0fbca984937889a292c5f28e870df624dc2ff4a4b88a606dc44396af0d1608dc7bf8d43046656e4090801d02324dc42e0968f0d7a289c37392b9030e0fbc0f3444d9bbe1a2cbfa8be51c8210ac19d8e3885cb13ac398821f04ea0ff4706842505ca06dc9ff8667089e11345f2868b1c82388c594858f0d792876adc94e9046524de52597f292671a2cab7486381ce0d5cb3c42e59ace2c2458382e50cce2f944318dd68e6309d410f873103f61a2c6ef8cf9085229946c296c51c711cc65bf83fd02d7504c212414383f61a2c2148a6508be089410b8143026e05aa112c9610dce2f4c5138224843f13ac3988a1d1c1a1cc44778933043e2f92499c27509d61cc477788ef0ada361471c8e3f1bf6224c3d486430b3e1f8a10fc21f19f11cc613a84eb0e622dfcbad8be5122f38e43ae8d848e6309d4275873117ca2dfc1f984392e762cc4b998dfb0b425fcc6c247319c1a09d427585c716fe0fcc12184391f26322c7c5867d177203d4bbf44eb84ea07ec34583fd0d6a383448b8c3b141a289c37389330d62221c2288c0503861c7438a96af0cda19e433e867f040a0074a4487f70ffa134410b80dd2d02150cb0187bb0bfe0bf4579877301ce13ac3988be5126e1c92602c275122e30ec5068a2517a6377c9578cf8926709d448b8c3b141a24cc67c844f0386377c7208b29944a2e9444c842b11a621e4ba54933941a28945e9940b255e378248bc2750d16363c6918c3b141a289c3738d81141a289c4e286e7144a26ec5e988ef0d16383409988292e1a24cc48b4b27aff226b2499c9c51c7e5b8c6c2491783f62c9c5948e3b1c4233dc44993812ae622dc45c946d031a0624085810d0bca245c4998919180a03c26c7ceef04ea348e3458c3b141a289c3738d231b032f946c28d7d83f65862691c82916ff2dfc7204c05af222e86184840c96ff502c67c493782de20c2460ca25144e26ec3738855938a05fa04dc09b14bd) (ReplayFast.packedGroup 6 0x1d6471197170a7111366ef93fd1d0e38fc6a2835f089a2f949d58db114ce10a470681f50a4e57e408197a71c4511367438d4506be4ff471f96211c1a3b7c9d58db080a7042c0dd8e330d16006c6ef844d0b321af4518894d26ca289c37387851c8216f422797f516522f946d88053245916f671985bd08991e167438d4506be4eac6d881fb08be568c2148be52fea33e23b6c1f51d66117c65e87d11396040c37389c30ab101b634d806d0da11d6e21696788e6307d421496788c2f3acc30b8cbc8d934a4416d867191362422085c10b1c711566ad18e0c821730ec29982c1021615642108db08ab319c467c94c71c822264215855907ba0f7c6a281c32ffa113c1458be507b258d443c8a708ab310ac44c845d13922e9443b88d51c461f44734812f13862f942ac8e0c8ce34abc5e989c9085222bc31cd6c5001d1786b36960c8b8304bcae592488a6730ec299801b0e6238cc5068a270dce170412a8a470b7917065068a270dce4c642deccf903ea597c6c245338a6630ea2acc1fb2a7514ce3988e331b62283451386e711463612288c1c3130e047c04a85c114bd11ee4e6861912b9112e47687d109f508a6097926c81371eec0e1869d0d5a4e442de876d113e1c1c28886810a9e08a424e809a8353193c2de81a887af1a5c15643c3889616e43ff8e6f0c66541a0d4c50309fe18cc24d8fa92931042e71f810b0d6a229400d844d0a362bdc51389c5121238e41e187a71b621e449bf8e408217006c08588cf1202377c71f8e39187638cc5978b2b08f636c42ac8cf924122f941eb8e0d248a37ec2d1853303511566a43853387be12be9698d4488f738fc4468e39085611ec67c97fd17ca0f5c1b18e0d06561f443ec903b1c4511ee34b974908f622d44048a792e25060e4de88548217060c1608e41088e38fc71c8c3b021613a467c432d8b4606a2085d4b30fa21ffc711869703ea2cac59792d31b0a351476b87a907be11844e489cb139e2f4c37389c514ba51b410a92df1036042c0868189031a223c44887570ea6286a160c01b1bbd060e6d881830036377c71f8e39187638cc72e8a7914ce2f4c5f292af1b1d060e6d88e3f003607ec70688930582377c71c8c3b1c66390467c869b110e01b4bfe8be5065a0d8c0e188870e2a388c353818326a60f741ef95ff1a890cb65f28e390b221c54711418388a6070c34b89c913961b9c4e28217117203743cf85550a0e19ec33e89c7294a08d41968f0280db114c0e188870d6216f40c18d432fd608cc33c867f00da010c36386388307114c0e188870b7a1b34364804305b619fc0c1867087934e64b0642c180360b046ef8e39187610a41b181ab2e6d0b06449801b03f6377c71c8c3b08524abc0d588be84af35cc041892513d5006e00d8ca6827b11cc80640ed8f960b1a06ac7591add006e20e801a808f499c12b8706803703b409e804701aa0b046d682391f2607cc00d42c191fa177a098c19d177103b609e804701aa07ec098801b8036383409e80d50d2a5d6c0768be4826308e41f9826711fa38ca076c59b05821af206ac4231b62011c09e84af01aa233c5bf8e3281ab011c09e801b1c1a03b4328824711fa1b4c2ac866b0cda16dcaa980d51c4d03b60768be51c66006c70680e90b365d04bf98a270dce55cc6c940ed9c8204f41218a03008f38e46d8813d02622f940238d41122e38ca023c01b1c1a04c45f280ed0792006c7068be5027a011c29945df887a2f32023c0e90b3a34040238187166607ec34a87a70bb73b2410c4533919e38345f2859d11fe245c71a8b23164a1e9c53597330bb50f261e48d2b1c810f260fd8e33058224ca098c0ed2eb604f2076c01b1c1a04f4076813117ca0f246d78cf70bbe350429945df9b5e03a471d8581992255ca1e4c01b1c1a04c45f28ca9027a0f242c08d41082236b22c0c59d144236ca1e4c01b1c1a04c45f28ca9027a0f245338cfb1a82104467a43c9826203b4654801b1c1a0f245f24533a81638c214fc96f0dce228a098c4231c7236c467c80ed027a006c2b68e0d026210bc21b94750dda37ec2ca8e3f1a8a5de43ac8e230b7247e2098d40b1c6503b6654813d003638340768d4111de38dc6da8e3d0b3204c45f297f31b0d04c66a088ef1c6e38f470685990d2a090c1ba8131107a37fc32186b9144e1b9c4518d8682630dd41218d410ada23bc7138e3d1c1a38dc2cc8cfd0ba237fc76090f50c8604c44068ef90fa244ec51285a729aa35e437640ed827a0a7c076919b1c8503b614f8ca91b6204f400d8e0d01da2f942998cf71c7a01043da88f51c420fc633583f08a6703b400d8e0d14ce2f921f8c43f2f4903b609e801b0ada03b48cd8e3c81db03b42dc8b0700c103b67068e5d1502297454189f914f227ec3d388930d2a0fc467e8b35166e389c6ff850909c6160ca78947b0a6612442ef85e10faa1f5c085810d01da286a1f8c375048e1ed447a843f0cd6018423f88e50afa0fc43e886dd103237cc3ac8d38853f32a409e801b1c1a16045f280e90eb638d471d8cfb1c8610fc3c283f30376221caff961b1a8e38941b08ee702060a7a3adcbe51c1a32a43ad8dad1b5e1664510475b81d255cc3738a2714ce5d0471845819c7e04f412183750036160441e8123195238343ad8dad1b5e36847518a27125e356a3adc6950eb638e241ec0ab1e69)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x35441ef84592799129e1eb803f0d22129c27385bb12c225945e9931713221df424685bd031e19040d597e728da073c5db810900e201fc6d5931d1b4516f62dd869112d62a146818cdb2dc63332273c3d7094e52cc1c792d30ffe139c1ef8b9d1a9e32fc6858d3f0b2259c2253c4a700d116ee0c78691145a0854296c1f519b513a6a598447071e1ce2253d4b30fa2111c1c788a707ae063c01f869125a61ffc3b3801d09ce0f741ef973b2662317c65f8d4f1a7e2b6456a8333034e06fc0fa82c30836085442d866d0cfa359429683971a6a580c2e28723094e1542273c18f0c821a4422c93cd274a340c66681a72c1a1b7c4e581f326ed11664ad93170dce273410a846103ea3b5c68143d7807e070ca63825307ae392c6e08a2d0dce272cbfe8beb06c611841ee83df2bfe35421ebc3d704a6070cb40845907be345c6a78b9d03f6224c4ec8d0a873f070c2298887072a0e7c1ed4459831e116476d8461139627343739317145a073403e8d1688b32edc5ce8a2d148a54821ebd7fd007d094e22984e882871b9c4e283d6820316aca10403f807e17ac452869102860d3c08082531882300422c8c1d0852442a22cc887114e111c55644079a0e5f9c6e041438202094c5518aa71802310422b824f007e17ac45286910d7628945138a2914622f4c37389e726ca101c60e8429028659644d597292572559422f8b6b035e06c408180bf032203740f8817102ea26cc038857d0b7617341f38c3518520aec9ec4407ac7e00fa129c101007e17ac452963f0129040601f84571349025622c869119fe336c2de86ba807f221c04a845708a218ac3ff803f064e040412983dd07b2069c2738c41188a300461a8c1d03ea1634214840689cf0f7c273837107961166bf3955d1b710f2e66d8cff1a062e443ae8ccc84a717ac45285e908b2094c0d383ca8203221c08045e98bd622941ec8eb9034e094c22ccc411802596460e425394e6094a01fc45108ae221c3158095049e1ac401f85e91212236c08080a1118e11648788eb121f257c40028d610852333222cc457110e114431587ff003a0254127803f0bd2236c1ee973b1212150cb0188c701420404358845910d219e489395f1052e09e463790dd0fb63c6c3ea403f88ae025412785eb114a1a4401f83ed0cf20ebc83d818f1882311435d8a3126ca19c233cc679188a0d7c606467989ce0d7c681955d1c89139e6a5955d197d00fe22b888708a218ac04a824f007e236c48486b11d6e040405088c72236139caf88004807f44b487f911f075e0e748479111031e00fc2148c008ce3583427345e9a1fe116489644e7999a305c0d587b4820310840804095812a115c2f486c881275abc1f683d501260ba204ac4570d92114c338871d0fee081417e888708a6115c36481c3012a0954738833f09cd0256443845709a24a7c38a801d08a61b240e196af012a047c8da83430526297c33c854304f61ec233cc7f70ffa115c2ff854310e21ec4050883100a21cca338c45508ae48aa04ac4570d9202542f4c3270a23115444381c309cf0f2c1ca409588ae025412a8455110e070c6048a0f07970e741ed4395910e114c1e5420f88aa0e1cadc801d1a6d02864628908812b083c3768395023e260422b809527f6134204ac20f08aa3e047d086ed0bd6229435884570d22242446e85ff0e3a4c640e180950a2219e452f84e7014205cc06e85e912ce1b9c4fa8a270d7639147088e290b061eac9f6462b91ce19c4474420f823e083c4c0425384a636e22f4c6910bd1083e315820e8bd30844ab2818f1839083e22b84550fee047c10791b508aa17a421283b30c6e4a7a107c421041d18ae22b8909084218aa3eac5eb114a362c6b08d7b182e36340fd858d031e2952315c4571212231c46d88df0d621fdc08f91b50bd22c7431583b28f6b362c5398c168f631ffc00e8fa88f2315f43d8422d8cda08b23c2c18729291d8e0fd8a3311261032387c4290e03224c0fd845f1392272c4dd86e7138a102cb7187008c0f204c0884559886254b20e4c2ed0b460722021c98b008514b63b185090b061e9c35385dd12c2259c4b589fb13ea297454285650a5a207440c8ec31172181c25e870f06be156442e8eec8edb5c1445b47618b1235ca39dc5c50f611ce61998b728d6b141c3ff8a4e8b7b495451645598ec21ce439d8a148a670f7c9d244af938a27c43d38ec30be24ca2226c07f0b16052a160c10b0a66509416085330216200c00d844d18762cbc5958cf91c8206ac216952512ee2a443898e3f0d3a23dc9de93e91bf6188c312863b0842390467c842d1b62331c1c284af07ba0f7c01d8d44895f33e40d5952512e24c5c0e980831a8a0fb401d444d9c8214cc226920917ca30ec16092ff020636140738357095e14e61ef807d08c2252c0a2444d98760b04299810b1b6210ac22797fd17ca113447b93bd1bf601fc7ce80b906e6475c1ab8d84889b0b046d881fb1c7e1a5c4318d84821738e4029c10b00a6194435a801b1bbe113467c89bf261636c40fd85391c82226421597f517ca0d8c195845f0fb2272c71186e72606156229cc01b0216014c2268cf9261636c435a89bf0ca24fac91a8be51c7e299c0368e0c889b377c2268e41085a14e45f2836302ce1db471145398ca20914a3a8d4506be5d2471f869d27aa1b446fd857d0b72) (q (ReplayFast.packedGroup 6 0x50c6ca48e7afea056e01f8e4908ae48a451389c50eca1b9c72686911896063c516877d1b86123421092ff148e393c12a93bb1172056c0a8879f0f4e154c70d46078576181a46fc0e9113d122e6a6848b2ad2007212ec88d03f610ac204825d11a9237642d89c5258d20d602588350aad22fe2cb80812bf9227e56982109123216cade488f81ba593243fd2a10aa521a61a88d928cf319e4be1485588ae4ea2429cb091af920f60fa842d0f6920862c884790fb25a8c4a148098fb213b23fec1b70fef113c1ea83d907220a4ca9447db8fb202323ebc45f045f2354205834f045d19e619a896112ca26ec5d28991081619e420445d7911a25844b585d68fab0034a4547cf8d3625ea3dac863001d1db62c887d901122f7a3abd66728690f262d5944e86330f7c1e442b587be01f49db9352835b06b4007417b86c61ea4073814325be0f244ec894514b62a044ce83192cde0ad40bd475381ce2f7496f473987be01f4b8e417b81ce208423c817b02991c7609797b48e0310ac19d46df939658d22e6c63d245228ec2e68a268cf31e2442786718c821a44469887d09dd1996227871c8bef22343488a2d085625844b587010baf2e94542893911a916f64878e608a5b4d142fb43c987924b7a202c20708920eca01fc03f27fa16f21f4cdab00823692171cd0719d6299c681410f8ca2043c0fd813303760fbc4438e8708a23b6c1ea838505c610a4431845f139226ec8868d9285c70fbc328810f03f60b8c6838d03112606be4ec8ccc80f7258435585dd12d62a145cf896712922f4c08487cf2a5a1644af2814b29aa1f5c0d881af0292030c03d876c87970fbc9d582e30ce10c56b0c8d6085c719443a481bb110e3a4c22984f4821f23c499b403f8a5a0f2c087803f07de1a4418a81fb07d207ec44d8133110e06ec70880e92b462584743929108a2503c1c48edb0fa21ffc1ec8e452cf238a42eb83330b3a0b8c20291b08a5b00fc9d583cb021e1a4429681fb0cca0fa691483e9144e1b9c6be8d708ccb00fc9d5810f079614b40fd88870d22384472395a301d2299c4b38e4512923a1c3f88d4b06ba1cc42938715130238a408193b48a5b1a442f58db9164236946e083e9144e0ffc074865f0cc227c44e28b94879716f401f810f0d22115c1e59229144e1b9c2968d7d1d0e17fa296c10f079648a45189365144e1b9c2de803f03760fbc4438e930cca4eac3488dbd0b4a3584b0c8b9b0a590f2e01f85bd021e1a440dd83ef110e3a4c3328e45275636e45a18543113604cc22b84511d0e4a441c486792c064e741ec8d4b067e1ffc19984290f860f2c6c582931c520e8c1d28d7d1062297c2c88967008a25249308ba71c010c5601f93ab0bd6043c5908a3126ca289c3738db90d220c54338ccdb04ee358218ac1bb0df60c52087c03f27561a442de810f17ce2edc31e867117ae07ec35d8a270dce597c5d64671a7562edc54f8543113606ec1f788871d26115c35d8a270dce559406e84511d0e4a441c487fd273a0f642ff87bb0bd30ccc2e8c3a31061043e2de94130b7a043c2f48671085200fc1f781bb0d221b7c31e82252cb2442c95c8187032a226c2288e8725221ffc3768ded0ba247e476b88528dbf16f408785e90ce200fc3488e111c8a115c74385ff1dae03bc39846718bd207d401f93ab0bd62c846d28a270dce597c6b045e9807e4fac9d5869119d633fc66d863d0d7607ec51386e72cbe3332087c5bd113600fc9d586b10d464fac08785eb08ae17a433884290cf3150c44d81bb07de221c74984511d0e4a441c49603273a0f642ff83330f860e8c6374671a756504c6dc8b211b7a28ac52e889b27561ac435193eb021e06ec1f788871d26115c2288e8725220e24b86939d07b217fc3e883331b563b5c1c882930b1a207439183a319b117a644d803f27564fac0dd941307de1a4467f8cdb1a0618f435d81fb144e28ac3738a5d042a061c0ca8e872522339c3bd87d11dae258a2dec03f08ae16f22e6c89303ea1aac34885dd137a27144f7910d08163e7c45c80c32f220c2459345bda7561092293c6910bba33fc6838cdb19d61a9431e86bb112607ecabf44e98206088a273c35906c62eb20bdc6910cc207dc45c8a83150225a44ce8211062e0c640c8817b12f2481225fced71a9d129e2478ce688b3336c68388932aca101e18788b887d3166c074854c87af039c6b843159b5635842c78b9a81c306745734087969e0fa201fc3d7010e307401f869103f6221c22893fd251a312462280e1180210a418a8b6b06c657e45338527186a5ea4616431582661c041ac8c1681c34ff4624889308a2221c9468c4503f65ff45b589d9182d021e1c783d704a630040fa86ab007e510462494b30fa23eac622844707fa2a8c5528aa71552233c34892d30ffe303460b8ed7186a1ea40438215042e597c0c5819101ba0384616831508c20f749988c5f1e2a101c13b8b6a880f52cc19f88a7110e2e4c34d80f30b8a13a492d931b02e619f40258f7a862b1aac2ee89c91396273c4e889c514ba0cbc5cf881b0bda217c42e87531432286c43f81b1097e27b2043c7a90bba25844b386e712d6267452e89cb150a206c230832f173e1d5c15a875310ba0c5418c8a370182021a1ebc03f284a00fc1eb84a708b24ff42034459894e0f5c0c78641007e1a44a208d0725a6) (ReplayFast.packedGroup 6 0x22fc7178e071d1e19f418b93bd1c9d0c5e3d79481062e222c175841a878b1a440fa961912ce25244b2899112c22f4c07380950ca200fc2e184051c5e0424b3881450b1601c47039261030e0f12202c7f307910f16084952d028a182c03894cc80f700fc0398d0905762fb404a8143189619440fa869108ae39341b192d31b2a354cb0c84211c9a07d45aa8b510d22393c480960700f6386c72a8e2e8577025401f80731a12050c625865103ea1a44b1082451c361e943ca80ab030e16f4703414b871e110cac283d2828707d401f8691031e5f9c0d582151b86259496993170a66354a039c095007e1a442f585dd0286370c0fd825d17da052c6258651047601cc7269631282e386c72795a301d2224c4b083151c5e16dcbd7924b1c0d01ce04a803f0296312c11d8651036e09745f681431b8607ec5a98b570d2211944e589cd0dce279c95c95a3030e386c6b681eb0d364c0c9c8807107f61b447178e071aa615f431f8072829700fc12e8bed0286370c0fd80950d2217740c78641145a17d419a896112d6123442d8a8502960aec70d96751c0e4ef49258e4f1c5e224c18ac6a729f90aee33385c30d3638bc35382bb1c9e23dcadf42bb912622e44e3879f0573141c2a7414b807e050c6e1825d17da28b422781c312ce27d4320818f03f602543488e4d0296386cb3a8e070b8238bc28492751b29052e01f81431b8628b437389cb04ba2fb4726935307ba070c227818f056a354c14583d9111218cc314862326220e4c1b1896b150a259c4a486910c8217d42468b5316ae025434d82b901361eec703807f0b46052c60292ad01ba4e1a15cce4d1c9e5b8c6ca425daffa02520a1c03f02862fb404a930b1896063c9698d53010e1ce20a1d209012903c66c980e717d5030666697db182d025604a814301e2030412e9229144e1b9c512863d0d220ae4210886911ce336c2578bb6857302540a180f1018209749148a270dce28944fd869108ae10842024111862a2eda04ac7810266050c07880c1245228a44f38a270dce28945e9863d0d22116404a886911ce336c5808afd183a085410b910b1e960f14b8a952503760fbc0c38191031602fc0d881951226242c6d1893d136204441f3856105720aecba7445988420972060d229144e1b9c5128ba5137618f434881fb113210acab2840b08124ae446988d5221603043c3830105e6062c43d966484bb050c078803f08ae240c22c852704a248a45189365144e27145128ba513761a442ee8709121e54dc5c8825d1a0d1c269698443010e44b423090ff085a0f746838ccd1d72223445c831b0009149e0e1845908ae00fc48180f1028648a451386e7144a27ec348844f1652000c202cbb7062a2c0c57f844f038607cc32f8665046a0fbcb2b8103025e53a46d5819d2c3e5bc46d14003889e070c22b838f25a64bfc1038e09080a0f8c043801d07de5ad475c973b12560cc4192833f033a46dc20d91c923ce34443c39267008a01243848ca3000645fa22cc781026603c40a19229144e27143738a25137618f4348880110d2239c885890f113254dc2058d070a4e116428d88bc921f336cbe08dc091cf10ac2168cda90d307d40fd8cda900348a45189365144e18f434892d30fae10b4be0910b10d235423ebd2d3158a2b046838cbf199a24bc1a88ceb08c2056c1ef8c008f0303c40a181c32452289c373845726325fd42278665165207cc50f8c1c8c0f0d5c6c540f181e22f9c0a186071b7210ac34881fb0f01181e0788be702861a443038cff03ea10b43c0c8631b15181e078803f08ae10842e6c9030a57111422b8a4704aa0fbc99882072cae4bfc1c78be7167e2d0c9698ae3064a362c043819d01ce344480780a5011d03c60a186a90d221774099852b19fe07d4216805b188206ec1f785cd1b72226445a861324fa593c4f78961141226f410a95650816061c0c8818b01861e2418081951c020bcc4ca8999135224d4bc8880101e117360a1852b19fe10849698e471a96362c1a897488a57050c98c8db9085622640fd97f5023e113c6208a2d12c21b9c4dd8ba513961f5a257d715042e04dc88541498ac605220a1c03f1c92050c6e184af17da00fc0fd86912452289c37385cc895f00fc0a18dc31c9204cc0fd863d007e2d545a88691245228945138a2917a61b9c4f38a1f042e085462581870322062c0dd83ef032a381cbfa8d092e5226ac5728429017e06c4885891b03e226e449d83e70572181a0a1c42108ae109401f8e4908ae48a4518894d26ca289c373838f02862fb425783ef1b2a06ec01f869104ee587407383571a12109c10892ff1e2a061c08194c103d912be5f68e490c7a312c12a818f0f02291c6844143807e39247278143095e365401f833d1a1207d49148a270dce2d4c5ab965f02b6386a257ce492452289c4e287650dce1a44625818f0efa4eec108848d117203743cf852b2c9a386a0a1c03f1c921a449148a270dce050c68481f5095e2fb42e6d6191b2912be01f8e49028634249148a3126ca39342578e4f0842370c21496c51b2912be01f955d189648a40dd83ef144e1b9c99f8187032a381c2cf818b032207d4348821702662d4c5ab84af1c36056c6e184290b99056e07983d2828700fc7248e4d02b6050c72784211b865fd45f6875d1b29050e01f8e492452289c72688e717da))) (q (ReplayFast.packedGroup 6 0xbc41f7838f03760f54441887907c6031c09992d3010e32fc6668941271e2b0456296b507fa19446838013030e3444038803f020e33ac2e187b929223594026410780e6223406380e7012a03e44978cf1128a16dc3f98145020615e2026c5c30d361ee4a48802d016a0be4289841b0db6153a01fc0731a0e223466680e70266021c5618095007e115c4808d030706403c0bd879101f9004e039888d018e039c5618abf0d52025434885dd0ea60844681896112ce1b9c4b58ba5129226744e58a8511a21184b8988b729021e8c3d6885d19d6101467887dd146e15c44ca8013138e15740a440139306039c0fc81f705ee0c4c13487770026041c0a2402f818e01cc348802f03ea10b40c88073085a07d40638691031e25f40d595a7235219dc4b789710dce1d9498b82130efa0bb438c849313ba29a4430884d10f65f5a017c0c700e60254348804d031622bc0178c1d03f610ac3da402f831622bc0c780c7012a00bc04dc00f035a4f84b0e402f809a062c03988e70856109c2a1818f115e031c04a8691001e06b41ab896112ca259c37389e7262e26444fa89cb0eea1df4230885b091a0f741ef8d172622026c6de88f706e60e94017409b83860f7414583d9111221e431986290c462e945818afd16022bfc320818f115e1a442ee81b10366197444b889524ea13bc6d2809b1b461d440e441b3974a1aa446889c70fa21f6428395691b5506c60f98661046a234409787d91b5506464318c16831701342a540758dc60f52026c421018e01cc04a804d00ea3004683888d062e16dc2e18ccd19e203e4675407b938a5eda03ac449009a031c099807525a60e3c97f8e09010e040c0c580c700e6223403d8c35182e03e4616407b818e04cc0438095031e01ec39c857d0b9234d41648d2c80eb0134063813325a64bfc043810300ea062e62480f10a72354203ad2ff0206070c1c783e3018e04cc9698087012a1a6c2e1866712a21124103807300f62a945518aa7186a305c606818b00ea11841ee8eb927ba0c94198888308361ee433d88ab054901d6073888d0d521a442ee89cb139e274437389c5129258641089713116e05140fc81f703221eb43d185ed10ba01d40f88a1b036621f425e89ec831730340998c290172162c4ed407b818e04cc04380950d22063c39c8d0b1a7e039c108896512ce1b9c4c8894913961df4226814508c21234696807107ba193ca19404d80e601346008d0700f6340a026c03f08ae24040638133009a4b4cb6f80fd0706403c07483d6809b00fc22b8901018e0254922813308ae4b4c97f96df0dda0e0c05c812523c23e4493b80e7201e5424ab8804d22fe427c15b818f1819031e063825d07f62a7454c8073085a07d435486910bba0a5c18c8bb7113222d493e86132c9e27bc4b08b4f137a4ae4ab2840b0322062c061878903610c6614b80c704ba0fec03980872e920c6214bc0c704ba0fec3488073085a07d40e386a90bba0a5c9698bb7113222d493e861313de27244b089bd08ba559420583e701861e2418092a705e50fee04a82452c4201cc32883fb03ea1a441f781bb0f2a4dd40c3821512c2259445a89911b4a39846d143fb812a091432883fb0b9e1b44335866d07de110cb9d8d5502950fee04a824500e610b401f845708861084b3d438b87f602a4a6b425d812a031c1c5825d17222a6c54f849787de25ca12ec0950ca2091412e84970b9e5a9c36894011a0d125e12e8095048a588432880732fea336c6758d031a0e226434e93d50da2339c2be85b90fb633c212ec095048a58843288073007e1a44446825d0b9e1b44336849710d233ac22cd69919990976457824508ae240412e94012f010e2e04a80c726162e440a18095261609145608ac50ca201cc01f869104ba173c368866b0cda052a12ec8af2c4233ac22b8d03120213e41678cf0818f031c039842d00b62a9c55181f50d521a442ee825d183a226445a927d0c26593c4b089bd13de085410b840b018606440c58789060206c617989951352244c1c581b110f64dca12ec073085a016c12e82bbae924b4c60b8351181909762108c48818f01cc15d80c717222dac12e8bb703f622642158a2d12c21b9c4dd8ba51396070c22783c588120cd6469845d06070e1443c970084bb0c640c78073012a1a449698bad010e2e741ef846113961b9c3b289c5125e08443be971317ae0374246879f0b86154a063c2bb012a0f1406397fd1801031e40180730d2209744738abf1586336c43485bb11325f0c19a896112ca1b9c4b589bb174a26444e58a850816102446a845f08ba1e1c063884f07be19c41b483032e250f1604a85cf241230040a18317831e01cc34892d3199a32fc1a883df08c2272c3738765138a24bc108877d2e264f4467542bb80e60aec54c8a9d16d62fa418b8bb703f622642158a2d0bee19e218bc073062e0c662108bea862f22349698bad06322e7215dc07305760c5c457825d11ce300455f8ac319b621a42dd88990cf10c5e039825d1802336c68185f71a0d0aee039809524123004681807b02871084683407b911a4b4c6668319197d01ce01f80731a1207d434882bb17da01ec6e1842910c6365203dc03f00e6342415d8bed0286312c0fa80950d2201ec1c783ef0376110c969938f1b2a354c043961901ce259c4b58949133a2a141e28e1b0082) (q (ReplayFast.packedGroup 6 0x241c0d881bb0c9a071c009845727f2068442883ef04a207b409985f302d2057414b84dd0d160fec48795370306341a1fdcd091b86393c1fd8d5289bb39246dc8cff1a960d7c93e429787fa0e3c76b909f2392403c01c964a8363115c0ee89070026042c03c844f2fea06dc32681c727f2068414b868b000606c40fd84d1126610445138b291c362714727891d25f513460098bed03062faa0d8cdc31b822edc0d889331b4a289c46e92fa80070ff400142979c9214ac5f38e471b720d8c533869708560a5a150c4551cf10a5e76e825d852e38420eec013021601e49fc82a0833f11440dd88872d5e19343a4819f04ba297c107829303ba0e52150c4571212004c08580790c9a06840dd88870e92471422896af0cd6298c088c65526d501e6268811100f20a8434584dd1802312ca9b8c1c89bb0a842688111141a28945e984dd2fb64abc6e144dd854213445068a3126ca044403c8d031a12239cb6280c089a30a843458079022221a42688c01188a30742148a652d8a305a268c2a10d1601e4088886908ae004c0858a0d144a289c5e986e709a24c7c9578427110e18ac2128aff10e6150c3d88d612cbe08546d2818709463452268c2a1141a28c49b28a270dce1a2c08880790026042c22b8ac51582336c95c84b3030e0a2cb4083ed110e11441e886250c560e4c7d4886f2d2a298a150c11100f239146208cff1b724abc5e989c908525b146c5411180f20444150842109a2300462582bb189113465068a3126ca4b4c25997db1c9a21946a944b39a06219465f42a188ae04444838079049e33fca8f8e488223229c210908a80f3115c259890705420954268807902221a2c6258b6b188a1c0460e411188ae0a8412a84b3120e134403c868b0026042c5068a270dce070c227977b02224ae459481871c9a2fb49188a928223115c1508255096613444838079295a07cc5068a270dce1a2c08840799b7201e472444d188ae0a8421a44b388ae004c08582a104aa0e1c00e8455038652b426888870a8639c4144867f10e65abcb81812b27263454254820e8573163461a42a18bda0a8415c80130216108443986a10966312c6228c1d085617dc60b44b38bda0a8422b82b90026042c4838421026612cc5068a3126ca28a44f38a270dce28945d2864510e61a8434585fb0c0210ac95c8911113217dc88581870396235446992ef1a2a203430a848d09ba35a2300c11f084221cc3508457089e199433f88cd2d1a21948da8d168bf7047c21086a10d66178c22b844f0cca219433f8d5306e246d4af89436896739347328dbc85730a842f6801326320ae46258c490306307215cc5ed05424c640998a0d144a289c51889bb0dce27149b282b90386113c5948e4f1c9a1d8c432838525fa354a15cc457141a28c49b28a27138a1b9c3458013021636f46e08dc310ca070c22784b31a2e216c1f6828b0bea0f62150c4570026042c2f68953084221cc22a82b90386221c36496810a865abc38a87d10f6217ec2ff8601188a303461a8c291dae1d6415046018d16004c0858a0d144e28c437393652572228c0c38d15094638544328d34857336f460e8a0d03865a0451882b91a2d17de34596c506b2272c88586e70c765aea2fac6230c6e07dc1d945ed889e5fa408f93191b723914009810b08ae17d44838e49085617b427691d70fa21f640b795cd1c5117d622b86650cfe113c0e18c41167e134444394892d02150c38a87d10f62352c76b8e290bf6219470089cf0eb216249d845ed86b2362a2ebc60f11a516f690b8ec28b77544488644e58d320d040f692b109ca02d2115c22b08860af61f19267057a1c1a2ccc22b08863ae44a082951aca011a2b3c42d0bae5d22112c68b044a4ae2023c38f1d72110c13080468abb2f94208821e8a6b055404f819f03d914ce2bf947a8a4f1ebc07796992b1e197c29a41b18d1606c2277c19f014d12f640c945f14b6197498944af88a24a44b9d87b0892710a498f43fb86be1c3a1f3c7cb22a10f5e0738c0486f7178c36c431990b6528218bc42b22ea1b7a189c60f28b50bc6aab82108593168c99c42b9a6ca2192154c1a3033634da152d741054a0ffc513848d030e27148668600854b03a49ae9740852f216c97d4269a4ce40fa12ec199033e53a2111c68b0d7a289451389fb0ace178c32f850712421a02109c0e9175e581a0fcc42b0d162264bde92b883072234345842b11825ef43748183151507de33681f326f507c6b5681b2839303bc5ee94808367282c22e86190c124ee20d8c5990d7a289c0c5c6e713e227140c54191925e272cb06418b9d86216c3d388b926524eec246927882f7160c43287ab0d8105261a8892f2d6d041e0418832818f09841318342812b4b143e340878d2216f2039c48d057101864b088a2809b173c030403f8c7e15fc39e402f885a5ec4ba4813706c60dec111401380e6031c0098691012a20f40398013085a07d401781c7018e1aa434885dd111a5ec4a4389752e92218c074813710be0d8c1ae822307ce25bc4d989c513de27dcb2497128027004c0638073012a1a44026803f11ce21a43da404d802601a201fc095005e19440db823b07de113ca568e712e7604bc00e9614802700bc04a930b02860254017930b0026031c03983ef071e110c0dd8ccd07aa587443c82a88027108404a802f084e) (ReplayFast.packedGroup 6 0x173644684588a6b4b4c1ef8cbe8a67110c1bc87f3024650dc6668cbf07be0522295c00304ba342462584931b850976434800311ce22341de917522c20c4c4e58a8b0c2626ec22f845d11aa33ac600825d07be5a647d643bd91ce336c60e8afd16020ef2268d23b2b4d0c4e44686a90d2e45d48b08a8b0626271a263c42922ea2682249d17512de4aba1f4c5c50d32178c2878d6b245e0824391968b1ac9062e3d38697103a062c52d43d397da240411f821a860352cc681830107d20f4c10843e99a061e9c34b800327460f4e0778ccc86031e9c5608ac50d2e000c0c3834125d61234396885b10da3b0c3fa8a8319e227e492b42a58dce271410a905b1d850976434840b19b5089644c840b1e2e2352017c697005d067e1c793dc832b1a5c37389c52f921d320c1c69d115e1b3c2be8c0501ce003a0b4c4570006024c70a8d03188a1a540aad789020f061cb52409391ee00c203cc3e919b5000e03c80131c66024c9fc800300f236e40aa81691c9210ac303810700f2391c34b80031b7207ec04980131c6619340aa96791dba03a412e410780f2004c1808e3280f3000c009810700f236c40fd855c80f30654049864d020e000c03c8225030637045db819f1b860a946d2869f0cce36acba98a27138a4b1c111c85b2735067e001810703062edc1128dc108ae01e404981950d6619342f18673096a471437d87f10cd619fc6d589810b1e040c1114183844a024c0ca81b70c9a115c0c18749110e114cb57819f238a19ac2fe83ef0ffa012c0f6419f832a060c0cf8092830707ec03c8093032a08940db864d020e1a2c0e3801309a2104418083ef03da01c422783d303062ca470c8a3919710f4e70d869f04e6199c2fe8e071c5e123441943018342024a112d3f90125065622b810704a2214404941078602024c9fc807901260c0408397f503761a2c00181c700260f4c249953708522b941128e4f118256841ee81870c86065470344938026341c0c18d0887a7243c6e1430181265fd43458003038e01e4009821f1b6233e4a9b84291c82504cac88e3f0cf6230448687212e4d0a5e3218da283f3171c945415582aa2f9a0bfcbd3062a18444d54155800636e403c8093002638ccbfa8cff0852071c0838e49116a184c4b08a79137a05fc9fc8e46820f19342f186b1110e1144ac8867b121a06841f792a881b71abc44484c68183142429940038126115c00180c103f2024c06081a10c9a01e40dd885107de110cb9d81ed01b605546a440c18026000c0608e3319f25f042108e3e8183030400181070126115c0fcc25110a1041e04980c1052e2d4c5ab80db83421934b5a81bb10a20fbc0ad83d303da14d40ca874305f2057406d40c18126004c9d58e408007024c06088cf020e115c9fc8903067a000a083c107012606dc009821f067a2f942cd9741144e28c4373936517363612083c0932d6a2d0c59f80131c6619340d0816b27f2115c06088cf0b99030606080932d6a004c08382971c822d5c5a9864d27f20684727816b17da004c720868b1b2a58741ab89cb22161374321970e82d706dc11b8f7f136d041e0608093036e004c21397bb290a040c14b8e4117da06846ca80131c820d5cbef97670b425c3c70d40c1852e3922049c169012603046208c0118961a2cbe0842d2a6e05ac2108c1c8183041c0498079100607e447383012fb6283466d8a311cca4d94b0e80c08603004c1608079100607e40498cff16822cf40838db9255e25dc54887131c8e21cc350889910d2239c4b789bd0816331c1c286e703561b849b9822107ba0f7c43c8d4b0076362c31283012f924bd20fcc107012605a47248d090926370a083c42103f2041c5068a3126ca289c4e280932fb61a2c22b824f02d2240c3eb870883f3041c049807910062d0459e8cff035610b4a92897715221c4c2108e46820f05a4724868b2b8a28c49b292d31b2a1e646a9409382d2024c6208c4b10aa1a2c60e842b11325ef4ab281f9030e07ec00982c1020e1a8443992f50c761aec8858a251376102c1808c16820f307400981831891024e2f98a0d144e1b9c29588550386004c160807908ae113c332867d01262ca42f6866503e6113c3458873038608542fa81f7030e524c3258d15091a041a049c4570cca081433e844f0be6283451893651452279c51386e70d16004c160852b10e61a8442a81c302d201e46e19565257217d406e81872926024c6a993a117d917ce0b48e4910aa36e444c842b0a56070c03c8457089e199410285f307be352c2fb837304aa2f9c30390f08bef113c1bc811f286e46d43f382fc8be705a47248013058211740f88a0b139a061c43c86190c124c5c977949303a638040418d4a8bdb2434bbd4093a5ea192c7038603091a2d5c227864503860de408f890d1c5e161c25b883309b201c4041874f2aea354cb6680928a5721542a5448b8de61c1424544dd938a1b9c70d97d31b290fee6e092af1a0d041e6d58da3020e345a14bd63f00f107762cd893082d7312498f8d0682d301e422b963f02d501e60ee8013021601e40b48e451c9a0a5c68197c127f2392a14bc1691c8a1a2c0ee8e4d00f2004c08581b72fea113c5f482971b7a07ec0fc8b290822061c35d8e1504e637d214bd7f517d25ed438e81031c56163cbef8d8c83630d8c93e41698026042c03c81dd08ae)))) (q (q (ReplayFast.packedGroup 6 0x1fcc2db95cc80f3000c34c8bd715362a7c5db8bed00f22dac11d8ee5143901e621586a9113207ec34a8803000601e45f588f728de3ca45f08509062a285c4e4896113822a3c22f822508b901e6215889903f645d48b083132d32272c54589bb0a16117c22e88d508160f7c1b44031828600c403c815502d24fe40bf93ab0006061470c80931c3506160fa869501d206147258e4f06c61d6a0c2c6950006024c1098e4c82ff2f5c5f4817f27f22faa0bfc0030c92024c5f694b31d0e1f443ff8b9d17c20d7c2c1818a82d3000c22b814304960bbc2be815500f200c40c2816927fa52cc3ff817f0332382cb388d7083331a5c02082131c5505a60a1803100f2115c125800302d2086a0c2c00305de15f410d864917ae2fa40c293fd29662fac3e884e70315061622b8169884224020aac0790062050c00186990c9233ac5c88d030d2a04b410981850a6904b6074859d0d2a4d4c4e589d10dce04b203cc0310286000c03c815527fa05a474381911db6066470c8dc10d2a03a4398419980061a5c2638dbd042636920c8c00317d62edc5f48b9d06be131a0b4c00308ae092c177857d02d2064470c8c2d092636920c8c8692b4625845e9819107f631220c8ca210a6505a60018beb176e124c5b54155828600c403c88690322115c01880030286092c10d8901115e01e4434816902aa2fb46e18e1b06c603a421486952cf1055643488e702aa36940d88bd682ab1a540aa83632cf9055634a800302aa2daa03cc869000633ac5c88cdb1a061a5407482e306c64ff4b3c88e71a1100c60a18003284a00c42218079033222bc47b946f01fa003c2e99017085a1f7a0ccc079000650940a1819917d6386472786951079066603c81f5000650940a1869701262fb470d95a301d24e8c3d78d9481271a5c0fa842d12ea223442d92eb030e0d9203cc07900065094018814319d62e440498185a7f2341a049c0e90d2a000ca128d090d3219240498cf10b0a528442d92c7150625a4096cb6329560842049cac1158a061400186990fe616dc04996b3025906160cc81848127000ca128d0919ce165c99187af199901e603c800308ae050c12582ef0b6e024ca12803102fe1f7c0018301057501e622b80030286092c17785b7012650946758b911a12341c678888d01f23332018c143006201e40188869032306449fc8beb1c32370472795a308521b9c3094191838e000c0a48bed1b86386c21484c722ea224c8b080e906ba25bc4e589bb148626ac22e97b9081105260018699044625d203cc1bb10d233ac5c88cdb1a121a5407488e711325594b3c896106ba26ec5d28cbf0812234c1fa838510f200ea018c8030006115c0498031049623c417785b7029201e40bfcbeb1c3201047164079800614ac3db807911ce45d4309414990d2000c6758cdb1a0e342467888e70a120c4a0a1c00304ba05fc0a484dd000605a40a181f5032230b4624869527fa312c2168c1706b203bcb3c419183ea000c969800f084238646a883df0bc1050e0a4814302ff052426e800302fe06446248c45183a4ff462582a5854a49f20c8c17f035621a40a484dd000605a40c886951b4a10a411082a586b2003a0c8c4dd029205a40bf81ab10d2000c0c893fd1b8210a411083591b25064600181911c9e370c214810714dd064600188e72f12569c0c3897715225a9434c864908ae370448088770d9e16e471641698006392c9fe81691c9905fe434814909ba000c6758d071a061a549fe8d0911ce05fc37389cb0c7105fe08382148293000c12e817f09ba000c15281f50292064461687a708b2305a0c8c4dd02fe0a940a481f50d2e000c0c88d710f5213444e584f98dce271410a905b065d134643292d31a69064600182a5060213740bf814903ea19243d3819129660f0c3e884591af6160c0c592d31dad116634b80ef2746597a0c8c5cd03223652180c6972f12416c4ba41499c2a05244978d8c829338540018b45169231141808e4d078638aca5987d10d3219244b789fd28da53c40818e030b9611646a783df0292363222cc44306e246d4056855a86031c4c21684d0854b05fc34b84dd000633ac15283011a110a9668188af0d32192422b88cf09f224042dc86ce82ff000c0bf825d848a21420bfc8690d2e1374001825d08b214cc1528c2d18963074449916102fe318435a8c34854b1a5c0018649092636946e187a7054a1144001896f139627f452d946d10ca040c68b8371286e1f443ff8dab0b0653c49df88191b4612d43a785cb22e114ce0018dbd0926311222cc86919d6336c449845884bb21a434b88af0266000c34c864908ae233c12e89010d9e16e427c89750ace216cb5c821489f333ac27c8cf089bb000c2e782ef24de091447b88f109ba38646838c491c9e07d421695a712de1b9cb2f800e844b085c1ef822489bb000c2e7926f11e20bbc1228803026614ac29984dd0006173c93788f105de091462585cd139611842f6d2d31aa60d446ca45cd87be4b4c6a945338266200c00185cf05de091493788f10a561a5c299897510b64bac0c39789057514ce09988030006173c177824524de23c42958ceb0a6624bc66645338006173c17782450a6a272c29984608a6b14d460045338006173c1778245180214cc678888d0d2e173466680ef0f5e149c1a88a6d091a32fc2bf958d19cd) (q (ReplayFast.packedGroup 6 0x21a403c8143029210a47268155abf238ba0a1cd091a0621dc678411b81ae02dc094801d10d200c400184570496086c9c88901023636f466d8bb7183a36ac6e08da306c604240a189450899046e06b80b7025221a408d812d9a0e392c5f58eab1c59046e22b80b70006035c125821b12021144443886922ea4584449896f139626ec08d8429172206bc68140d7816e04a400e88690062000c34c86490d5a115cb1085c50e76240406b8dbd15fe30746e08143139621940968d1682871a5c57f86990c921b9c4908215030e4bac531886d2c05035e22b80b700061924018873b12021714b108129003a1a6435681431a0e2d3462486e107be0f746a880d72bfd050e22b80b700061924018873b1202114444385c52c4204a400e88690d321ab48ba9161112625bc4e589bb023610a45608c01096604b6b4080d7838a06fc391828b06e211442f18205022a144c1a583430aaa236c06b411b88ba10241ee838507aa4c440d389ab0966300205bc1290062000c3248457284a58c405b824b00f2046c6848dc31c9e38bc8ba810912de5ca208dc4570062000c3249631016e092c0a188e7016e000ca12845700621924b18824b00f204a4434889902aa10241c2811b0d2e05244318ccc8237341c716927d297e0d7443c812c816f000ca1280312c4202dc6848dc31c9e124c62540b786f200c400196210c924cdc4018129003a21a434c88e702fe2264111811b038a06fc391815508160bac05b8205079a04548f881f882ab000c4de89bb0c264584683411b91ce046c6838c490a821b84770838507ba0f7c43c803b1aa1046e44c88e710d2000c049917522c230044e58a8b13761174a2d840907ba0f7c43c8385007632fa05bc22306f200c400196210c924cdc2e18699023605540e281bf040a1c8c00b81f90a2605cc4118339286e02da0aac003030a341c62485410dc20c0c770411b844600c400196210c92040c08a811b040a0552111c0031582024c5a64205a726029c92d417f877a37020aac003030a341c6248a510a821b8443c838507ba4e3c93841298062000c32484571caa4c0ca8c812912025c343ff824b079206ec74383ef03421392094c0310006115c094414399b605246e0412dadee3542094d51911b21014324930304962544a7281290c6618d432483ef03423a4c05384e5005a0e44b7b407997222fac0a48bec806304b421085e300061a640968031040e4bfc09281432ffa382400e807908ae055411180e90006382400e930b03310556324869912021b3c2be8bd717d22f845f588b307a5050e9bf8793296504b603c800300625ff409693fd028605540bf8da51c2a386c3418e0a82ff000c01897fd00f204b49fe814302aa03a400193fd044a08146de817f1b55089607480031c9a38bc0bfc59d02fd081607486952aca25845d289bb03f6000cbfe844f08562264b3c840b11aa0d3c76d82eb16c105565eb8bb717d22f845f18bed0d2a07ec44c85830a121f6443b8a8b151a27bc500860d0ac9050e001812d27fa01e4018844f0386192409785c12e7a08d43e681f302aa081458d8142840b03a434a95a312c2259c4dd8ba5129208bc1028dbd183a08946d1422f9c9a381c625822586c61674503420588562264117967882ab04b4001864900621f34bfe8a9b028704bc738844f03861704b52814303461b34264412d80f200c422781c30006081400e822502aa221cb57812d1b4a385470c917506c6272c230846507ba30b4aff83df1a6904b60e18003110e49c425a844f0d32192434a80e9057637047258e2d2aca0d8c096859d2942259c90d83dd1292040c1ca95ff07aa3544afe8981052a0c9c14183ab057e0aba15dc0e90d2a084c6de8e2b04bb290c2c2831882ab089410280790062000c15e81551c9a0aec6e14225840a01e400180312ffa2f5c5db8be917c22fac112869503f645d48b085830a12138c44989fd0dba18344c6420580f2000c01897fd089e070c34c8649025e08d40f982052532062c112825d057b369470a8e1b062e386212ec457120203a480b825d0856393415dca671c9d09766de96071b81089600197fd089e070c22b8bb717d606141e9418b910e1c520a1c6990c9221ccb52932b0346066c37a8bcf0cfe2b8a03cc003006204dc03c844f028600740c58223963605a20c5c18b000600c409b8079089e050c00e80e903334bfc08192d302d25b7c552853915ad062e0188003026e01e42278143003a5ff454d8169a5fe04ac0928207089e070c34c85e30d5a0e3cba8886d10ea0af209bc23b10a101e601881c3089e000cbfe942500f2050c09b8dc31c3638bc0fd80e90b0a568ca50896b10b62a14a3c88731c9d04de01881c3089e000cbfe942500f21a643248169185a369421581851c3223dc9de94170d9e37c403f8f9d283a5f349588373202e527c8eb813720c50616215889903f645d48b089cb151626ec1e241698062070c22780032ffa509403c81430d321924074815511ee4ef4a0b86cf0afa05a40bfc873294105a634c8649186a36ac6fb842b00fe405c7ce95c90f8a0b9a0aac1550cc207ec6e08dab01f235820aac6952b4625845d281551b8238b444c842b0bae0c520aac96b150a1b9c4e5896713ea25845d289bb01d21a5422781c300062234963885b162212349288dab08560cd48864143825e) (ReplayFast.packedGroup 6 0x2eea1aec07f00fa34721a5cddb0fb21b721a1c3851a650ce6a3f82ec866b063c46f432d90522faa193c88d1126370a18cc88307364f7204dc5b30136216218bc0031bc50c4e0018c24860716745d785da860310f4ace812f2ba9080e4448a22837b06f410183b285eb0e8c988426da7a628ba070c6a30b5e5084b7e944e80df06dc22794930c4603841f7973b05ce01bc13642e7832e0e44a25426dadea54a2037c3ef089e06dc0ce81970ffa09b4a7495290c66076c03742e3840e24aa165c39d28950b1e44692de851f1f9c33d828e857b1a4434a8e0c857723dc2db852e856b123498e42af80a20542152d477030235b2148c18f010d0a3e43887bd119909de11d865104ed0a0e0c3807100d909de34d96311202274a116c22d13a509b60db844f143909ae23a97ec84bb08dc1c5422f91561e72112c46b1591088e2298c0882a30544a8441d7876e075a105c4890915081621d853c82630fe409841f991da13ea0f8c8a90bcd053e0a7826c838b1a443be41bf8036321a0d7c64d09dd06b61c5925e8337121425c41998b220bd20c8c51b058d062e34993a2830b133479c408d8afe0232065c7110195060e0388fa282ff162c16541738d2e09da0b4d39b07621be20b2d21f2531055603f81498b160022094c0e904b903ce2218129071e1924053802f01e6496c1f192672d0a499c0b295c282871ebc22c412d871e0fb41e88291051e359413440b791525a1204dc63311061f92049c15f0cfe081c1f4824a80f3082c289933c80db06ec47c4031874a0e9c975402f90ea571a009c07f0b160532001c02f002600c400182c1165a2cc424b8cf8805f00c4009806d17ca000c08594251c820b043288b2f165600bc71f869d0a2e23dc70686cf0b6e0104711406d802600c4001810b284a390440182c1165e2cacb1097f5048a173c1bc8e0d19f25a9c34a842d1c7e1c4cbd88a8f01ba1d2c2748174806301e401880030c9201b404980a7016e04b445785170f9a21ccb528b1125e6061c0cd848d028605240aa809b1c9a168c7034155806201e4001806d01261924053812d0a2e1f3443992f32d4a061c0cd8b11091a02dc0a18149115e055404dc42b013505560188079000601b40498649014e04b428b87cd10e64bccb528187033602dc0a18543089e070c7268b531896381c1b182b5143a2b8c03f8d530cfa30140c1949301ba1b3444487bb0ee505264578003089e070c57f8c1d1b7a368ca9485a300fe191ca8c8dab096e136c4f286e70359050e0c380032ffa113c0e18a9b176e2dac5f6952908560a4c0f883dd2cfd04b6049854a81af09cc1dd92f2816f1924053844f0386178c3568887031618c4b5787f7076a126413583db073e0e8497540a78346029a049c003006201e403697fd1c1200740b48a9b15d6039c0cc406daffa113c0e18649261608ec277973d2c624e4498195b900da040c00e94e915fe2a6c5a38b532d5e2c7c58a889910f20a9a03cc079084201e422180310006192422b80b7012658c412581a1071e4b4c1f78273014e250405a8d10812702dc01880030d32192422b80d7025a24043678e550afa024c5f68e2f2ce23652049c0030126392c716816717d504b605b80790062000c34c86490d5a115c443937f114e4eacba392d305de4e44af483832c4e0dec3bc83cf21ee3d6493b80e716d62e740418bd081af02dc01880030d32192422b8b911a0e340c06b89011a121b3c72a888d0afa33c43ec8af31999035e0188079016e4eac5c88ac3157e146c001801308ae092c600853527220cb467340b780f2110c01880030c921ab422b873b01e602dc20f8901110e302c1e1838f0ece035c094d73b075e0ec497540d7a726035a08dced7097e0d446c640d78bc609cc05384cb1e4902de01880030b8a588403c942506f202dc0fa80d71c9e312c34b81ab0b9a17b423089c9139627345e986e7262e51b410b8215020603740c3817304e601c49688e0681af07d4001842d012631240d586e507be4b4c6a840b78062236400e8003284a01e407985c52c421a6432485e30d5a2b046838d09180214d434b888d016e11844e589cd0dce27140ca9317258e1d3406e885b030e2c44ae381f7039a12940388dcb24b60e6411540b780f24b4c6668351197d01e601880030c9221a403c93fd0a2e02dc06b8dbd19b62edc6e1836302ce239c30b8daa81af02dc001803100f24ff49fc80030c92145c434845704960bbc981857d01ae10a408d812902aa2fb2094d27d06c62dac5f092af2476219a08dcbe91c5659c46c640d7972234246818cf111ce0d8c40440b7800600c432480790a2e4ff4b1080b71b7a336c60e8dc30356239ca928bd313925b146b040b78062000cb1081330c9201e428b93fd10d202dc21480d70236312c0d5822106b2365208dc8af0549035e21480031c9a311406b88990c2649f437086e7137a0f7c2058f17021f5f24b5240d788523934622889911aa48ec95740b7915e342468188e71132035c67887d9016d035e45796ed0fa202de0078359065501e60018129016e035c08d81bb00f236f466d8bb71b5637040a481090b221a5c6e1810f0dce0f2a087c363000619244e5894503425b7203cc0d7016e04a4434812d0236035c05b81290062000c34b80791d0e043c0c88edb098d043e001810f172101e600191751516))) (q (ReplayFast.packedGroup 6 0x4a1c27f8379178a34940408dcc80230de430588fd1ace20fc41d8837105a23c447b8803019600440628d270282419c908825b0f5e347a0a0c8fd11ee23c44168837107620fc3058011018a2e5c56688031ace032c0a0904f20da40f418386cb01fa417ca0f8025019a34841a3858b1a3903166b380350282017e908918f03060c1c18d91bc806b413c836829d060e416418d905e8023200c47b88fd11e220b441b883b107e359c30580cb0e6e0044062871104d200d4834830720ba0c6c82b805f0b9900d6388803509ae1d7c3f08a3e84d303f412dcb97159a15cca0f8d21021232ec13b835d09fe193c28180510c6a13142128025026b359449540c591fa23dc4788837107620fc3058803105a359c06580111a4e2b345658acf0e6e15cc35680c5209a414474484d70efe1c2c3d78d1d0ebe40c468f84ff0c9e140c24d8a3d0d8a014426184c50dd610946b2884b04d1031647e88f711e220dc41d883f0c16200c4168d67019600445cb860f216e1b2c07e941f084a34840848cbb04ee1124a428a8706b9004639b82b705560afc0629051208a412c3bf870b0636411c12d83af084a40b41fe839d0762412482a884f2d0626bc48c8571132e004417b40c5857e0adc30791910c26460c3bf80c5075e109484a83fd073a0ec417b918110724652065c0cb026a14a40a08fbb062241b2294d211062240720a0c13b178904d6827918f1fde46642b0813b0a522efc4e18bbc81971cdc30a8b970c22181c18d86170e22032c09a906906223ee209ac4d702821d7c2eb8fb481972e5c693860f026a407c7fb877f0f5e1cfc0658d1f0212133465d827706b9185e30b904d02823eca30bc60f026a3fb2308c611060a0c1c7de860f203d185615b82ab0c22184c307904706364112309d16b0636060a308c6110c1e3ecc18490508c233fb418491908c1f04ec2b084d7177e277c5dd460b86f220fc41d882d11fa182c1dc83b7250e4bac27f8bc5075a183c09d9073205e3d3483285f11b91183e90991f3057e3492305c8fd1ace20fc41d8837105a182c838906f20d6414c3078307056e135c8308d1d019a4ecc27f460b91ee23f44168837107620fc6b38bc50ae6182c09d913f242a464c90986cb01fa0c1c15b8425004e009400a91bf05f200b41a380511f4e3472305c60b172e262418d86112386400c188916e8c23184418382b7060a4092308d19d06123fca307d06f20d63efc8298141056e2e5a305c13b026a4082303c6071ffe04ec7db4607826a050482e46018c46266a2c9cbd10b262f5a2fecde50bf7000c65645f79bc6000c655401f803e304a2fac5972671005600a801f01ed17ce06695708bdb2e040018bc28bcf19ac97145e180062fda2edc66d29e90f261e486211ca908b611d822c86bb0d7460345d79d8e28f22e6c80514a516ee327871e845b06dc11642d9978a373416c8dda8acf29e48f144a799d6129c67c455b995a1f6464f454b9902327c271c20109c5150672e956d255d14fe34997128a7b14d463a8c930f5e32ba29ac535001e1eac64b45358f52474a299c49905fd14ae0e183d12e7629f4035823289df3d941db83b90f9613bc06e8dbb0a5612243e5818f078a300c60f842f240217c48fb452b8f96122415e818f078a5c4c54189690a5513be3e584ef0f96063c1e28c2d01de409c2f890188a5721a410b450b911a21a4285821912d62a14ac792df1c29142e0778ceb1b4a385421787a923aa0c2c8c644ef89de4224187907a89f7039c0778bd889df3f047eb85f11fc113a64468bd717d211ac5db44e587720edcb6644b1a502153c2aa805109621bbc13744e198023074622842f0b760b1a26ec65109ba4c0c00e44bf897e2c4226ec65109ea4c0c72f44d196d6307460084cb81ce1602264c35b085e09aa263c341097f14fc17744b9a0f641d4186908889671bc437f87c68933107469444938aae4a0458c448b8006374c6f28dcd0752376a142d287050a154a17fcccb18ba0bfc6314489800a4222166c1fb0002191c0e3800f030e01fc9c0896513ce1224166801b0e5e35c2166c699059912264b289e70002191c0e3800f0d360b3400d8465004a5a6a166c001099a19241778b11059a15f4270433980fe191c4f39317067101ce2ee81c500e6198a242d63112010c0e34b87a701d20c0a166c74f059911ae0c785dd03f61a5c72e8a791506271c4b48a11043214840e244658bba1a5c4b0896512d6271c4c88a850a0e0714a8e88b888b3000c6f48d9f06be3392218c3410c921a64bba441faffa3392204c04528fa03da04ac5530aa219f404a43fb8422039c5e243f3861631ca1cac23907e610e4b9d81bb0466193468d8394823b16bc287811d27110f4e3d59028879f16e480f94fb240d06463d78190879b1d3c4ea43cb8f5604f6073835b02790f161e28c470f5e30aa1e2c7a90f5630ba080c69d1caa231408043bdaf7e05ca1dac3b50f521eac6ea43b59bce1ebc6e843ab8006039c0778bbc87431ebc814439f83ea042423c8943128a579437386572c310e6e239950d1f9d062e3d7818a8733104c9884395847206dc997438b886251b201bc1ab03ea29bc01b8659280d0dee0018de886e34c249b1886682cb178c0b2436991fa4cda1b2c0411bb50d7e45a916085bf0b7c3ec952d0dee18645008a8d292d0d761ae8b970106) (q (ReplayFast.packedGroup 6 0x8bc62c842104d90a660978c9e84db000c65a84570bfa3204215889904da0f7c6338c7706b209dc5c18e690ab60caa13bc1c32c6a27245d2844f11a621e4a49426d8006096c134d7fd1705096e44c842b08ae17f400183632c6a282c19589cd0c32156c98b81c3089e4d5c2e08c8c845f000c1158421190108ae0d5800305320d6463b41ff800632ca02ed2d318d100ce21681ab00062aec55c8ecd0dca1174304887b10fa196c32f866103fa07fc4e489cb139a06cc5e9971711ae27c498b970919421f443e981d302060174019924d1386286c6478491192d060e98489231cd504a62ce87ab0561036e227949281271d84660407783560a62004c8f711fa23c400480771bd237ac6448093006a3394104803519ca07d432886970d5222345878b0d0b861a6c0dd83ef00da061c0d0819d07760e9453a82151bbe367c4b0896b0bba2f4c5d28a85138e1cd445c850711a216643cf854f0fa25c1a049cde919121a5c6f5888d0126374c1158d670f5e03bc0c5958f150627e406d898f178a0a6c1f0852703060ad46ed40db99125ac4672409b8c92178c6e98c25191237a45878b0d1b3e07ec117898f178a03a4ad18129148625946ed885b25d62c440c3848d0386036c04d8dcd03060ce204dc49f013508be22c8c888457374c6128c891bd622346ef81c9831e07246b342099ba622340fa8149ad32359a049cc251bd62c3c58685c3019e035c1778dcd01e6263c5e2807f084a024c0a48dda81e7170c1778c89161e092c0798458819f1a6c2e18c891bd61aa46f4888d0d5a377c0ca8ce5084a48246b38c89111a1aa40ca8ce5040e190434b818f0a5a216c5878b0d178a039c108896512ce25ac4c88949150a071445c848d0f3e490c2a9854f1bb619d4067957103864bfc1c7810304565f9439987691b9906560c7869703ea08544b2896b13222a1493280728197032c6b3415992ca25ac4c880728197149c0c582f080f3478c9a883e080ef01dc01a80770ca2000c62c8079170601f612287a480f323c40018cb5085a01dc47b88fd00eb000c6598c77084a58744e48ba503760fbc1c7844300e901de00188f711e232d400488fd17f201e42e7801118b208fca0d4011800632cc44681ab085a2ad45588c77084a0ff41c792d30886319c1ef835100221b940d991c7006601dc0fe81ff04d901e600188f7196623c465a88fd00f20cdc47e800311ee32cc4788cb500f22e0c5fc86cd00fa325406585f51919032e0018b830196492c64f40cb8006325465980c5911a03e463b407d8d8a1b2c36688fd000623dc65988f1196a01e45fc8b8300121ab403e8c8d00fe05243338c9e80fb000c5fc800303862acc55b8c77084a0d5c103838f25fe4b4c0928c6707be01f472d8f89075e0ec4544822b0ed20d1a03cc00317f22e0c62c824b085a01e464a80c5191a01fc2cb82dd1ec216dc64f40c58006172432786d10cd23a3c64f858527ee448c2218c8080f3170cb1893910c423234202807f193e162c7b0400991fa20ec41f800900f2032c2828c2506f20bbc6ef8103069e2f1464480c501ce359a065c07911fa23c447b8009107e20ec19486cb019601b41f783a5064a0f42065c1591bd237ac4468c2519122f146f48103069e359c07380c51bbe06544a2814500fa0dcc69240c5831e08444b28967132225240e28145091a01fc27f8dcc80f3002441f883711e223f447b8003196a01e41bc8b82806b08ec01a4079800632cc4468103069e0c94194831f06e6319c2128c7700f23164097930b040e327c5fc80f90a72325406e85e71d3d01e6001842d08be27242198bd32e122fe201ac6511ada0ebca6b400986e60022013c2c1037d00460d5842d08be273498b97ef1d99002603c88f711fa23c44168837107620fc0088379006a1b2c36280270006002406289c3170632342cb8c94818b000c5c18c8d0b16327a013c03506f21ab492685030c6a13fc21292872f661094001824b2d6a009c0658cb518ee31642168443162d00d601a800300123d9c7a48561193d00d601a857880f323f4008883f001220b41bc80790306507c0628bc483072f146e685971ba503166e6858b1bb501e647e88f7084a004441f8009105a20dc41d83790d5a493427f864f0a064a1c31a80c50d8a01e4b5a82091d3a092a03cc503098a130c27f8d67001215cc01380cb030608bc6428b79155e161403c8c82845f0eac0738555093a2a5496c41839e7a3d141838f3e8197140c313826305f20bec20c8417068e5662013c503098613fc2b980fd004e01e624d822f00f20d1a062cd67272203f479d83ab190a2de42c28c82806b15dc31086690da1004641f883b002200d41bc80c5019505060a0807d010230a20a0cbd101062daa062d28709fe000c64680811705017e646808317f100d6008883f107620dc0628379019604ec01a805e8277000c63b4035800600d409d8b82818b004406280cb8006319a062c011000620fc41d882d11fa23dc15f82b706f2050426b80c513124624829831b0276032c5bd414191fa0de415b82bf107e23dc8c18141056e42da062c8fd06f20adc15f82ab002220fc41688f709ae03140c1904b028240c20c1c13b17a1031692680c5208a412c18d80cb8196050621292ff07de092a065c64f0da20f0421240c5800604ec2b08b7c802320fc41d88fd0022) (ReplayFast.packedGroup 6 0x317a0d4c7cb098e0eec25f4159ab7234da07ac651078d01560d581f5256900de02a8069001203d46f48c8911da10846f58d9f02b206a420f842f199e00da0d4c07d1849056603480f500aa37a44768deb0842367c44c8c8903f61aa46b388c7118a00242fe8bc501ce04040d48ce502b21b3416481299b9a07946e980fd0251079606b810b0d2204f20accc89178a359c07385fd06b607941d796a50216063c0ac907b0912069c18f831d046507966448bc51ace039c7ae8fd300fe03f49c88dcc835310bc0f28037806e041e083810a8203359c07384211b3e07ec1ae8c25116a4fe44b0810b0d22085a07ac055001211a4211841d08ea11bc47a8cb31c96370472780f517d6034400d81011892333cbf48d06823b1714bac4101801e392cb1080351c321f2c68387ab1e2503d669d800e80ab002408081a9023a11a420e847508e611bc47a80550e2e0344b1085c5263605e400d817701ea1a3c081825705b22acc65a8c8118ee0464b718c5914f206ac100842f044d0b6634780dd03ca063c31782b190d23424666821927060b1a12bcbf9154a312c60b8119034b13841c28f1480ab0154080811d08ea4e4423781a9115e0024b9c8257222e1b1c3d28b6b06b6305a096cc7706b62e0a02ac1a9023a11cc237810108ea4e4409688f5083a11a434d88af00125ce45268f5d04ae445c36385ab003a015409f81a517da10bc5db41a586b60ac209fcce700fe2e4202acf5d038e0504b888f772b7201540538d3680ab3d740e381412e22107400d818f20fe0edc0d2969b05d20b8402a8fd30e8e1dc4249813f1759095e40a8817223653dc88c412d98ee32345c1835b26a904760d48101115e01a4004839712020b64b108c2505ee373432385c5161a2c3c34d86ad2ffa33940d583c30216178c324802f014e1e0c4538447016e04740968ddb1a4a162412b42f7ac4230942e2869b2ed2035c67283c302150b664578009120201a416c82f718490b660348bc5035204040e383f3049633949c88dcd05b2168c03f85ab1ec10fce45780091202094c3c143c383561aac0ca818f274a4acc9dd439780d232220d4c1010d3601a40048cad1bca2d1c5a58469083a11d4239846f11ea36fc6de8d8d2722393470186a903522fa406896210b8a006c6228179032a03d408c8d028353002407385811a0600d49af8c4482b3063ca3093a4827b05649cf4101915e0024080813d035211a420e847508de23d43e594291c3636946b8842f0f5247b21b8cc4b085e30720d4c101027a01a46e98c89035230946e9893700fa2f120d4c1f500d200246b380ef02860794085413d820222bc03480091bca3854234841d08de23d46de87cb1b1a393421787af23d904060348009020204f41ae841d08ea11bc0d480d1003656042ee830300fa3002181c0351cd22fe46168c1d12ae30d20d4c8af0f9606a41b8803503ce2e44675818706050dc65b58c2d0b3a3c721aecce5006a309209ec101115e00240e3813d06ba11a420e847508e623d406887cb003656041b8818f2fd2342466684ef0a150dc6bf48c5886bb01a467292090f0504f64578069001205ec23a847308de1f2c07e81a906ba2f5c6b887a902790d763d3934d1e1647448088bad076e0fca0d4c7cb1706325429e859d1d7905ee6e98c89126e2f12080c0091a065ff40048069195a379470a8be908ea11bcb3b406d86b22fca034c06d02f60dc408088af08ae002448080032c422fe45598ab700d2229c63b83590f520f0c9699291193e319c3e88865139627344e789c513ce297419787611036216c646874f072e06a20bdc003192a0d7462c837100da0404457845700122404001807d17f2150464094b307864b4c3e88c77193e3b5c0bd8c6680fb194403e43c1abfe319a036c06d020222bc22b800912020d741e085fb000631645c184e708ae4eaca59974706361f449c88c8d0b460b2403f85ab0116327a1e0c35d00da04044578457001224041b8839d80062e0c6408c5906c608042148cbd2bf2040cbd38c9e86e300242fd435d820222bc22b80091202094c0348100868f0f540f9965c866f522c1c983b107a901b608088af08ae002403689008653325472e8c8085f32e0c63b8c9507c2327a036c88705f20c6c328806c8637000c5fc42f985f222bc0018457038e092c29e87cb01fa04ec183c5d31fb90bee0018c5885f3094c03442f78ca20bc6443806d837601b422882ef875e20aa110c7a906b25b14110865b23990abe3d389c50b7a0aba16eccf1094e508a15fc3af074a4c4215bc68f2dc50ad64468363085a06ac11096350cb6576a158c07f00010abe4f889c526510aae6d182731b610a763ec8591054508be0018cb4820308bc01a810083ff02bc64f4183a4fa3202080c003053a31640ff800f11da231c11786510006115c00481012c4209149ea8c950da217f465a8c8d0f5616e41ac8183193d04060ff88ed000632d40ff800f118a08bc3288003001210b42fd83591706059c759845f193e273c52e84430202449c98187ab192904063e888c7118a1b3440584f7192a0404287854f055e270a14ec1ff11da231c11780030012316432880030bf60a74b10824527aa32543688c81196a32342dc8371193d0a760018cb5000632040d88b8284db36ac6d293091b4508be001845700122fe40ff88ed0bfa))))) (q (q (q (ReplayFast.packedGroup 6 0x35ea01bcbe10b1200da030c0b90d5a178c324802f014e02cc03287451de60ee41db92ea809f080446540378386549a01acb91116a2eda004c069009e32240278035006e0024234847508e623d447d80d10036043c5fc841d00d614f43e58f09082a05e42e581812fd20182035c71700d501863e58cb3063a31dc64695831929013e01a803700d20024027810700c208fc05b88ed010633946b384211bd6367c6e9829f2979020e672842107ba046408596a501ae061c1db81ab1bd6367c6e688b50c8e2564b648083039d04666f58ccf1b3d02de01a8061047e1b1436586cd020e013c01b80690012046408e8de9016e33940fa8d67076a05dc08581431ba505de320818f27b617f46e9896701de5a6404389f514ae3b146e6848d0b064c746ed40b79bd233941ee8177021600bc45380b7095d05de0d581f50d561a5c1ee85dd0c82063c02d82c3032a085421385fd116225844b28bd3262e2644a3681cf038a040c2468177142a21e4a8387d1071e4e3c27e926d1b9a376c26a84d3097905de24684b5099e13f46e6411d809e109208cc04f00122402030c107009e00d401b8069001201844768119241237a46b3811d0f960ed47848d67038e33946e981f501de050c0b8c4151fb904761ee81e5263504660278035020e0184476842480c301a400489010842359c08c97fd1b3e33946f58dd3116a018208cd66b02165ff46cf8ce5199e37aa083c04f006a00dc034810707ba07bc6124107848a309207ac107042d013e01a84752fd2013c0e388f5083a00d4068801b11f611cc23a8469006e00241e3871700d603d4727800f0f96071c1ee8e1909de1eac78483a5082a0f440b88331106103d638b806b0f96063c0e380f5020234246e183271c361aac23541018f960bf4277818a81eb071c26685cb000205e43d484151e1101ae1ee806a80fb063c348832705621aac0ca404f806a23d400488fb08e611d4234803707ba013c07a8c4501ea034400d86910bba107403e8303189101f607a87172636047408c82571555013e20e803501a2006c004804f00fa0f1a027c00911f623d401b83dd006a11a423a847302021f2c068801b00fa0aa4266864f0b9600040bc8177078a1054a39804f00a213f431a8633271e0f641d38331067e3b2c74d82ff0be24764407920c855331246258c29182e0f141638a8313f230b4077853083171a442858e0710d2021c70d41018e2e01ae2e2931b02f205dc31286232e763c541ec839100d61c8a01ac069006a0404644412986722592080c101006a01a4004818b02522f120c5c42104a62402094c18b006a01a409481a791da37a2094c101043a00d403480091202231446381a70d9a04a2083c2110d22041a094cd670bfa0d746cf8deb059207ec44c86a9025107fe17a9650834f359c2fe8deb1ce2040c09788211bb5062e01a8009115e240408082530315043e1ee81ee820301a401a8c89006a01a45e28101034e00d403480091bd2339447684211bd6367c6b38ccf116a039c0858961021d069e01a8069178a00d40348ce5020200d4034800903ea06ac0c58d6702e625845e9946d2a5a040c45785fd1202376c3aa817a831722bc01a8424820300d4034818b178a01a40048de911da04020c5c0350316092c36588af00120bc4480418b806a01a4004818b11da2f14080c1011bd5062e01a80691bd200d401b83dd00d2002434b8c250bfa33945e28937034e374a07ac65129ad00d647d818b1966002423a847311ea03d40c58cad006a2fe420e8b83196a32040968c770f5206a419496e3065e4e44347885b191a006c25f807f1f1d06a65408a5d053a07fa0c5c41d01ea00d447d88f508e611d42348037001202bc0d48697031636545f68dc31c9a5b8c9c18d7c8353003c7258beb01e20d6c7ac8fcf00fe03f49c88e04831710741ee8697064e0b3432481a9055236346de8be901ce35f44b5818b150a385445c80a700460012154c3dd07862a7c54d8bad0f520aa478443c380621a5c20e8213088e0f0c6b044478c9207ec4ec8aef1ae2029c29542cd8d2e1aa420e80352b72006c1668d8d1b7a2fa40fd8d7d12d65a645428e1511721a6c23280052d361262166c18f0d2e1904296885b0bba1aa420e82cd175a2edc27482c703f61a6c53c8a83138e25a450885070432071406e848d1ce21544081812f0afa532c5f042cd883a1d4c0008d6100fe3d3c1db82cc815f31145b58c4b182e31241638a8114ba0a740578c3481eb23ec47a84690012107407a826b801e392c6e08beb1a0e132472740f5801203d420e846904d510ce0fd8a4a87871ea41ad8c0e84d723d41e18cad063a04b413543c391ea0f0c72683f39b7a0d7c68143c3864e0f0c1f9835f1b2a0e5c5f643f39ac20e5c5db43c397220e5c66640f588ea002400d83c3083a03d41e3c8f5195a39346de8c45199e340a1e1c41d003623ec47a847501ea0eee17b8c49196637046838ccf1c9d0bde347832705fa1ea417b88b914f20dc41cb8cb5190222d462c439790d227621b8cb8317da2e446678bb6863b32d461c8c8085fb31dc6668d951ac2305c0c78a7485ef2fe42688c4a8107020c69242e9a5020bf42ab86ef29dd0a9e0848619054d0b861b88c0083df1944a8241a783ea19440f381ef2606061c0d385591bb50b6643f87ea844f32446be41e58c4a) (q (ReplayFast.packedGroup 6 0x329a02ec0371912025402e8037034e200c01b800900e224045e284211b3e359c0fd835b01ce03d44b38949029a05142d185910b3a040c6e68ddb249e374a02ec037021e00cc02e825319c9025601b841f006702540018033031604dc0d5800900e205b463b87a925a6319c1ef8865139627344e29317065e074c0e6885b0c82061c9758ca680bb200c0ae4033900600dc0ae8095026e000c0b68421196e00cc1ef805c82db04dc04a8003045632020aec8af120104de04a800301062fe204ac083006e0024038809511da32246128deb03ea06ac210811d1b3e0b0477088b52d4a18244ac9394812b00dc6448037020e359c10e80831006002403886ad03ea02a445381a7184a2c3c58687a9035604dc08e82c10bc605b434c814313ca374c2e280d7005e59ac1f48dcd02ba376c3238095096e1624b0b416d8d2e13e209bc037034e1a5c0418d6704962f140bd9619272252cc4b38dcd0fa229742d182a2823b19049ed818f04fd041e01b8424815300dc470408981ce214a041c11d0ca200240b88003010602a40559621048a062c40180370012240463386ed191a325446288c70eb21b44007816d1add020e08e81710006062c0c18137036e08ec3288803006e00240388901196a2acc55b8b83194e231446384210da232040078b67113210ac0448c95035a1eac1c1808281131b442be880326064e442ad8c9f191a235404484b70c7e2a344f184db14021234083418b91da32ca0c1c171006e000c4018901196a31645c1817988420d8c0c14171823a200c01b8009034e05e42f58c8902e202a4055962128ee200c4808d250dda37346e988c50bfe1d6424787ab241505c6401811d006e32240b88181961e2c3424b4171806e05e43488171084237a20bcc1a7120205de9fc8dde82e300dc0d38deb178a367c67282271acd04b65dd817319bd0196122962101561a640ef8064823b043c4578803006e588a087c0370f05041e974856481ab2ecc0018b7680c32e2c0018b70806f00dc47e8061195901f62178fd480c3107401b88fd11f623d42348e4b1b7a3634193869703f60184068801b0bba01f470a958f14f22a0c18a89691c56579c73481871a020f1a03ec0d1003623f4b10862f078d018601b841d11fa36f40fd88fb1c961a5c47a8327168e2d2c6c68e4d08de11cc23a846900122fa407385811a0613d46be969912d63854542869b27225c4c00f80610f3e00140ea82e9093100de47a807d196a01f420e803701a2006c47a88fb01a904060c781712111035672783271b86365496f81fb0f522a0c4b489f901aa386c07795e70a62063c703856d18950356b1093db189501f620e803711ea23ec03e80ad81a2006c2ee8cb3064e320463b868f2dc629e45d2882918b20c74746886711aa141c64f87d1149d01f620e803701a2006c47a88fd11f611bc239847508d2002403e80ad001e1f2c70c80d5105202ba06ac0a90156354437680d51c0902b647e88fb001211a423a846f11ea00dc20e807d0f96034400d869108e6041cbf482fd02021ea427780ad0a16063c1708efb18190406154818f0201041e47e88fb001211a423a846f11ea00dc20e807d0f96034400d84730152027405584ad2fd21bb44468869020e043c08e842f199a129c3bd87a9241504766d296991ac1043e376810f0f5247ec8ff881723a9043e37692772249041e348857d0b72041c3d482c714f22a0c4fd89f904da22d416e8cea820f00046bd97791ae101f6068801b0d361714b10931b0c5e01f4057cdc11892333c683407d911a1a4435485dd10d20bf41638a791506271c5088507034a0714aa1807c80d72e0c6408c8d18b20c742ad8c9f04020a9c9ad4069970631642ad8c9f05460424a658a58806f23d401b8cb5006e23f447d88f500d6003c5f780690f9603f41e58e1c80d301ac00788f511f600dc5f780e706b611cc23a8009272201a400f81d51f9d01a634d806b001e23d447d803717de039c1ad88fd08e611d400486510da201a4ae9406b806e107447e88fb11ea11d403587cb01fa02bc3d4878f1fb902be6b18bb114ce35d2035c037083a23f447a846f08e611d42348009272201ac030801b1b2a2fb46258327031e1d4a035c4dd1b2a2fb41938396806f23ec0358037196501ae01b88fd11f611cc057846908ea11cc23788f511f623f420e803700d600249c88061003631dc05bc88d0d1e1ea445c82f703522e0a035c06b015f1f2c29a8c77010703f409685d3201901ae32884dd260631dc3d4812d17060c743b68c9e806f23f447d847308ea00dc3e580fd00d6003c27d95d317b24de47ee406b806e23f447d847500d61ea407e87cb060d01ae01b841d1ac22eb45338d7080cb194434c81a114c610c201bc41d11fa23ec47a846f08e611d423480092722019405c801f00c23ddc0ea801b006e003c035808315422db40c78159057e070c10180490a661dc44ea408386b6039c7e7406b8776006a01bc01b11fa23ec47a83bb111a4e4434d86a9015e063c03582c70ea629e45418bd1142200dc0e285ab0a1e5502035c18f1ac207ec232938080cb11d420e88fd11f623d4237847308d21374032826a80d30e6c0f082d080cb11d4328930308e611bc47a846911fa137420e803590d201941638a79006a0b1c5408a5d150625a40b9829d19e101966668bad05be) (ReplayFast.packedGroup 6 0x2401a8e2f1c5a2f84446808324de086c2e182411c5633c40fa89d906be558a041c069006a2f8400492451bee01fc00f869b0036063c03a8cf1048255dc3698625264a020a03ac1f50356047201ac069003e0024922807524de086c2e18241006a2fb45f58b9106be10745db40358012086c120809d083a21a401a8d091b2a05cc1b68f00806b00d41f9409d9c0a341c7258e4f03ea06ac0cc407580d2007c34d800900361a4403a8bed17d6027412095770daa1b4c5f4857d0c4a4c94a938bb714f25b8c5d6409d803610741b8407580d2007c00d8009248a01ac00d818f0012107403a8083a11e5824a418f6b00fe38147018001064e1d4a03ac4570482074443493db12c225ac5e98a851e02340c03a8d0680d7002492292c906d20904311862508ce115c20e886903a24f6c073896112ce2f4c4a48f0119ce162c9f19493197d01a65fc801f001249146468b83193e191c03f86a70b1612dc0348d2b18b206ac084856913fe061c4f384db091a0d0400d85dd0bde17c430d842310f2107465994cf190231dc4a18a79112611340a3830f117501a65c18009248a327c00f8083084632b465a8b83191a327c2c58009196601ac00d821b048201a463b406b996a32cc4468cad083a01ac63b8241016d020e0049245191a12dc2c592c90b8609042388c59035604240bf874f108e10743e8831d19020804acb403d805e044200fc69b0012020c00f85ab1caa1b543fd86210451007e00f8003184a007c0018bc5003e00f40418003001249146e6807f1bca168c054807f0b461a440018421013a367a054c0272d4a359c0c3835b07ad02766b3808b86b6022200fcc8917f2002400f803d010649145c180090a5e15f41258c8d0bfa327c62c807f06c6059c045844b1969007e01e8083003e1084041401f9902007ca638cb4803f226400f403d81061a6c00485170f82170cabb86210ff600f414385ad24da014409380f6807b002404185c30a2e192434d9245007a009c644809d184a1f040c780a9142625ac9ed821103f603746cc8d9b0aa612345d984b700fe162c19140a98f8207143ba848d1121027601387c11142359c9d6885b184a063c3ba8a1312d60fea01ec0092aee020c2e187fb0a2e18943119245000632345c18bf9193e162c210803d07be036c633403d80062e0c5fc8009248a3234041807f0012145c32485c30f8222bc34d9245001e12c41ab803d0ee6153c06e848d029a2af44a3403d8cf6144c01e8f9503aa0b62041c009010602a404e8009248a02e4125821b004e3094644818f178a37346ed856919c902e604180b3801202c2054c7ff079102760418009013a02a42fe839d01630b6c49f833f0a2102a6041800926fd027604180092b164cdc05d824a81071a6c00480a9010637ac04e8083001249146f4888d19122f146f28dcd1bb6168c3ec8af31acd027621280090b8649bcabb824b266e007434d92450139020e34d8009010602a62d58e550daa1884114824a8107020c0018cb3045e2234054801f800617f46408b830ab610ac00f40a98012491400180a901620c6c7b58c8d00fe2e0a058c0a90012491400180830d361ab41258207191a2e0c5fc855b00fe070c1c78faf1cce0f8c93440a98012491496980b88107002499b8621080a020c00485c3000649145fc8003191a2e0c0aa8c9e813b081c312862325fe1114b57838f1e2a0f6c1d8833103e2106c33d83e3064a1ee4138408380124cdc31195770496491421280b907da067a03accdb056e33e201bc899081500ce5b48c2b07c230ca00fc36306550026019808311e223dc00f8003001201c46598cb5111a00dc5fc809d241201d462c409d8106007c001803717f223dc65988f1196a00cc0048071013a316452386c50d9a31dc0018bf9111a01c45c1809d18b24bfc0318a471c124b4c64f80b918ce02c472b80f907be128464a8ed5194e52444e5868f00f50276001888d00eb10b401083df00cb4b4c6334037803e000c04180330012194401b85cf048a1b443358ab7013a2acc0488d65029500de04188f1003e000c65a803311ee00dc5c1930b00bb31642168074806700dc082808280433d04054401f806e00cc00f85fd11ee37a200fc037191200dc019805d0d2e01940798c25010637ac446801f1ba60084160898f178a03a40654021911a00dc0e4401f806e00cc02e8083161e2c340798c2500ca22bc004869b019e19244c792b101ae007c059943f00420b8c08740f3806e0604032c037191200dc019805d115e002403880f3001200dc01980f50d2e01746128ce51bd619441f781bb0156588412280650d5607d444681eb1b9a374c6ef81870c7e123c2ee93f11412284c4c889c712d629fc10c85230a7d03d601b803300ba22bc004807101ea03ce0e3808319ca37ac0fa81ab111a047416080f30292374a07ac0370066017434b88af0012020c6128ce5178a37ac32883ef03ea2234087838f1ace05cc1de969912c225ac42d8dd317a62e9454284850b861a6c3f688b903b64e6c21392d3178e1e7c1df938f2922015c56e95ea810700dc01985fc80bb23c42fe40338106017400180332ffa3162054c45d08f6282a041c05d000600cc0418803015223b42108bf918b22e0c65a8c8104b610ac44c83df04ee319a054c05d000600cc0548c5904a6041a04acc8d01ae))) (q (ReplayFast.packedGroup 6 0x2403e8077826631dc2e980fd192a006c01f92db00ee323203ec06b002e32540178c770f5e04cc2e980fd083a320465a888d2b0222bc004824108ce316418e82011196405464f87cb0fe616dcaa890130b2e3232035c02f00ba01ac6a08e4f002e350470c80e9048e04cc20e8dc101fa0204683843700f9020600485de80d700bc02e801b002e0af42ee802f002e0024211841d1892393c70c80af1b82003c4518241113207ec39789611c0a0c542dd8e2c80bb108c659403f8f9614f4814402f8266005c004802f0ca200fc6e98c8901d201749f7878b19ca01040fa8ddb2b460aec2d889670bfa37344fa81770a621eac6b3405d9912374c0998de900ba49bc10d823b19ca01046ed85b7010101766f58de9111a1aa46448dd30d2a04cc6ef85dd00ba339402081f51bb6568c4b08967138e2524283806b010305ec2fe406b9bbe374c32885b71d1e49746e6810311be0a0cae7405d9bd2322434a8495045a040c02e82130bf901762e485b71b9a376c24780c1247e5f1201fc02f0ca2002409980170d5a000c65a8c9500ba1a749f7878b18b200fc653806b0bfa06c40b38c81193e22842d881650bf231dc46485d307a501ae004802f000632d402e803f194e4fbc62c842d0ca21e2c2be8017192a2acc9de946f191a327c9c281092e1628144a189772a8a19bc633806b190100fe004800327de316421686510f1615f400b8c95007e05e42fe403f98b2194409993bd0576323464f81092e1600fc5048071010239843c28c6680bb002401780170006325465a803500ba49bc10d857d04763164216808b0bfa0d8c15789a0811717242db8c8d193e12dc9c293c714021864546945a80bb000c02e8009006a005c0018c95045a022c2fe827d0531022e004823b092a329c00b8c950b923234152959a80d70fd414583731142118c2218bcf07320d12017c06b1bd600bc6cf8899184a005c6e98133001232240fd95a312c225944b3896b1322252404e8dcd0e5e009c04580171bd637a40bd809b1bc9027664486950d52309404e802724de15f42e485b1069617f204ec0e90d2a17740e28663062a123428e8ddb0eae3bc498e408b801249bc2be8133002e359c1d596a510e6061c5888211091a04a203bc07f091e3d1ca3b901a80d7000c0178c8117f2005c0048003196a10ac09980fd18ee0d5c2e98077202e113c62c402f805e005c00484211bd637a44468dd3191230946b3803d8f5e03a4ac7829b150615f44b4926f0422063c013402f807a000c00b802f17f2325465a8c9f00d61e9c15a8e0918b101ae0178003100604cc00b80090842325c29e80fd001e1f2c949402f807a000c2fe8c9f084200d400180090b6e005c64a813301fa31dc01783570ba61ebc2cb900f205232344129550807b108401e4069979e2b6a01ec003002e325465a80c5006900be0178003026603f481180eb18ed00be0018c94802f00bc001869b0012005c1699781178a002400b86511caa0b4c01780031bb600bc01e80030d36002400b86510d9e15f41698069073e359a01ec02f00061a6c004801713a60b4c672402f8012005c1698c890012005c34d97811706002400b86511caa327c01e802f00d23ad464040698012005c328933705a617f201ec00926fe002400b82d31912002400b869b2f022e0c0178009002e194472a933705a6327c2fe8167196900be00480170d36274c62c40178012005cad28249005e0c4c5fc402f8012005c2e2926f007a01ac004873b0c46569411f82490842241403480030d22063c6728119005e29ba034c73b0c4a188cad2823f049232246408c59255e10a45e98977139201a465a940f0bfa0d6422d83dd07be0f02034ca912b4a1cec55992450492322455b86210b8a49bc34d942d193e21dc2fe87c106f25aac13887410a860a3a01ec009002e569412485c524de00f40358069084901ae1608ca680d3002439d8623122a002439d95a5047e09240348c8919ca016c02a842707ba2e32034c0092b4a08fc124800318ee316465a81ab085a004611085fd06f2004201ec009002e5694124803586f632ca017c4271d49007e8cb83052381006621584ec802f002400f802f1caa188ca9c80091caa1884936869b0b561b5421182410c3a49bc28783c9248a107401a8017003208343f987f91ad622b479684b30f9d00d60a894ec805f007c004924500d200bc61a8c2916d600f44778d2b1802162c0048c49182e00d40b9403d807a108c624403d9896223434b8009248a30a42c5841d182e00f4abb8193188900f660e82411afa300417086e70212513201ac99f12c100be034801d003e002492280351a5600bc5c8806b0012086c2338a9b007901ae54d801b00aa016c03a83dd084e01c40a0971102220dbc13c9650805f007c01a806900d60024695821b0846119c04e869724de170c2be801d248a10740178869011602a47808b1f022102a634b896f17a61b9cb0c91611ac1022e681813f19b6022c666409d803a491404e8b4d030e0d04251811080d7007c01a8d2b00d2006c0c78009248a107443493db12ca4c5c0358df719e206ac176406b883a21a49ed896117a61a44004924500d63c046738d03027e336c666858b011502767028e2d0ad2341a01ac01f084600d2041c0e71f82151420484891e9e17cc0a0971106de12e201ac069003e) (q (ReplayFast.packedGroup 6 0x133401e804300d211c40e886c301de597c1e28967203e01ac4fa8033188d01ae793858316c901a63e5800101de0f147ee40438f96000c94a81d1008303bc035403d8c9e133401b81f5002e003c07e801b016e0044004805b00aa063c03a93db084e0f74038896112ca26440e2848d007a238c47286290c66221427e850100821b0c23f800105aa0c843924041801e107401b800300121ab494a95f108e2074441880ef076e010201ec03703ea1aac007801b0bba005c15e80091116271c28f8521205100ee00780370036005c15e80111a5600246758c2d00b6063c03e84270206517400780111e2219ac00b8037016e34ac70a8ceb0006002401e85d517961b5401d81d0807b000c32792950d9e07442be803b97ae0e7c705400f816e00dc0018011002e002404388af0d3a226c210800f1ba6367c01d81fb2f025e0c61280691b9a00f4085403b810e22bc0078421002202dc01b8003002e00246f28dd3178a00ec6cf87ab0b3a33940fd89e10a1202cc6ed403b8006374c027803a8083343c7e1403f983a30d46248c2911261ebc2bf84f28077000c1b28bc4806f02a40088017001200dc10e803f04360104457869d084609640fc92950daa003c07187d10afa55f42dc8cad0f56323464f8ca7091e1a3401d40418086002401f8041043600dc054801100ee107400d808b015a0fc405e40ad8d1a17742a58cac8117017403bc03f008632cc2fe80a90f4e005c00483e68087002401f80410022173ca084041802e010c004803f0081010e01f8011008632245018017015200dc00884c1007e0024021821b037e3224659808b00ee2fe2045c68d01162df2021c011098200dc0548043015e32ca01fc0b9007e0924043c0ad084900fe043803f00220024286408781760044004804f8ffe47d201fc0a9002e02dc23880870d2614f43e580fd08ce091c20e8037043a002402780c10d32139401891eb181e00fc9018c1518fa100c2008b7518e2232c5f940c18d26115c00d81d10bba3c9c5be84e316ed013e3498bf718fe2e04449804e810f2e140438cae817700dc05480ad19663224057cc8117064fdc64f40a587de06ec0ce80a503d9010e7d58010806f00dc62c8043002100de01b80af01734ff400840b388aa1ffca2340698c9221cc03440af815a02a40088017001202cc0578c5116e203f462780eb007e130403c8c54816f509400840b398b602be0598010815b00249bf80108087002402140a9802e325204ec1f50521022e28485dd083a2ddc5ba8e8d0acd021e07e87cb1e4e003a027cc57193a013c63f407d83ea0e2a026c893009901ae1e29028809b07ec4e340418f9614f48a8402f81d60e82008c04100220924004837507d60a02008c041084600bc5f5802f17da223400b8bd70082004420e8bb710d62eb2020c011000600bc00b8009178a374c6f580410d3a5e0c6e6804d1bbe49bc10d85cf0b7208fc2fe8ddb19ca4c240fa89fd0dce597c6b3404d80065e0c6e69781184a374c0c7807d010e56d424540418022000c6f580171ba600bc5e280091bd201046ef926f0b96173c2dc806a808300440018009005e2f1400b8dd31bd637a40268041184901f60c78003090601f2043c003047e01f604381f519c901360018245009a0b3cad5806b8bfa376cbbc8dcc808300440018deb002e00bc5e280090412339473497870906122a01ec48f031e34f40e2403b896e308201bc23f18b10046017801700120044211841d00ba2e0c64a8c8118ee0dfc06886930f5e3234653848f006e316410080d1194e1774349832718ee320465a80ad23c632b453c9247062a19a44868c9e806f32d47348c9f0afe12dc61084830ab500460178b83196a00dc62c803b006a2234644842d002e32540048c77290229e45d288d500222fe402682cf0ab50046644842d006a223463b948114f22e94a2d8619002100ee01b8421190200bc5c180090d3a5e045fc8cb518b2322466383850dc208ac77083dd07be17f443c8c6727d2189401d403784d200be01b802f001201ac10d8467084611c4120926f0d3231ac22b8133002e1074272886901fa01f419380a9010200f402086970426050c6c685b71af500f6600803d1999020670d8c2d19d652f46d2407d8d3219246838e4f01e23704007842f1022309c394953e806f00bc004806b0436090462c8cb518d62fe423384710d3204cc00b841d09ca320418e80fd18ee022c100881112de0bac4de803680d701f405780e9005e0274123801b0266005c00483f901fa02dc16b806b2ab20002035c02f013a0fe400b8247016e0b5c099807d01fa01ac20e8327015e194400d9581115e1ebc040886901720d3407640b981d21774ad18fd712c2123c18a8df6816f005c03e802f015e0274123806b115e133496d80010f960642057c02f013a01f403580171c3604cc00b841d1b4a35c42e980810b0233aa04ec02f00fa005c0998009083a03f404e80e91fc601ac017807d0012005c20e809d08ae0744193824110d25a6204ec13301fa006c70d8c2d1b4a35c466785d319d609047f1407d802e01acac0802f00fa006c65a85dd111a091c00486510dae005c64a8133083a320407e8c770ba6020462c8201013a16dc64f82f9062a27ca04ec8af007d026e8478a3522ad01f603e8bf881170904a5e8c5880fb00bc00b806b115e) (ReplayFast.packedGroup 6 0x1f400e80370c8a07d47258b4d1c5a044429d858d1c324e5c51386e7143e01dc00d4055887e107403b931100b60e4c3d84017801201547778016809f006c01fc7f1087e290403540178d2e1074358803f08d211d42398a0d144e1b9c4e2892f002e36f46d287a925be0cbc330888b2776216c50f8217030e006c2f1869f25f600ec31188e92be249fcc004017941a289c49789c50dce11bc239847508d21a5c0fd8893002e55cc9c0943b143e22e470a8075030e216c1a1801a807f191434b841d087e01f400e804f1b5636f457f858d0f52044435c87e3144e1984373892f143e085401f8da4809f013c1f58928809f005c21f807d08da08f468181fb003a10fc3228b47009e38ac088801b0a7601dc70a407d8246517203bc8750d3e00ec25183a51e2a4b9a027c1fb0d4a1a5c2ee818f27b601f44b086e7009a289c9a1804f0abe38aa03ac0dd0f3e0c3c09c83a321d901ae47987f12aa610fcaa481110cd6180202aceef083a000402a851b01de1ebc3e5806b1b6e10740008c0f069e0d5468983f7087e01d423a8fdd00b64c44afa83a31a6101d657c8afb22a240a4088827909e101ae06c8055883a000402a8db880b7221c1458def286d015600480011c220004722889303f6107402a92df14f22a0c5e9896913d24e049ed8187003609cc2f1869f1c0211cc23a846900025c3471487611a96016cbf48cfe80b71ac4a36810300d501560008e45112607ec96f8a8312d255cc9ed801b00aa016a034c43f125201a41d7803a80d750dc8da88db2be1016e1ba892921fe0eb418590c080ab035c449800108da11c4233805525be2a0c4b49381030e00ec02d8069ae1a0074088405b84c2097c37e8f7703822b4202ac00116722cec34f846d08ce04442518875005f4b9c3018011874a3c52004c41d0012146c07e80111b26305c01780550c8a2eb4479845701d20ffc3cb8fe3030e2b8456f8467260a074202ac02f11e61a540008ba91aba03a40fd88932ae63a0c4b0831500aa35da017c001005e19145068a27138a016c5d58e5d1745016e34a82130f2e357a017cba91aba299c6c4401180121a5420e800101de016c60e8c4118922dac3cb81fb11261a942cd87af00221814321965f09e630a44b0802f1869016e004841d0002016c0348beb1c8e07746e040698d2a146c000806917ce2a6c54f8bb70c8a07ec451853b0dce2f8451393430b260ddc28a406981de0004034859b2442289c37389f12b46197c2bd406991e636e4451896713ea0f8402a8e2880b7002420e800100b62fac7258e471b821674498405b80121074000801117d22f9c5db86451475004600487af0a361f2c07e8011269901563f7959480871efc2df81d909361da41be4041944e1b9c10a8a1f007f061c00d803b8d3e5912017c04d0a0e2922004ceef001200bc6c98d8d182e2eb434b841d000200cc35286450b4a488c5128a2714521b9c4f38aed15d235840fd889309d655cc9c08a1f0f3e1e8406e80df01ca062400d80d70d3e35a4b7c807f091a20cc26d860d0976247c4e340338002362a017c009005e31145f4841d006636f4498858f0b4238ac2d48e0280670004722402f802200240198b6b083a000401d802f188500ee34b803b007b24cc51386e7138a0ab201dc001083a10cc60d403380662fac20e86970076283451389c52dc62eda01dc00117cd00ce073835b006611bcb9c803b006e16945068a7b1462072c7c1403b80660d6c073847300021ea4607839b21ea168c2c885a51c0216a4714403386b6039c019868b0c8a169435c8a31129a089453d814d03965ce2019c033006f0004723403381ce1ea401985a522a23f8c2a2914280671a5c20e80010066054c0818db91afa259c4a484790b220e1c7144033883a000467f886902e625845e98f01009e38a2018d55f042d00be3ae8c1e802f5c945064009883a000407e87cb0012004400b84731ae238543d4848117ad005e00080090f9603f46b885190e362f52004c0091b250046000824d08ea02c2007c331005100267098bd91c2e1d746d34001801e0044477800f006e00bc068801b00120dfc12480111a5602dc00b841d006600ec0008031000203bc3e5803d02023112000cccd182e0274000403d90d20af407781010bba30a401f848f0b2a0f3a019c00f006e00bc068801b001209240088d2b002e33ac0198c2d00770fe4494403380b6015421383dd2f5900be008800f11de00440078009225600ba018c7af0f56392a017c0090022013c0178009002202dc007821b08da119c018801701fa1a6493785d52fa20074aca8f11110e5cec1ea83d10cf619fc92d8333108500be0078037003600446958017001200ec0178041031e00cc01e8335113e03bc5c440418012005c01b80b701fa1f2c0208c1680670af402d818f00fa109c064402f8076005c01b800f01fa02dc3e5801b002234ac0048033005e340c01e833507522e3a017cc0316b600bc5fe403d8076005c01b800f01fa02dc3e580111a56340c01e800101de510a01ec037016e00440078d2b1a0600ec00b80fd0f96000c23881d11e4e2e42019c03b016e005c00787cb083a00dc00d82bd006600f460b81f50bba03bc01f403d802e02dc2ea803703ea03f4007801b00124f6c4b289910a4a0712019c03703ea00ec00b800f01fa02dc3e580030012)))) (q (q (ReplayFast.packedGroup 6 0x289c37389c52e26021c11e80ae810f08cc002831f08fd018e0c780b880b7002400088fe806f024c02d8087006e000c0dd83ef0d12320455b8ab3071e5ad42218bc725a631dc78a8c6702361ea423e8b5d191a10b4052813518b100de049805b010e223404d841d1902358404a80370036018c5db409b8126016c043888d1b3e2c345878c89013633946b381f5006e5a645e280b382b6374a04dcd9f19120cf46b380371789021e043800319022fe4969864518ee319cad08e630f31021e043841d01663072043c88d191230945068d671932289a02dc0930d12016c043842b067654dc0018c592fea2e0a043c88d085602f418d405b8002002447f8093018a016c44686892a6e012c62c8ccd006e02545c8801b00c7090c428404b83760fbc21c82392e7611fc1198851063e006caf983a5074e079c04d8063090e012c53e406f9912502c672405b818a024c344953719ca0b9c0dd83ef0d121a945868b0f1616322402d81fb1bbe177431e922914765c6c05c8a25144e28a442f885d030e17c402686e7138a279c10b8b9f0186113c0378d25010e373432981b9014a54a2062c09328720314344953718022fe460b803710522daa062c0930c8a28ecad08a270dce271414680c500d231da062c6452b42289c4e2828d016e1a2432295a1144e2714b89879f051a28ec1f584392e76070c322971b10b6000463b8d7115de5a4c05c80d70d3e20a406e81872df24bec25280c18c461fda056c7611a49024e0048e4d001208bc00480931bd610746e1409387fa002406084251b2a02b412188510126006a060cc4b0c8a568451389c5051a365205ec6890c8a568488592ed144e2e944e2885711a902ee391817481735d8cad040b7999a502c63b40b39902358450687b3058d02c60db86f8815f1a246c68cad1afa2fa2056ccb51b2a00dc5f640ab800232aa027c04f2e823252054d71b1b250276914821e8133075c1df405b8002378c3448b0f161a19340d0805b178a084c4998dd3144e25b497d40958d0a1ea4b7392288127264c146408b8d121f22043c59f0eb2066c26c407d8b0e338a03ac26504be0efa035ca5f005a044c12a828880d3087c0fd8a1e80b708dc0db864d03421be4165816a80ab08c4119862503ed013e0008cab2452584c04a403fa452584c1554017925e2e62004c009084a00049c540098012005c6c98c7707f210740008697009e362c5778aeb1ac233340fd88930882253c11c81b704ea08cc336867f2c2a05a46c686230c76194c00d8a3b11d235a46b886b70b3e289451389fb138a22e43cf8055007e2eb202ac7d1020615ac2a68d7b01ba15bc2ed404f9dde00046c5803d083a358434b83f91b1a013c5d6824326963a140f38d690dda49dc03886430d6e167c89d8a3b145235c44f385af102635ea027c41d1ac2224c0008d8b03ea1a5c1fc81c708ae24cc5128a2713761b9c4e2933f042e22e406f87a1040a06ecb4083850746342c206836105e6265494289b52f3e0f9423b9738807f04c43cd4017802e10746e080011c8e32cc00483f90876081444381bb05de3bbc1d18e4b009e090c2b68e850f1a1bb401f8d50809f1d745f5403f88e65d0a00bc009083a000400b8c811956275c3448ab715660fe41468a8325ca1adc64686532ade2e0c0988243015602640da8bf5005a006c08b953d0b1a327a00bceef00120fe420e8001002e2bfc5818dbd1b7200dc5db813104861e6c66d892908e600f49a58e851b46345c37683552ca500f60c381a1267e269c00d40378d2e00f200bc009006e005c12183f90ada0814428878d074a0e8c00d84731d0a1bb49149743144e5c8c6a74017806e00241fc820503760e9400b885103d6006c329803f009e088c5c8404f8eba5c7cbf9403f8d2e00fc9144017801208141d3803708ea08e4786866b2736006c31e804f1a06005c5c8404f8d2e568401fca270dce27140b996e317d100de0048001006e2f9c000824307f215b4102878d074a0e8c2398e851a961bb4ba14037800210cc72240178d122c4c1464009801231dc0048bf900120174004841d190200247778001195a32ac14686890f665712004c0170012305a019d63b0819002600b8009083a00dc479804f006624b466240338066283451386e703f6287c00d861f070200fa027c3810c3e07d40198a0d144e1b9c50f804e806f002400b80371052333201bc0170012364c20e80331ac228340d5864503ea289c373933f0312063434b821728d604cc5768ae91b1a28ec6b8862d2e1a35ea00bc01718923bbc00b8009006e20a46004037802e002401b81f5083a30746228893051a5a645418c2d25ca5c3415c9726806f005c0008c40802f002400b8eef006d01061dc83b7074634ca01bc037083a010423a846f141a289c51486e713ce016c03493db2cbe006c03580d72e1a0dd421f973b2fd201546828cf3012633a2035d7e919d901a60f981fb2b6e337202dc0370082283451489e7144e1b9c2378375087e19140fa81ab28d64f6cb2f81030036031c7258e192e1a035c7168e0500aa1d846a8404186ea10fc20e807d003a010449483af075a016c03495a9003501a63e58929075e01a401d870280b734c409c826304de1bbc0884041887e01f400e80370c8a1a2c20e823d00b633745638cf303f6044429d8a0d008233b202dc46d087e) (q (ReplayFast.packedGroup 6 0x82c53e801198ee305c5d684110c8a016c6b880a90172006c2529430801b0ff4212801108ce00941fc800d005202f4012800d0052025c051801107f2119cb9d847107fa00dc14593112a660e441c9876b068a35340b180d3286d00a600680250376002401480110472119c01696e9292900360048029004a004411c82431a120804233847508e20fe44498689006e354c02281e3001a2b74a22804903ae0e8c395801b07a221244208ee90afa16fc2d987d12a7a289451386e700ce35f46324067970e5a645ed400d804a004400480290486354c02281db00e206ec233847508e20fe41fe8037001a019c1a98cb50d121a946be80e712c2259c73a8089129201342be858f028a141ca878e2e80cf00940088243005200245f640458022119c23a8471004a0fe4058402f8e1a14dc09c4011804a004421b803707f20ddc23f402d996a00f46844011804a214400d80290d1200240089229144e1b9c65a8d7d17d9004601283f908d2031401480092e7611cc428801b0c7a0ff401b86890262026c00e809f002205d42be85c70d72289c4e291e31c35004601283f908d25cec0628131006e0ff4239809b003a027c05781bb005e019c01680110ada023c0b080cd018e030a014c68900f654dc2338475004a090c01b837700520fe41fe8009037602340ed80450f3e1ebc05a83a300922b741e893111dd221242df8cea816b119c23a803706ee0054278800c808b1a24a9b83fd2e262a0c5c889691afa0c740154015a342305464d8c0e801b5cec01b8009002a03f402281d5029e02d406681d906921f9c6a6800d11060cda046c3f9016207fc65f407b806e0ddc01283f90d1210dc42880af0036023c04680c9245204e403d8a2681930fe41bb843708fe053c0ea80cd0692031e4118d30811b00941fc8437018a023c428801b2e7600dc1bb802907fa04c404d801d011a027c0ba857d0b8e54f451389c523c633aca048c94818b06ec0cb83912eb9023e0dd83b707465d72046c02507f206ec21b802f07fa00dc1bb828b0ada02bc047816101860ccc23f8823013600a4046842f18dd030e1a492f90b6a09ba046c01d0ada04c4428801b07f206ec21b802f052a0a4c01b837708fe5cec44983fd0fa2208c3f388270186065c62c8ce719e21c8c0468cea81872144b9d81bb00123a5400683d5066e0e441d387070e4653e205ec3a3058a0f42058c2b3076e0e8c68840af837623ac17781e68133328c6868c788023090c1fc973500223a12014c02507f20ff43448037036e08e4058801b2452289c4e29713000a098cad6843d04162874198819d0051008e0ac802304be29044118830806719f4336819d006620d40f34095836e2d9c1b381e6806719f433681b7033a079c5b3942a805f0f441ec83a51d2900961fe8425086e0094004802f012a32d41f5868911261914ad08a27138a22e48f186e7144a26ec5e9808b10b60ff40fd9693017201a418481870066020204ac0250012312a031d637061e5f92017d439004a002401b843d105200bc32295a1144e1b9c34483eb00c635f465a40638d12224c32295a1144e271445c91e30dce28944dd808b10b62e1c5ed81fb2d2602e40348309030e00ce0208032805f224c5fd8b6f03f65a64bf98c310b1e199c61b402587fa0094212402b94f22d64541402591260ff4344803700120004015847108ea54dc012824d005e2fc432295a1144a289c5d289c52e26478c3cf8c530b8e21143e8831d11a900be01584670d1254dc1f5889303f65a6405786452d26283402d808b01722894513801b19d6216c0c389bb138a01041df9713070a2e82012c0370056119c23a847111260ff4344823d00c62fe432295a1011628945138a29174a27144f393172e26478c3cf885b0c8a0facb9d8037192a2e0c3338c9f0b1e009400d869f01ae323403f84b709b6123401740259706163c42d8645006e17ac0128c8d00fe12dc40984db0e9e17c4a328840804b0fac01b8009008616fc403884510920094b4d87e71a9a1dbc14287d480c700ac11e846708ea11c41f5868900c65a4c506805b144e006c4e29713061e0c442e9804122fd018e44981fb2d322dac616866700c500ae3448095005654dc62c402b812a0fac44981fb086e02bc3228a0d00b600ac04580b9144a006c175885b030e26ec20683851e2a4c4404c40afa812300204dc7f3187e243204ac3eb11261a2421c81c31f2608cc0f9809517f21914ad08a25144e26ec4e297130fd2001204ac1c3087208cc1fe97e9025e0254322802b01720cc40c38028812b2dac031d7f30b1e30d2015c689141a0014015405b8c7a018a01bc001006e391c02d8001001200dc724405b8002016c01b85f680b700dc000805b1c89024e0008cfe80b7107401b80011b72000402d80371b1632ac1638a79116a33fa02dc001006e32ac0008037062e00dc0008e45006e016c000841d1b71016e01b80011b16000401b88291956223400081fb13b22f9a01bc037006a00dc72580370012393c01b841d1b8200dc02d805d2816341a02dc037083a370402e8d930eba0cb201bc0370bfa016c01b80930012000420e88ff012a36f434495371a05025620e804b1b79016e01b805b0bf9021e2f08c2280b700dc20e8dbd006e024c34495371a0600dc6c684390386024c01b805b07d61a2462286452b42) (ReplayFast.packedGroup 6 0x1a2c0fd800709f600c2003c037000a227400d83eb086e5cec1058d930d3e00340078158800b001c0048001000a3922003c001000a32ac0038001000a0c5a003c0050002362c20e8005000236e40058007000a00046558cff09962f9a005c41d000a000400a800b1b1500560008db8801700dc002800700160fe411c841d00020ddcad6843d0026099c4938125003a0254011803317ce38a403c8e10801700046c5841d000236e400580aa80271fcc180400f88ea10f41f5973b0416070c1bb869f01ae01dc020800d0fee22244418d4d0f721c1c00a884109e23a5a006c1a3014e129478a83a70c05002e21e81fb0d2e22340008c4117ce35f4073969912ca259c70889e71292199c71483eb0016035c0208e010c8e01fc00984b70b160d4c26f83cd1a95002e0008be70d2e31046be8961174a0fac446896b150a22e43cf81fb2d3238443338e2901ce290c42d8967129225944c8931716862cfc1bb841d0d520b042ee818f009a141c0058475001a380402185bf027a2114335948b1a990036bf282ed0ac65452005c2c1038a12340c7843d06ee3e2cadc847f02b2124c039882f2d36020a003c0050002362c4148005006e0004655841d000236e434b8381086e22340fd800708ea024c21788b523ae258453c8407042d001e0fd8697086e0e044468093085e22d44b08a791172085c18790f0800b0024002822f00120014003841d1bd5001e01c8005800e1074002813b1acd0016003800b000a000c2168b5d06a20192002c007083a32240078005000e002c446868903ea3e1cb4c842703ea107400083ef071e5cec78a800d04a21e5442881872ab61572006cb0f0165002e00782fb000e10740078ce4800f00346b08005001e003401b8cdb084a3204446868903ea00f47c39699084e001c6d28bb702e6495401f4007a696001c14b808a800f0fe412181e710b601d4048824307020fe40628b031b4a4dc408a85c701750016007800d0d1200dc0138003002e00145f98c4f2b8a10b40be8a2508ba5c5446b83df02061f44a648d0a800b000422b824f001622343448029085a330c4c28b5d005607cc0fe971329020c341878005081e10642098ebb1faa42cc88183b71b76213c1c69081135a4af400385472241001e2a480068053000c5f886452b4228c496993650f32313200bc017004f00a420e8c89005210746b38027184a283451386e7005a05cc5e2402d805210746b38027001e00046128a0d144e24bc373824d009600244818b8b19c2035c09692d3030900a6013800f001a00dc0148c6d1746331460881f503561914208946b1aae040c08494e51ab100a6006800f004e00dc2128c81000209343448045003630745068a270dce271449797130f3e336c0fa931f02e6085c2138bb501ba0fac02083770271009e446800f0d1200dc0048001005210746b3824f120630947678ed31da21914ad08a27138a5c4c3cf87af000a098c20b84191aaa374c2e3914319121d94373841d0d4a00b401380d70d3e057c340850713de07d403e8cde80530034640800d1ac2003400780370012109460e8a0d144a289c5e9892f01022834513892f0dce1d9434489c52e261e7c014801b144a2f4c1c085c70d3e336c0fa946d042e040c06e830f061205d42aa8475250246da016d6d3005a3382014d6d3005a3352007c009001e08bc023841d001e00a2023c00f007300340048dc2801f00dc0048001001e115c01c805712065ad40db820707de4bfc222838f06324f7478a973b26622224969820b29d60c9419f8331008e0674052841b04f619ac1df8a6301f61c9c420405780ae00e40078457000210d202bd3190073003c00bc00d00063202007c039083a32240078039083a359c00480011206015c02d96b5036e081c5878b0d178a005c6e981af1255016e0d0864d036e097411b97bb17fe3dfc0eb81692c1e07a4207869f01fe055c04c4057800200e420e93a8807300346cf800f072a0034640800d1052003c01b8c1d1ac21a245068a27138a5c4c518894d0dce10e40e1892f0d122edc6d2961901ae199c0f98da31b5608d40818062801f00240008039001e10744818ddf083a359c025888d0c7a48a40458a2710b632243738bc501ce08440c385f107de4bfc222838f1a220efc0a780572035012e0139229144e309464486e7031e0fea007c039001a367c00686890036011411c9229144e1b9c4e28c811ac257dcb898211000a061c00795ac808b48a451386e7183a32046b095f7010900e601b8039083a359c19e8689004e48a45138c2519121b9c3b289c5125e5c4c6e9879f005900e600688291b3d00b60c781c5042212344474029801237aa012c4a502b1004600081c3089e0d1c332400da872003400480250022365411c80b680230094233847508e2003422b889307fa00dc4018009000200441268133016e31ec57a8af1183233440fd86452d2606ac05c946b0072062405f809b1afe18b408685a70bca0dac7874011804a11b4233973b038608f4006845703a231dc5778c17175a07ec3228411015202e46b8885b030e1a7c97d80110181009600680090052009400680372eb606dc1fc84391f265cec05781f316ce31dc5778bad14ee104402580331ae100960068009004a00a605b8d94804b0034414803703860fac21c8f9304665cec7c581f30256))) (q (q (ReplayFast.packedGroup 5 0x108c006868b1ace22bc3ae806128162f2400a8bc12452289c373821701ba004a00ac00508460034003806128162f2444d8a97152a07ec3458d6700122834aae8a2702161b9c10a8543030e00ecb01400d80160054002800d27f2108c6b380171ba237744d388a2802f00142118d67001a4fe400a80532452289c37388a31ba50056002800d27f2146c10f9229001e07ec3458a270dce085c06e84231ace004e002889b0a8606ec1f78887095e4a44228838907aa0f643e185e8801f0014003842319ca502c6f5400d800a108c6b3800d1ba6228c3738a27141a3092006c0050a36001c21181fb0d1630945068a2714521b9c4f38069042a035c0c3803b00de37acb8680051136108c6f28dcd1bb61d84692854307da12ba005c005084610846cf4007800a10842118d9f001607ec003800527f21a2c2118d670aba48a451386e71afa00142118bc480175fd4003c005084610846cf81fb0d1600142118d670002001c12a8c25141a289c3738d7d1146085454a8a97177a01a40c3844f10e6009468a400783f6001c34580050846359c6128a0d144e1b9c451821701ba001421180010cca19f49b08dd2800f001421184211b3e001c34580050846359c00081fb001609540048a0d144e1b9c6be88a3042e085454a8a9717922ef403480dd030e0a841c3820f0d4621cc97780a10bb25774252949100b1002e0fd868b000a108c6b38c25141a289c37388a3042e085403480dd1bca1a2c0038a0d144e1b9c0c3800d000a21cc68a86a125ea28a44f3800a801b0014350887325ea189431192ef0bc6047c35984231ace10840008dcf160a371444d8455253e00ec02a862b07660284af887b10bb622040b785d0801700142a18621090e108c6f58b0d1ba603842528ddb015a189431180050846000422983ed25823c541c8806a800f001421184211b3e1a2c00284231ace001c0048a0d144e1b9c6be8bc480132d7c3ae8086800f07ec00080050846233c483868b1ace001c26686430d76289c37388a3042e08540c38c2500d221cc3508d1525ea1884311862501ba047c00284231ace000433297e901b619f433f9287119a5a3404c816f0aea371c00f400783f61a2c00284231ace30945068a270dce228c10a8069030e4bbc6e640058002001c0028e46800f00140048e4f000a00d40028cb3000e001420e800b28163702005c0051a0d001e0028007083a00d2003c005006a001c0db8005006e56b411c837707f210f4ad982670026364c092801d012a008c0ce81e7009200ba003c005006a001420e8dc1000a0174003868b000a54dc6834007800a10746e080051892017400288291b26) (ReplayFast.packedGroup 4 0x23141ec83330fa24e741d183a71d26001c00193eb0ffa31dc64f8b8310621644028881f0e9e1cca005c00700060032004c007000600142108c81000e00244e48bd300362744972801908a2002a00dc003255e2fe2004c01d0032001c001845f08ba002400d822b1959007600c8007084e10a400d801f08c22744972800b800a006444d80070006000494887ff00463164002889b25221ffc00e888711c6230c2a18423000206f40e1851100165abcb818293004a01aa011d22900463292012c4a91a29008e91488a505c9007e08d89550006313c1ac8c568037000c18d8c5912aa0f7c6334019800e000c00284211902005e0038003002e006c00c8c7706b232b200cc0070006006493e8cad009e1f442ad8c5909562e0c09091ad1919006e1178006802f000c5189365001e005c2158c772d8a32b200bc00318f60d6465840158006004e9148ca6801f000c22f800d885632d2005c1c3089e0bba004c00300da2fda003c005084632240058007000a504c0074007800e1a2c00284231ace1084006800919a6367406a81f512bd00260fd868b001a00142118d6700260eac10b86e7144e03f4003800104a23f8c9148a0d1186231c2ae939b0011004e28d800d0d1600142118d67002617b46be97f30dce5bcc51380d70139004e0fd8007000a)) (q (ReplayFast.packedGroup 3 0x28944dd8ba5116a004200ac00700062fe43228009002a1afc35d8687192a035c46c8c8d0b0e327a006c007001a28c49b2800317f231dc3cc8c66801f001c00284230016005c1f6800f13922e944dd8003196a226493e801191a6316443c8010802f001c00789d125ca00360058005000e00540018cb517f2319c44c83df004206ccb67805e80130014003800308423204006800907de06ec00b800527f2001c00c845f2bfe046a00cc0070006004e00989d0801b005c0038003084e10a46568009000e007c00293f9000e000c17d800d14c2004e9728012801b0fbc0028543113612bc37994890ffe06ec1c4888711c6) (ReplayFast.packedGroup 2 0x40038cab0006001421180011bc6001e00480052826001c0018005084232040038005001a4fe40058003196a31dc65383570d0a2e0ca9b97f518b1002e002800d27f2001c001800b0026117a006c00f001600341f68007000600142118cb518ee22641ab8b83002a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok43199 : (runProg 6 (evenMask 217) (s43199,get4 s43199 0) p43199).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1.H1 := by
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
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
  have Z7 := (m.upC 0 0 [1, 32] (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z146 := (m.upC 3 0 [2, 7, 11] (by decide))
  have Z147 := (m.upC 3 0 [2, 7, 19] (by decide))
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z153 := (m.upC 3 0 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z249 := (m.upC 5 0 [4, 7, 13] (by decide))
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z374 := (m.lowC 7 0 [6, 5, 3, 15, 23] (by decide))
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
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
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z460 := (m.upC 9 0 [8, 11, 13] (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z470 := (m.upC 9 0 [11, 13, 1] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z516 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z521 := (m.upC 10 0 [11, 2, 42] (by decide))
  have Z525 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z530 := (m.upC 10 0 [14, 2, 42] (by decide))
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
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z609 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z631 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z633 := (m.upC 12 0 [14, 4, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z820 := (m.upC 15 1 [11, 7, 31] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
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
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1050 := (m.upC 20 0 [21, 28, 4] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1116 := (m.lowC 21 0 [20, 23, 17, 29, 5] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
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
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1236 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1357 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1436 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1478 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1479 := (m.upC 28 0 [30, 24, 60] (by decide))
  have Z1481 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1496 := (m.upC 28 1 [29, 30, 60] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1549 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1625 := (m.sepC 31 (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1648 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1649 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1651 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1654 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1655 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1663 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1664 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1665 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1666 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1667 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1671 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1874 := (m.upC 35 1 [33, 39, 43] (by decide))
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
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1944 := (m.upC 37 0 [36, 39, 33] (by decide))
  have Z1949 := (m.upC 37 0 [36, 33, 53] (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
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
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z1999 := (m.upC 38 0 [39, 36, 54] (by decide))
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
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
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2115 := (m.upC 40 0 [42, 44, 8] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2171 := (m.upC 41 0 [43, 57, 9] (by decide))
  have Z2173 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2210 := (m.upC 42 0 [43, 40] (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2221 := (m.upC 42 0 [46, 10] (by decide))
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
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2500 := (m.upC 48 0 [52, 32] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2577 := (m.upC 50 0 [51, 48, 58] (by decide))
  have Z2578 := (m.upC 50 0 [51, 48, 34] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2634 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2635 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2640 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2641 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2693 := (m.upC 52 0 [54, 48, 36] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2752 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2874 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2880 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2883 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2908 := (m.upC 56 0 [58, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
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
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
  have Z3016 := (m.upC 58 0 [62, 50, 42] (by decide))
  have Z3021 := (m.lowC 58 0 [59, 56, 62, 50, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3119 := (m.upC 60 0 [62, 52, 44] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3188 := (m.upC 61 1 [60, 63, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3393 := (m.bitC 7 1 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3397 := (m.bitC 7 4 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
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
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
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
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3561 := (m.bitC 24 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3849 := (m.bitC 57 5 (by decide))
  have Z3852 := (m.bitC 58 1 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3962 := (m.poolC true [59] [16, 32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4037 := (m.poolC true [7, 59] [16] 0 0 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4039 := (m.poolC true [7, 59] [32] 0 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4109 := (m.poolC true [11, 59] [16] 0 0 (by decide))
  have Z4110 := (m.poolC true [11, 59] [16] 1 0 (by decide))
  have Z4111 := (m.poolC true [11, 59] [32] 0 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4177 := (m.poolC true [13, 59] [16] 0 0 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4179 := (m.poolC true [13, 59] [32] 0 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4181 := (m.poolC true [13, 61] [16] 0 0 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4241 := (m.poolC true [14, 59] [16] 0 0 (by decide))
  have Z4242 := (m.poolC true [14, 59] [16] 1 0 (by decide))
  have Z4243 := (m.poolC true [14, 59] [32] 0 0 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4273 := (m.poolC true [19, 31] [16] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4275 := (m.poolC true [19, 31] [32] 0 0 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4301 := (m.poolC true [19, 59] [16] 0 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4303 := (m.poolC true [19, 59] [32] 0 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4357 := (m.poolC true [21, 59] [16] 0 0 (by decide))
  have Z4358 := (m.poolC true [21, 59] [16] 1 0 (by decide))
  have Z4359 := (m.poolC true [21, 59] [32] 0 0 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4365 := (m.poolC true [21, 62] [16] 0 0 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4367 := (m.poolC true [21, 62] [32] 0 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4541 := (m.poolC true [28, 59] [16] 0 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4543 := (m.poolC true [28, 59] [32] 0 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4638 := (m.poolC true [37, 59] [16] 1 0 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4677 := (m.poolC true [41, 55] [16] 0 0 (by decide))
  have Z4679 := (m.poolC true [41, 55] [32] 0 0 (by decide))
  have Z4681 := (m.poolC true [41, 59] [16] 0 0 (by decide))
  have Z4682 := (m.poolC true [41, 59] [16] 1 0 (by decide))
  have Z4683 := (m.poolC true [41, 59] [32] 0 0 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4697 := (m.poolC true [47, 59] [16] 0 0 (by decide))
  have Z4698 := (m.poolC true [47, 59] [16] 1 0 (by decide))
  have Z4699 := (m.poolC true [47, 59] [32] 0 0 (by decide))
  have Z4700 := (m.poolC true [47, 59] [32] 0 1 (by decide))
  have Z4709 := (m.poolC true [55, 59] [16] 0 0 (by decide))
  have Z4710 := (m.poolC true [55, 59] [16] 1 0 (by decide))
  have Z4711 := (m.poolC true [55, 59] [32] 0 0 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4725 := (m.poolC true [59, 62] [16] 0 0 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4727 := (m.poolC true [59, 62] [32] 0 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4761 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4763 := (m.poolC true [7, 13, 47] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4895 := (m.poolC true [7, 47, 59] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5048 := (m.poolC true [11, 47, 59] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5097 := (m.poolC true [13, 21, 47] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5173 := (m.poolC true [13, 38, 47] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5184 := (m.poolC true [13, 47, 59] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5304 := (m.poolC true [14, 47, 59] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5390 := (m.poolC true [19, 37, 38] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5399 := (m.poolC true [19, 38, 55] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5409 := (m.poolC true [19, 47, 59] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5491 := (m.poolC true [21, 38, 59] [] 0 0 (by decide))
  have Z5492 := (m.poolC true [21, 38, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5500 := (m.poolC true [21, 47, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5744 := (m.poolC true [28, 47, 59] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5749 := (m.poolC true [28, 55, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5803 := (m.poolC true [35, 41, 55] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5805 := (m.poolC true [35, 41, 61] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5808 := (m.poolC true [35, 47, 59] [] 0 0 (by decide))
  have Z5811 := (m.poolC true [35, 55, 59] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5829 := (m.poolC true [37, 47, 59] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5841 := (m.poolC true [38, 41, 61] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5844 := (m.poolC true [38, 47, 59] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5854 := (m.poolC true [41, 47, 59] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5863 := (m.poolC true [47, 55, 59] [] 0 0 (by decide))
  have Z5866 := (m.poolC true [47, 59, 61] [] 0 0 (by decide))
  have Z5867 := (m.poolC true [47, 59, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5953 := (m.poolC false [3, 5] [40] 0 0 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5968 := (m.poolC false [3, 15] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6037 := (m.poolC false [5, 15] [40] 0 0 (by decide))
  have Z6040 := (m.poolC false [5, 15] [46] 0 1 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6053 := (m.poolC false [5, 23] [40] 0 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6073 := (m.poolC false [5, 33] [40] 0 0 (by decide))
  have Z6085 := (m.poolC false [5, 53] [40] 0 0 (by decide))
  have Z6097 := (m.poolC false [5, 63] [40] 0 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6108 := (m.poolC false [6, 15] [46] 0 1 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6116 := (m.poolC false [6, 18] [46] 0 1 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6172 := (m.poolC false [9, 15] [46] 0 1 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6236 := (m.poolC false [15, 17] [46] 0 1 (by decide))
  have Z6240 := (m.poolC false [15, 18] [46] 0 1 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6244 := (m.poolC false [15, 20] [46] 0 1 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6248 := (m.poolC false [15, 23] [46] 0 1 (by decide))
  have Z6252 := (m.poolC false [15, 24] [46] 0 1 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6256 := (m.poolC false [15, 27] [46] 0 1 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6264 := (m.poolC false [15, 30] [46] 0 1 (by decide))
  have Z6265 := (m.poolC false [15, 33] [40] 0 0 (by decide))
  have Z6269 := (m.poolC false [15, 39] [40] 0 0 (by decide))
  have Z6272 := (m.poolC false [15, 39] [46] 0 1 (by decide))
  have Z6276 := (m.poolC false [15, 51] [46] 0 1 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6280 := (m.poolC false [15, 53] [46] 0 1 (by decide))
  have Z6284 := (m.poolC false [15, 54] [46] 0 1 (by decide))
  have Z6288 := (m.poolC false [15, 57] [46] 0 1 (by decide))
  have Z6289 := (m.poolC false [15, 63] [40] 0 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6292 := (m.poolC false [15, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6469 := (m.poolC false [23, 39] [40] 0 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6489 := (m.poolC false [23, 63] [40] 0 0 (by decide))
  have Z6492 := (m.poolC false [23, 63] [46] 0 1 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6544 := (m.poolC false [27, 33] [46] 0 1 (by decide))
  have Z6548 := (m.poolC false [27, 39] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6625 := (m.poolC false [30, 63] [40] 0 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6649 := (m.poolC false [33, 63] [40] 0 0 (by decide))
  have Z6657 := (m.poolC false [39, 53] [40] 0 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6745 := (m.poolC false [3, 6, 54] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6772 := (m.poolC false [3, 15, 33] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6929 := (m.poolC false [5, 15, 54] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7050 := (m.poolC false [6, 9, 54] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7064 := (m.poolC false [6, 15, 53] [] 0 0 (by decide))
  have Z7065 := (m.poolC false [6, 15, 54] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7068 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7090 := (m.poolC false [6, 18, 51] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7155 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7164 := (m.poolC false [6, 51, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7170 := (m.poolC false [6, 54, 57] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7181 := (m.poolC false [9, 15, 33] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7303 := (m.poolC false [15, 17, 53] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7317 := (m.poolC false [15, 18, 54] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7328 := (m.poolC false [15, 20, 53] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7354 := (m.poolC false [15, 27, 30] [] 0 0 (by decide))
  have Z7355 := (m.poolC false [15, 27, 33] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7357 := (m.poolC false [15, 27, 51] [] 0 0 (by decide))
  have Z7358 := (m.poolC false [15, 27, 53] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7361 := (m.poolC false [15, 27, 63] [] 0 0 (by decide))
  have Z7370 := (m.poolC false [15, 30, 33] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
  have Z7379 := (m.poolC false [15, 33, 53] [] 0 0 (by decide))
  have Z7380 := (m.poolC false [15, 33, 54] [] 0 0 (by decide))
  have Z7381 := (m.poolC false [15, 33, 57] [] 0 0 (by decide))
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
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7549 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [23, 27, 33] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [23, 27, 63] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  intro h16 h30 h60 h64 h78 h86 h87 h90 h91 h94 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := negOk (f:=f) (i:=30) (fun eq => h30 ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mp eq))
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u86 := negOk (f:=f) (i:=86) (fun eq => h86 ((cell (p:=z) (x:=21) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
  have u91 := posOk (f:=f) (i:=91) ((cell (p:=z) (x:=26) (s:=1) (by decide) (by decide)).mpr h91)
  have u94 := posOk (f:=f) (i:=94) ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mpr h94)
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u26 := (R u90 Z1307 90)
  have u27 := (R u91 Z1360 91)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s43199 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z2834,Z6967,(R u1 Z3 1)⟩,⟨(R u45 Z634 45),Z3684,Z7813,(R u45 Z634 45)⟩,⟨Z1478,(R (R Z4934 u60 60) u124 124),Z1478,Z1478⟩,⟨Z2205,(R (R Z5808 u60 60) u124 124),Z2205,Z2205⟩⟩,⟨⟨Z160,(R u107 Z3037 107),(R Z7180 u16 16),Z160⟩,⟨(R (R Z957 u23 23) u27 27),Z3877,(R (R Z957 u23 23) u27 27),(R (R Z957 u23 23) u27 27)⟩,⟨Z1678,(R (R (R Z5145 u60 60) u78 78) u124 124),Z1678,Z1678⟩,⟨(R u109 Z2328 109),Z6085,(R u109 Z2328 109),(R u109 Z2328 109)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R Z3312 u124 124),(R Z7343 u16 16),(R (R Z299 u78 78) u86 86)⟩,⟨Z1098,(R (R Z4543 u60 60) u124 124),Z1098,Z1098⟩,⟨Z1887,Z5306,Z1887,Z1887⟩,⟨(R u113 Z2516 113),Z6468,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z437 65),Z3495,Z7438,(R u65 Z437 65)⟩,⟨Z1247,(R Z4764 u78 78),Z1247,Z1247⟩,⟨Z2051,(R Z5494 u86 86),Z2051,Z2051⟩,⟨(R u49 Z2687 49),Z6801,(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z2866 u64 64),Z7024,(R u65 Z25 65)⟩,⟨(R Z747 u16 16),Z3741,(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u94 (R u90 Z1552 90) 94),Z5011,(R u94 (R u90 Z1552 90) 94),(R u94 (R u90 Z1552 90) 94)⟩,⟨(R u107 Z2228 107),Z5839,(R u107 Z2228 107),(R u107 Z2228 107)⟩⟩,⟨⟨Z180,(R u109 Z3141 109),(R Z7271 u64 64),Z180⟩,⟨Z994,Z4044,Z994,Z994⟩,⟨Z1772,(R Z5176 u78 78),Z1772,Z1772⟩,⟨(R u109 Z2361 109),Z6188,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z335,Z3328,(R Z7370 u16 16),Z335⟩,⟨(R u87 Z1178 87),(R (R Z4664 u60 60) u124 124),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z1950,Z5375,Z1950,Z1950⟩,⟨(R u113 Z2550 113),(R Z6568 u64 64),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R u90 Z501 90),Z3546,(R Z7485 u64 64),(R u90 Z501 90)⟩,⟨(R u90 Z1337 90),Z4798,(R u90 Z1337 90),(R u90 Z1337 90)⟩,⟨Z2067,Z5719,Z2067,Z2067⟩,⟨Z2736,Z6867,Z2736,Z2736⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z2888,(R Z7065 u16 16),(R u1 Z44 1)⟩,⟨Z813,Z3797,Z813,Z813⟩,⟨Z1608,(R (R Z5048 u60 60) u124 124),Z1608,Z1608⟩,⟨(R u43 Z2246 43),(R (R Z5861 u60 60) u124 124),(R u43 Z2246 43),(R u43 Z2246 43)⟩⟩,⟨⟨(R u1 Z200 1),(R u94 Z3193 94),(R (R Z7306 u16 16) u64 64),(R u1 Z200 1)⟩,⟨Z1016,(R (R Z4242 u60 60) u124 124),Z1016,Z1016⟩,⟨(R u107 Z1815 107),Z5206,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2475,(R Z6269 u16 16),Z2475,Z2475⟩⟩,⟨⟨Z366,Z3390,(R Z7386 u16 16),Z366⟩,⟨(R u87 Z1194 87),(R (R Z4699 u60 60) u124 124),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1982,Z5402,Z1982,Z1982⟩,⟨(R u113 Z2602 113),Z6723,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u107 Z556 107),Z3595,(R Z7622 u64 64),(R u107 Z556 107)⟩,⟨(R u91 Z1388 91),Z4862,(R u91 Z1388 91),(R u91 Z1388 91)⟩,⟨Z2088,(R (R Z5750 u60 60) u124 124),Z2088,Z2088⟩,⟨Z2774,(R Z6901 u16 16),Z2774,Z2774⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),(R (R Z2968 u26 26) u60 60),Z7104,(R u1 Z100 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z3831,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R (R Z1651 u16 16) u30 30) u64 64),(R Z5082 u78 78),(R (R (R Z1651 u16 16) u30 30) u64 64),(R (R (R Z1651 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2311 45),Z6000,(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z255,Z3258,(R Z7326 u16 16),Z255⟩,⟨Z1036,(R Z4328 u86 86),Z1036,Z1036⟩,⟨Z1863,Z5269,Z1863,Z1863⟩,⟨(R u49 Z2495 49),Z6328,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z392,Z3451,Z7408,Z392⟩,⟨Z1220,Z4742,Z1220,Z1220⟩,⟨Z2006,(R (R (R Z5461 u60 60) u86 86) u124 124),Z2006,Z2006⟩,⟨(R Z2652 u60 60),(R Z6773 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z608,Z3641,(R Z7681 u64 64),Z608⟩,⟨(R (R Z1434 u26 26) u27 27),(R (R Z4886 u60 60) u124 124),(R (R Z1434 u26 26) u27 27),(R (R Z1434 u26 26) u27 27)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5778,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨(R Z2810 u23 23),(R Z6930 u16 16),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z7 1),Z2844,Z6974,(R u1 Z7 1)⟩,⟨(R u109 Z663 109),Z3707,Z7820,(R u109 Z663 109)⟩,⟨(R Z1489 u30 30),Z4943,(R Z1489 u30 30),(R Z1489 u30 30)⟩,⟨(R u43 Z2213 43),Z5819,(R u43 Z2213 43),(R u43 Z2213 43)⟩⟩,⟨⟨Z164,(R u107 (R u91 Z3045 91) 107),(R Z7184 u16 16),Z164⟩,⟨(R (R Z962 u23 23) u27 27),Z3881,(R (R Z962 u23 23) u27 27),(R (R Z962 u23 23) u27 27)⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R (R Z5154 u60 60) u78 78) u124 124),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u45 Z2332 45),Z6110,(R u45 Z2332 45),(R u45 Z2332 45)⟩⟩,⟨⟨Z309,(R Z3316 u124 124),(R Z7348 u16 16),Z309⟩,⟨Z1105,Z4568,Z1105,Z1105⟩,⟨(R u45 Z1892 45),(R (R Z5311 u60 60) u124 124),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2522,Z6480,Z2522,Z2522⟩⟩,⟨⟨Z460,Z3501,Z7450,Z460⟩,⟨(R (R Z1276 u26 26) u27 27),(R Z4769 u86 86),(R (R Z1276 u26 26) u27 27),(R (R Z1276 u26 26) u27 27)⟩,⟨Z2055,(R Z5499 u86 86),Z2055,Z2055⟩,⟨(R u49 Z2700 49),Z6819,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z2873,(R Z7033 u64 64),(R u65 Z30 65)⟩,⟨Z752,Z3760,Z752,Z752⟩,⟨Z1575,(R (R Z5026 u60 60) u124 124),Z1575,Z1575⟩,⟨(R u107 Z2233 107),(R (R Z5844 u60 60) u124 124),(R u107 Z2233 107),(R u107 Z2233 107)⟩⟩,⟨⟨Z184,(R u109 Z3150 109),(R Z7293 u16 16),Z184⟩,⟨Z998,(R (R Z4112 u60 60) u124 124),Z998,Z998⟩,⟨Z1777,(R Z5182 u78 78),Z1777,Z1777⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6236 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩⟩,⟨⟨(R u87 Z342 87),Z3352,(R Z7374 u16 16),(R u87 Z342 87)⟩,⟨(R u87 Z1182 87),Z4679,(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z1959,Z5381,Z1959,Z1959⟩,⟨(R u113 Z2554 113),(R Z6625 u64 64),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨(R u43 Z516 43),Z3557,Z7549,(R u43 Z516 43)⟩,⟨(R u90 Z1341 90),(R Z4808 u86 86),(R u90 Z1341 90),(R u90 Z1341 90)⟩,⟨Z2076,Z5732,Z2076,Z2076⟩,⟨Z2749,Z6872,Z2749,Z2749⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z2892,Z7071,(R u65 Z64 65)⟩,⟨Z823,Z3811,Z823,Z823⟩,⟨(R u87 Z1612 87),(R (R Z5054 u60 60) u124 124),(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u107 Z2269 107),(R (R Z5867 u60 60) u124 124),(R u107 Z2269 107),(R u107 Z2269 107)⟩⟩,⟨⟨(R u65 Z221 65),(R u94 Z3202 94),(R Z7310 u16 16),(R u65 Z221 65)⟩,⟨Z1020,Z4272,Z1020,Z1020⟩,⟨(R u107 Z1828 107),(R Z5216 u86 86),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2479,(R Z6280 u16 16),Z2479,Z2479⟩⟩,⟨⟨(R Z377 u16 16),Z3395,(R Z7390 u16 16),(R Z377 u16 16)⟩,⟨(R u87 Z1198 87),(R (R Z4711 u60 60) u124 124),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z1987,Z5408,Z1987,Z1987⟩,⟨(R u113 Z2613 113),(R Z6732 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z573,Z3614,(R Z7642 u64 64),Z573⟩,⟨(R u91 Z1395 91),Z4867,(R u91 Z1395 91),(R u91 Z1395 91)⟩,⟨Z2092,Z5755,Z2092,Z2092⟩,⟨(R Z2783 u86 86),(R Z6917 u16 16),(R Z2783 u86 86),(R Z2783 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z2978,Z7159,(R u65 Z118 65)⟩,⟨Z895,Z3847,Z895,Z895⟩,⟨(R u94 Z1655 94),(R Z5086 u78 78),(R u94 Z1655 94),(R u94 Z1655 94)⟩,⟨(R u109 Z2315 109),(R Z6028 u64 64),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z262,Z3263,(R Z7330 u16 16),Z262⟩,⟨Z1041,(R (R (R Z4357 u60 60) u86 86) u124 124),Z1041,Z1041⟩,⟨Z1873,Z5283,Z1873,Z1873⟩,⟨(R u49 Z2502 49),Z6356,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨Z396,Z3456,Z7415,Z396⟩,⟨(R Z1224 u23 23),Z4747,(R Z1224 u23 23),(R Z1224 u23 23)⟩,⟨Z2020,(R (R (R Z5478 u60 60) u86 86) u124 124),Z2020,Z2020⟩,⟨Z2666,(R Z6777 u16 16),Z2666,Z2666⟩⟩,⟨⟨Z613,Z3658,(R Z7687 u64 64),Z613⟩,⟨(R (R Z1439 u26 26) u60 60),(R (R Z4898 u60 60) u124 124),(R (R Z1439 u26 26) u60 60),(R (R Z1439 u26 26) u60 60)⟩,⟨(R u109 (R u107 Z2141 107) 109),(R (R Z5786 u60 60) u124 124),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2818,Z6936,Z2818,Z2818⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z2852,Z6997,(R u1 Z14 1)⟩,⟨(R (R Z692 u16 16) u30 30),Z3713,Z7833,(R (R Z692 u16 16) u30 30)⟩,⟨(R u94 Z1496 94),(R Z4955 u86 86),(R u94 Z1496 94),(R u94 Z1496 94)⟩,⟨(R u43 Z2218 43),(R (R Z5829 u60 60) u124 124),(R u43 Z2218 43),(R u43 Z2218 43)⟩⟩,⟨⟨Z172,(R u45 Z3113 45),Z7189,Z172⟩,⟨(R u91 Z971 91),Z3886,(R u91 Z971 91),(R u91 Z971 91)⟩,⟨Z1743,(R Z5166 u78 78),Z1743,Z1743⟩,⟨(R u45 Z2336 45),Z6124,(R u45 Z2336 45),(R u45 Z2336 45)⟩⟩,⟨⟨(R Z323 u23 23),Z3320,(R (R Z7352 u16 16) u64 64),(R Z323 u23 23)⟩,⟨Z1114,Z4592,Z1114,Z1114⟩,⟨(R u109 Z1924 109),Z5366,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u49 Z2526 49),(R Z6492 u64 64),(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z477,Z3517,Z7475,Z477⟩,⟨(R u91 (R u90 Z1283 90) 91),(R (R Z4781 u60 60) u124 124),(R u91 (R u90 Z1283 90) 91),(R u91 (R u90 Z1283 90) 91)⟩,⟨Z2059,(R Z5505 u86 86),Z2059,Z2059⟩,⟨(R u113 Z2714 113),(R Z6828 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z2878,(R Z7053 u16 16),(R u1 Z36 1)⟩,⟨Z774,Z3764,Z774,Z774⟩,⟨(R (R Z1593 u23 23) u27 27),Z5035,(R (R Z1593 u23 23) u27 27),(R (R Z1593 u23 23) u27 27)⟩,⟨(R u107 Z2237 107),Z5853,(R u107 Z2237 107),(R u107 Z2237 107)⟩⟩,⟨⟨Z188,Z3163,(R Z7297 u16 16),Z188⟩,⟨Z1002,(R (R (R Z4177 u60 60) u78 78) u124 124),Z1002,Z1002⟩,⟨Z1781,(R Z5189 u78 78),Z1781,Z1781⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z6246 u16 16),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩⟩,⟨⟨Z348,Z3372,(R Z7378 u16 16),Z348⟩,⟨(R u87 Z1186 87),(R (R Z4684 u60 60) u124 124),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨Z1966,Z5392,Z1966,Z1966⟩,⟨(R u113 Z2558 113),Z6657,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨(R u43 Z530 43),Z3581,Z7572,(R u43 Z530 43)⟩,⟨(R u94 (R u90 Z1346 90) 94),(R Z4812 u86 86),(R u94 (R u90 Z1346 90) 94),(R u94 (R u90 Z1346 90) 94)⟩,⟨Z2080,(R (R Z5740 u60 60) u124 124),Z2080,Z2080⟩,⟨Z2755,(R Z6885 u16 16),Z2755,Z2755⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),(R u49 Z2908 49),Z7078,(R u65 Z68 65)⟩,⟨(R Z827 u78 78),Z3818,(R Z827 u78 78),(R Z827 u78 78)⟩,⟨(R u91 (R u87 Z1616 87) 91),(R Z5062 u78 78),(R u91 (R u87 Z1616 87) 91),(R u91 (R u87 Z1616 87) 91)⟩,⟨(R u107 Z2275 107),Z5953,(R u107 Z2275 107),(R u107 Z2275 107)⟩⟩,⟨⟨(R u65 Z231 65),(R Z3232 u64 64),(R Z7317 u16 16),(R u65 Z231 65)⟩,⟨Z1026,Z4294,Z1026,Z1026⟩,⟨Z1849,(R Z5221 u86 86),Z1849,Z1849⟩,⟨Z2483,(R (R Z6290 u16 16) u64 64),Z2483,Z2483⟩⟩,⟨⟨Z381,Z3417,(R (R Z7394 u16 16) u64 64),Z381⟩,⟨Z1212,(R (R Z4725 u60 60) u124 124),Z1212,Z1212⟩,⟨Z1991,(R (R Z5415 u60 60) u124 124),Z1991,Z1991⟩,⟨Z2634,Z6758,Z2634,Z2634⟩⟩,⟨⟨(R Z588 u16 16),Z3618,Z7648,(R Z588 u16 16)⟩,⟨(R u91 Z1407 91),(R (R Z4873 u60 60) u124 124),(R u91 Z1407 91),(R u91 Z1407 91)⟩,⟨Z2096,Z5764,Z2096,Z2096⟩,⟨Z2787,(R Z6921 u16 16),Z2787,Z2787⟩⟩⟩,⟨⟨⟨Z141,(R u90 Z2990 90),Z7167,Z141⟩,⟨Z906,Z3854,Z906,Z906⟩,⟨(R u94 Z1665 94),(R (R Z5095 u78 78) u86 86),(R u94 Z1665 94),(R u94 Z1665 94)⟩,⟨(R u109 Z2320 109),Z6044,(R u109 Z2320 109),(R u109 Z2320 109)⟩⟩,⟨⟨Z270,Z3298,(R Z7335 u16 16),Z270⟩,⟨(R Z1064 u23 23),(R Z4365 u86 86),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1877,(R (R Z5295 u60 60) u124 124),Z1877,Z1877⟩,⟨(R u113 Z2508 113),Z6404,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z400,Z3463,Z7421,Z400⟩,⟨(R u87 Z1233 87),(R Z4751 u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2041,(R (R (R Z5485 u60 60) u86 86) u124 124),Z2041,Z2041⟩,⟨(R Z2675 u124 124),Z6783,(R Z2675 u124 124),(R Z2675 u124 124)⟩⟩,⟨⟨Z617,Z3670,Z7755,Z617⟩,⟨(R u91 Z1444 91),(R Z4904 u78 78),(R u91 Z1444 91),(R u91 Z1444 91)⟩,⟨Z2175,(R (R Z5793 u60 60) u124 124),Z2175,Z2175⟩,⟨(R u87 Z2822 87),Z6942,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R Z2861 u64 64),Z7018,(R u65 Z21 65)⟩,⟨(R Z696 u30 30),Z3722,(R Z7839 u64 64),(R Z696 u30 30)⟩,⟨(R u94 Z1501 94),(R Z4965 u86 86),(R u94 Z1501 94),(R u94 Z1501 94)⟩,⟨(R u43 Z2224 43),(R (R Z5835 u60 60) u124 124),(R u43 Z2224 43),(R u43 Z2224 43)⟩⟩,⟨⟨Z176,(R u45 Z3121 45),Z7215,Z176⟩,⟨Z990,(R (R Z4037 u60 60) u124 124),Z990,Z990⟩,⟨Z1768,(R Z5172 u78 78),Z1768,Z1768⟩,⟨(R u109 Z2356 109),Z6156,(R u109 Z2356 109),(R u109 Z2356 109)⟩⟩,⟨⟨Z331,Z3324,(R Z7357 u16 16),Z331⟩,⟨(R Z1121 u30 30),Z4624,(R Z1121 u30 30),(R Z1121 u30 30)⟩,⟨Z1939,Z5371,Z1939,Z1939⟩,⟨(R u49 Z2530 49),Z6548,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z489,Z3524,Z7479,Z489⟩,⟨(R u91 Z1292 91),Z4791,(R u91 Z1292 91),(R u91 Z1292 91)⟩,⟨Z2063,Z5708,Z2063,Z2063⟩,⟨(R u113 Z2725 113),(R Z6847 u64 64),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z2883,(R Z7057 u16 16),(R u1 Z40 1)⟩,⟨Z809,Z3773,Z809,Z809⟩,⟨(R u91 Z1604 91),Z5043,(R u91 Z1604 91),(R u91 Z1604 91)⟩,⟨(R u107 Z2241 107),(R (R Z5857 u60 60) u124 124),(R u107 Z2241 107),(R u107 Z2241 107)⟩⟩,⟨⟨Z192,(R (R Z3182 u30 30) u64 64),(R Z7302 u16 16),Z192⟩,⟨Z1006,(R Z4181 u78 78),Z1006,Z1006⟩,⟨(R u43 Z1792 43),Z5197,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R Z2457 u16 16),(R Z6256 u16 16),(R Z2457 u16 16),(R Z2457 u16 16)⟩⟩,⟨⟨Z357,Z3382,(R (R Z7382 u16 16) u64 64),Z357⟩,⟨(R u87 Z1190 87),Z4694,(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z1975,Z5397,Z1975,Z1975⟩,⟨(R u49 Z2577 49),(R Z6712 u64 64),(R u49 Z2577 49),(R u49 Z2577 49)⟩⟩,⟨⟨(R u107 Z547 107),Z3586,Z7593,(R u107 Z547 107)⟩,⟨(R u94 (R u90 Z1351 90) 94),Z4858,(R u94 (R u90 Z1351 90) 94),(R u94 (R u90 Z1351 90) 94)⟩,⟨Z2084,(R (R Z5744 u60 60) u124 124),Z2084,Z2084⟩,⟨Z2763,Z6895,Z2763,Z2763⟩⟩⟩,⟨⟨⟨Z87,Z2942,Z7090,Z87⟩,⟨(R u49 (R u1 Z846 1) 49),Z3826,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1630,(R (R (R Z5070 u60 60) u78 78) u124 124),Z1630,Z1630⟩,⟨(R u45 Z2300 45),Z5976,(R u45 Z2300 45),(R u45 Z2300 45)⟩⟩,⟨⟨(R u65 Z239 65),Z3237,(R Z7321 u16 16),(R u65 Z239 65)⟩,⟨Z1031,(R (R Z4303 u60 60) u124 124),Z1031,Z1031⟩,⟨Z1858,Z5263,Z1858,Z1858⟩,⟨(R u49 Z2490 49),Z6304,(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z387,Z3432,Z7399,Z387⟩,⟨Z1216,(R Z4733 u78 78),Z1216,Z1216⟩,⟨Z1995,(R Z5457 u86 86),Z1995,Z1995⟩,⟨Z2647,(R Z6767 u16 16),Z2647,Z2647⟩⟩,⟨⟨Z599,Z3633,Z7669,Z599⟩,⟨(R u91 Z1411 91),Z4881,(R u91 Z1411 91),(R u91 Z1411 91)⟩,⟨Z2100,Z5770,Z2100,Z2100⟩,⟨Z2795,(R Z6926 u16 16),Z2795,Z2795⟩⟩⟩,⟨⟨⟨Z152,Z2999,(R Z7175 u16 16),Z152⟩,⟨(R u90 Z924 90),Z3873,(R u90 Z924 90),(R u90 Z924 90)⟩,⟨Z1669,(R (R Z5100 u78 78) u86 86),Z1669,Z1669⟩,⟨(R u109 Z2324 109),Z6064,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨(R Z295 u78 78),Z3305,(R Z7339 u16 16),(R Z295 u78 78)⟩,⟨(R u87 Z1082 87),Z4534,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1883,(R (R Z5300 u60 60) u124 124),Z1883,Z1883⟩,⟨(R u113 Z2512 113),(R Z6448 u64 64),(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z405,Z3488,Z7429,Z405⟩,⟨(R u87 Z1237 87),(R Z4758 u78 78),(R u87 Z1237 87),(R u87 Z1237 87)⟩,⟨Z2047,(R Z5490 u86 86),Z2047,Z2047⟩,⟨(R Z2679 u124 124),(R Z6792 u64 64),(R Z2679 u124 124),(R Z2679 u124 124)⟩⟩,⟨⟨(R u45 Z627 45),Z3677,Z7803,(R u45 Z627 45)⟩,⟨(R u90 Z1451 90),(R (R (R Z4918 u60 60) u78 78) u124 124),(R u90 Z1451 90),(R u90 Z1451 90)⟩,⟨Z2201,Z5803,Z2201,Z2201⟩,⟨(R u87 Z2829 87),Z6959,(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z2840,Z6968,(R u1 Z4 1)⟩,⟨(R u109 Z657 109),Z3686,(R Z7814 u64 64),(R u109 Z657 109)⟩,⟨Z1479,Z4935,Z1479,Z1479⟩,⟨Z2206,(R (R Z5811 u60 60) u124 124),Z2206,Z2206⟩⟩,⟨⟨Z161,(R u107 (R u91 Z3041 91) 107),(R Z7181 u16 16),Z161⟩,⟨(R (R Z958 u23 23) u27 27),Z3878,(R (R Z958 u23 23) u27 27),(R (R Z958 u23 23) u27 27)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z5149 u78 78),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2329,(R Z6097 u64 64),Z2329,Z2329⟩⟩,⟨⟨Z300,(R Z3313 u124 124),(R Z7345 u16 16),Z300⟩,⟨Z1099,(R (R Z4544 u60 60) u124 124),Z1099,Z1099⟩,⟨Z1888,(R (R Z5307 u60 60) u124 124),Z1888,Z1888⟩,⟨(R u113 Z2517 113),Z6469,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z449 65),Z3496,Z7447,(R u65 Z449 65)⟩,⟨(R Z1253 u86 86),(R (R (R Z4765 u60 60) u78 78) u124 124),(R Z1253 u86 86),(R Z1253 u86 86)⟩,⟨Z2052,(R Z5495 u86 86),Z2052,Z2052⟩,⟨(R u49 Z2688 49),Z6803,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z2868,(R Z7026 u64 64),(R u65 Z27 65)⟩,⟨(R Z748 u16 16),Z3756,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u94 (R u90 Z1558 90) 94),Z5017,(R u94 (R u90 Z1558 90) 94),(R u94 (R u90 Z1558 90) 94)⟩,⟨(R u107 Z2229 107),(R (R Z5840 u60 60) u124 124),(R u107 Z2229 107),(R u107 Z2229 107)⟩⟩,⟨⟨Z181,(R u109 Z3143 109),Z7272,Z181⟩,⟨Z995,(R (R Z4109 u60 60) u124 124),Z995,Z995⟩,⟨Z1774,(R Z5177 u78 78),Z1774,Z1774⟩,⟨(R u109 Z2363 109),Z6196,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨(R u87 Z336 87),Z3337,(R Z7371 u16 16),(R u87 Z336 87)⟩,⟨(R u87 Z1179 87),Z4674,(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z1953,Z5378,Z1953,Z1953⟩,⟨(R u113 Z2551 113),Z6608,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R u90 Z505 90),Z3547,Z7502,(R u90 Z505 90)⟩,⟨(R u94 (R u90 Z1338 90) 94),(R Z4802 u86 86),(R u94 (R u90 Z1338 90) 94),(R u94 (R u90 Z1338 90) 94)⟩,⟨Z2068,(R (R Z5722 u60 60) u124 124),Z2068,Z2068⟩,⟨Z2743,Z6869,Z2743,Z2743⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z2889,(R Z7066 u16 16),(R u1 Z45 1)⟩,⟨Z820,Z3799,Z820,Z820⟩,⟨(R u91 (R u87 Z1609 87) 91),Z5049,(R u91 (R u87 Z1609 87) 91),(R u91 (R u87 Z1609 87) 91)⟩,⟨(R u43 Z2247 43),Z5862,(R u43 Z2247 43),(R u43 Z2247 43)⟩⟩,⟨⟨(R u1 Z201 1),(R u94 Z3197 94),(R Z7307 u16 16),(R u1 Z201 1)⟩,⟨Z1017,(R (R Z4243 u60 60) u124 124),Z1017,Z1017⟩,⟨(R u107 Z1818 107),Z5207,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2476,(R Z6272 u16 16),Z2476,Z2476⟩⟩,⟨⟨Z369,Z3392,(R (R Z7387 u16 16) u64 64),Z369⟩,⟨(R u87 Z1195 87),(R (R Z4700 u60 60) u124 124),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z1984,Z5403,Z1984,Z1984⟩,⟨(R u113 Z2603 113),Z6725,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u107 (R u91 Z557 91) 107),Z3596,Z7627,(R u107 (R u91 Z557 91) 107)⟩,⟨(R u91 Z1391 91),Z4864,(R u91 Z1391 91),(R u91 Z1391 91)⟩,⟨Z2089,(R (R Z5751 u60 60) u124 124),Z2089,Z2089⟩,⟨Z2777,Z6904,Z2777,Z2777⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),(R (R Z2970 u26 26) u60 60),(R Z7151 u64 64),(R u65 Z115 65)⟩,⟨(R u113 (R u65 Z875 65) 113),Z3842,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u94 Z1652 94),(R Z5083 u78 78),(R u94 Z1652 94),(R u94 Z1652 94)⟩,⟨(R u45 Z2312 45),Z6006,(R u45 Z2312 45),(R u45 Z2312 45)⟩⟩,⟨⟨Z256,Z3260,(R Z7327 u16 16),Z256⟩,⟨Z1037,(R Z4332 u86 86),Z1037,Z1037⟩,⟨Z1866,Z5270,Z1866,Z1866⟩,⟨(R u49 Z2496 49),Z6332,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z393,Z3452,(R Z7410 u64 64),Z393⟩,⟨Z1221,Z4743,Z1221,Z1221⟩,⟨Z2012,(R Z5463 u86 86),Z2012,Z2012⟩,⟨(R Z2653 u60 60),(R Z6774 u16 16),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z609,Z3652,Z7683,Z609⟩,⟨(R (R (R Z1435 u26 26) u27 27) u60 60),Z4888,(R (R (R Z1435 u26 26) u27 27) u60 60),(R (R (R Z1435 u26 26) u27 27) u60 60)⟩,⟨(R u109 (R u107 Z2129 107) 109),(R (R Z5780 u60 60) u124 124),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2815,(R (R Z6931 u16 16) u64 64),Z2815,Z2815⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z2846,Z6976,(R u1 Z8 1)⟩,⟨(R u109 Z664 109),Z3708,Z7823,(R u109 Z664 109)⟩,⟨(R Z1490 u30 30),Z4948,(R Z1490 u30 30),(R Z1490 u30 30)⟩,⟨(R u43 Z2214 43),(R (R Z5820 u60 60) u124 124),(R u43 Z2214 43),(R u43 Z2214 43)⟩⟩,⟨⟨Z165,Z3105,(R Z7185 u16 16),Z165⟩,⟨(R u91 (R u87 Z967 87) 91),Z3882,(R u91 (R u87 Z967 87) 91),(R u91 (R u87 Z967 87) 91)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5158 u78 78),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u45 Z2333 45),Z6112,(R u45 Z2333 45),(R u45 Z2333 45)⟩⟩,⟨⟨Z315,Z3317,(R Z7349 u16 16),Z315⟩,⟨Z1107,(R (R Z4577 u60 60) u124 124),Z1107,Z1107⟩,⟨(R u45 Z1899 45),(R (R (R Z5324 u60 60) u86 86) u124 124),(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨(R u49 Z2523 49),Z6484,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨Z466,Z3503,(R Z7452 u64 64),Z466⟩,⟨(R (R Z1278 u26 26) u27 27),Z4774,(R (R Z1278 u26 26) u27 27),(R (R Z1278 u26 26) u27 27)⟩,⟨Z2056,(R (R (R Z5500 u60 60) u86 86) u124 124),Z2056,Z2056⟩,⟨(R u113 Z2708 113),Z6823,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z2874,(R Z7037 u16 16),(R u65 Z32 65)⟩,⟨Z761,Z3761,Z761,Z761⟩,⟨Z1576,Z5032,Z1576,Z1576⟩,⟨(R u107 Z2234 107),(R (R Z5847 u60 60) u124 124),(R u107 Z2234 107),(R u107 Z2234 107)⟩⟩,⟨⟨Z185,(R u109 Z3151 109),(R Z7294 u16 16),Z185⟩,⟨Z999,Z4114,Z999,Z999⟩,⟨Z1778,(R (R (R Z5184 u60 60) u78 78) u124 124),Z1778,Z1778⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6240 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩⟩,⟨⟨(R u87 Z343 87),Z3353,(R Z7375 u16 16),(R u87 Z343 87)⟩,⟨(R u87 Z1183 87),(R (R Z4681 u60 60) u124 124),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z1962,Z5385,Z1962,Z1962⟩,⟨(R u113 Z2555 113),(R Z6628 u64 64),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨(R u43 Z519 43),Z3559,Z7552,(R u43 Z519 43)⟩,⟨(R u90 Z1342 90),(R Z4809 u86 86),(R u90 Z1342 90),(R u90 Z1342 90)⟩,⟨Z2077,(R (R Z5735 u60 60) u124 124),Z2077,Z2077⟩,⟨Z2750,(R Z6873 u64 64),Z2750,Z2750⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z2893,Z7072,(R u65 Z65 65)⟩,⟨(R Z824 u78 78),Z3813,(R Z824 u78 78),(R Z824 u78 78)⟩,⟨(R u87 Z1613 87),(R (R Z5055 u60 60) u124 124),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u107 Z2270 107),(R (R Z5869 u60 60) u124 124),(R u107 Z2270 107),(R u107 Z2270 107)⟩⟩,⟨⟨(R u65 Z225 65),(R u94 Z3204 94),(R Z7313 u16 16),(R u65 Z225 65)⟩,⟨Z1021,Z4273,Z1021,Z1021⟩,⟨Z1833,(R Z5218 u86 86),Z1833,Z1833⟩,⟨Z2480,(R Z6284 u16 16),Z2480,Z2480⟩⟩,⟨⟨(R Z378 u16 16),Z3397,(R (R Z7391 u16 16) u64 64),(R Z378 u16 16)⟩,⟨(R u87 Z1199 87),(R (R Z4712 u60 60) u124 124),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨Z1988,(R (R Z5409 u60 60) u124 124),Z1988,Z1988⟩,⟨(R u113 Z2616 113),Z6742,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z579,Z3615,Z7645,Z579⟩,⟨(R u91 Z1397 91),Z4868,(R u91 Z1397 91),(R u91 Z1397 91)⟩,⟨Z2093,Z5757,Z2093,Z2093⟩,⟨(R Z2784 u86 86),(R Z6918 u16 16),(R Z2784 u86 86),(R Z2784 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),(R u90 Z2979 90),Z7160,(R u65 Z126 65)⟩,⟨Z896,Z3848,Z896,Z896⟩,⟨(R u94 Z1662 94),(R Z5087 u78 78),(R u94 Z1662 94),(R u94 Z1662 94)⟩,⟨(R u109 Z2316 109),Z6032,(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z263,Z3292,(R (R Z7331 u16 16) u64 64),Z263⟩,⟨Z1042,(R (R (R Z4358 u60 60) u86 86) u124 124),Z1042,Z1042⟩,⟨Z1874,(R (R Z5289 u60 60) u124 124),Z1874,Z1874⟩,⟨(R u49 Z2505 49),Z6364,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z397,Z3458,Z7417,Z397⟩,⟨(R Z1225 u23 23),(R (R Z4748 u60 60) u124 124),(R Z1225 u23 23),(R Z1225 u23 23)⟩,⟨Z2021,(R Z5481 u86 86),Z2021,Z2021⟩,⟨Z2667,(R (R Z6778 u16 16) u64 64),Z2667,Z2667⟩⟩,⟨⟨Z614,Z3660,(R Z7729 u64 64),Z614⟩,⟨(R u91 (R u90 Z1440 90) 91),(R (R Z4901 u60 60) u124 124),(R u91 (R u90 Z1440 90) 91),(R u91 (R u90 Z1440 90) 91)⟩,⟨Z2155,(R (R Z5787 u60 60) u124 124),Z2155,Z2155⟩,⟨Z2819,Z6938,Z2819,Z2819⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z2853,Z7010,(R u1 Z18 1)⟩,⟨(R Z693 u16 16),Z3715,Z7834,(R Z693 u16 16)⟩,⟨(R u94 Z1497 94),(R Z4960 u86 86),(R u94 Z1497 94),(R u94 Z1497 94)⟩,⟨(R u43 Z2221 43),Z5830,(R u43 Z2221 43),(R u43 Z2221 43)⟩⟩,⟨⟨Z173,(R u45 Z3115 45),Z7190,Z173⟩,⟨(R u91 (R u87 Z979 87) 91),(R (R Z3962 u60 60) u124 124),(R u91 (R u87 Z979 87) 91),(R u91 (R u87 Z979 87) 91)⟩,⟨Z1754,(R Z5168 u78 78),Z1754,Z1754⟩,⟨(R u45 Z2337 45),Z6132,(R u45 Z2337 45),(R u45 Z2337 45)⟩⟩,⟨⟨Z328,Z3321,(R Z7354 u16 16),Z328⟩,⟨(R Z1116 u30 30),Z4596,(R Z1116 u30 30),(R Z1116 u30 30)⟩,⟨(R u109 Z1925 109),Z5368,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R u49 Z2527 49),(R Z6532 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R Z483 u26 26),Z3519,Z7476,(R Z483 u26 26)⟩,⟨(R u91 (R u90 Z1284 90) 91),Z4783,(R u91 (R u90 Z1284 90) 91),(R u91 (R u90 Z1284 90) 91)⟩,⟨Z2060,(R (R (R Z5506 u60 60) u86 86) u124 124),Z2060,Z2060⟩,⟨(R u113 Z2718 113),Z6833,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z2879,(R Z7054 u16 16),(R u1 Z37 1)⟩,⟨Z775,Z3765,Z775,Z775⟩,⟨Z1601,Z5038,Z1601,Z1601⟩,⟨(R u107 Z2238 107),(R (R Z5854 u60 60) u124 124),(R u107 Z2238 107),(R u107 Z2238 107)⟩⟩,⟨⟨Z189,(R Z3179 u64 64),(R Z7299 u16 16),Z189⟩,⟨Z1003,(R (R (R Z4178 u60 60) u78 78) u124 124),Z1003,Z1003⟩,⟨Z1782,(R (R (R Z5190 u60 60) u78 78) u124 124),Z1782,Z1782⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z6248 u16 16),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩⟩,⟨⟨Z353,Z3375,(R Z7379 u16 16),Z353⟩,⟨(R u87 Z1187 87),Z4688,(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1967,Z5393,Z1967,Z1967⟩,⟨Z2574,(R Z6688 u64 64),Z2574,Z2574⟩⟩,⟨⟨(R Z533 u27 27),Z3582,Z7574,(R Z533 u27 27)⟩,⟨(R u90 Z1348 90),Z4849,(R u90 Z1348 90),(R u90 Z1348 90)⟩,⟨Z2081,Z5741,Z2081,Z2081⟩,⟨Z2756,Z6886,Z2756,Z2756⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),(R u113 Z2924 113),Z7079,(R u65 Z69 65)⟩,⟨Z828,Z3820,Z828,Z828⟩,⟨(R u91 Z1617 91),(R Z5065 u78 78),(R u91 Z1617 91),(R u91 Z1617 91)⟩,⟨(R u107 Z2277 107),Z5960,(R u107 Z2277 107),(R u107 Z2277 107)⟩⟩,⟨⟨(R u65 Z232 65),(R Z3234 u64 64),(R Z7318 u16 16),(R u65 Z232 65)⟩,⟨Z1027,Z4296,Z1027,Z1027⟩,⟨Z1850,Z5258,Z1850,Z1850⟩,⟨Z2484,(R (R Z6292 u16 16) u64 64),Z2484,Z2484⟩⟩,⟨⟨Z382,Z3418,(R Z7395 u16 16),Z382⟩,⟨Z1213,(R (R Z4726 u60 60) u124 124),Z1213,Z1213⟩,⟨Z1992,(R (R Z5416 u60 60) u124 124),Z1992,Z1992⟩,⟨Z2635,(R Z6764 u16 16),Z2635,Z2635⟩⟩,⟨⟨(R Z590 u16 16),Z3619,(R Z7651 u64 64),(R Z590 u16 16)⟩,⟨(R u91 Z1408 91),Z4876,(R u91 Z1408 91),(R u91 Z1408 91)⟩,⟨Z2097,(R (R Z5765 u60 60) u124 124),Z2097,Z2097⟩,⟨Z2789,(R Z6922 u16 16),Z2789,Z2789⟩⟩⟩,⟨⟨⟨Z146,(R u90 Z2991 90),Z7170,Z146⟩,⟨(R Z907 u26 26),Z3861,(R Z907 u26 26),(R Z907 u26 26)⟩,⟨(R u94 Z1666 94),(R (R Z5097 u78 78) u86 86),(R u94 Z1666 94),(R u94 Z1666 94)⟩,⟨(R u109 Z2321 109),Z6052,(R u109 Z2321 109),(R u109 Z2321 109)⟩⟩,⟨⟨Z277,Z3299,(R Z7336 u16 16),Z277⟩,⟨(R Z1065 u23 23),(R Z4366 u86 86),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1879,Z5296,Z1879,Z1879⟩,⟨(R u113 Z2509 113),Z6420,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z402,Z3464,(R Z7422 u64 64),Z402⟩,⟨(R u87 Z1234 87),(R Z4752 u78 78),(R u87 Z1234 87),(R u87 Z1234 87)⟩,⟨Z2043,(R Z5486 u86 86),Z2043,Z2043⟩,⟨(R Z2676 u124 124),Z6787,(R Z2676 u124 124),(R Z2676 u124 124)⟩⟩,⟨⟨Z618,Z3671,Z7756,Z618⟩,⟨(R u91 Z1445 91),(R (R Z4906 u78 78) u86 86),(R u91 Z1445 91),(R u91 Z1445 91)⟩,⟨Z2176,Z5796,Z2176,Z2176⟩,⟨(R u87 Z2823 87),Z6943,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z2862 u64 64),(R Z7021 u64 64),(R u65 Z22 65)⟩,⟨(R (R Z697 u16 16) u30 30),Z3733,(R Z7847 u64 64),(R (R Z697 u16 16) u30 30)⟩,⟨Z1518,Z5007,Z1518,Z1518⟩,⟨(R u43 Z2225 43),(R (R Z5836 u60 60) u124 124),(R u43 Z2225 43),(R u43 Z2225 43)⟩⟩,⟨⟨Z177,(R u109 Z3134 109),Z7223,Z177⟩,⟨Z991,(R (R Z4038 u60 60) u124 124),Z991,Z991⟩,⟨Z1769,(R Z5173 u78 78),Z1769,Z1769⟩,⟨(R u109 Z2357 109),(R Z6168 u64 64),(R u109 Z2357 109),(R u109 Z2357 109)⟩⟩,⟨⟨(R u87 Z332 87),Z3325,(R Z7358 u16 16),(R u87 Z332 87)⟩,⟨(R u87 Z1175 87),(R (R Z4638 u60 60) u124 124),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1943,Z5372,Z1943,Z1943⟩,⟨(R u49 Z2531 49),Z6552,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R u90 Z495 90),Z3525,Z7480,(R u90 Z495 90)⟩,⟨(R u91 Z1293 91),Z4795,(R u91 Z1293 91),(R u91 Z1293 91)⟩,⟨Z2064,Z5710,Z2064,Z2064⟩,⟨(R u113 Z2726 113),Z6857,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z2884,(R Z7060 u16 16),(R u1 Z41 1)⟩,⟨Z810,Z3774,Z810,Z810⟩,⟨(R u91 Z1605 91),(R (R Z5044 u60 60) u124 124),(R u91 Z1605 91),(R u91 Z1605 91)⟩,⟨Z2242,Z5858,Z2242,Z2242⟩⟩,⟨⟨Z193,(R Z3183 u30 30),(R Z7303 u16 16),Z193⟩,⟨Z1007,(R Z4183 u78 78),Z1007,Z1007⟩,⟨(R u43 Z1793 43),Z5198,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R (R Z2458 u16 16) u64 64),(R Z6262 u16 16),(R (R Z2458 u16 16) u64 64),(R (R Z2458 u16 16) u64 64)⟩⟩,⟨⟨Z360,Z3384,(R Z7383 u16 16),Z360⟩,⟨(R u87 Z1191 87),Z4696,(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z1976,Z5398,Z1976,Z1976⟩,⟨(R u49 Z2578 49),(R Z6715 u16 16),(R u49 Z2578 49),(R u49 Z2578 49)⟩⟩,⟨⟨(R u107 (R u91 Z548 91) 107),Z3589,Z7608,(R u107 (R u91 Z548 91) 107)⟩,⟨(R u94 (R u90 Z1352 90) 94),Z4859,(R u94 (R u90 Z1352 90) 94),(R u94 (R u90 Z1352 90) 94)⟩,⟨Z2085,Z5746,Z2085,Z2085⟩,⟨Z2768,Z6896,Z2768,Z2768⟩⟩⟩,⟨⟨⟨Z88,Z2946,Z7092,Z88⟩,⟨(R u49 (R u1 Z849 1) 49),Z3827,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R (R Z1646 u16 16) u30 30),(R Z5071 u78 78),(R (R Z1646 u16 16) u30 30),(R (R Z1646 u16 16) u30 30)⟩,⟨(R u45 Z2301 45),Z5982,(R u45 Z2301 45),(R u45 Z2301 45)⟩⟩,⟨⟨Z244,Z3239,(R Z7322 u16 16),Z244⟩,⟨Z1032,(R (R Z4304 u60 60) u124 124),Z1032,Z1032⟩,⟨Z1859,(R (R Z5265 u60 60) u124 124),Z1859,Z1859⟩,⟨(R u49 Z2491 49),Z6312,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z388,Z3433,Z7401,Z388⟩,⟨Z1217,Z4734,Z1217,Z1217⟩,⟨Z1996,(R Z5458 u86 86),Z1996,Z1996⟩,⟨(R Z2649 u60 60),(R Z6768 u16 16),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨Z602,Z3635,(R Z7672 u64 64),Z602⟩,⟨(R u91 Z1412 91),Z4882,(R u91 Z1412 91),(R u91 Z1412 91)⟩,⟨Z2101,(R (R Z5771 u60 60) u124 124),Z2101,Z2101⟩,⟨Z2801,(R Z6927 u16 16),Z2801,Z2801⟩⟩⟩,⟨⟨⟨Z153,(R u43 Z3011 43),(R Z7176 u16 16),Z153⟩,⟨(R u90 Z929 90),Z3874,(R u90 Z929 90),(R u90 Z929 90)⟩,⟨Z1670,(R (R Z5101 u78 78) u86 86),Z1670,Z1670⟩,⟨(R u109 Z2325 109),Z6070,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨(R Z296 u86 86),Z3306,(R Z7340 u16 16),(R Z296 u86 86)⟩,⟨(R u87 Z1083 87),Z4536,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1884,Z5301,Z1884,Z1884⟩,⟨(R u113 Z2513 113),Z6456,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z406,Z3489,Z7430,Z406⟩,⟨Z1244,(R Z4759 u78 78),Z1244,Z1244⟩,⟨Z2048,(R (R (R Z5491 u60 60) u86 86) u124 124),Z2048,Z2048⟩,⟨(R Z2680 u124 124),Z6794,(R Z2680 u124 124),(R Z2680 u124 124)⟩⟩,⟨⟨(R u45 Z628 45),Z3680,Z7804,(R u45 Z628 45)⟩,⟨(R u90 Z1453 90),(R Z4920 u78 78),(R u90 Z1453 90),(R u90 Z1453 90)⟩,⟨Z2202,(R (R Z5804 u60 60) u124 124),Z2202,Z2202⟩,⟨Z2830,Z6961,Z2830,Z2830⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z2841,(R Z6970 u64 64),(R u1 Z5 1)⟩,⟨(R u109 Z659 109),Z3688,(R Z7816 u64 64),(R u109 Z659 109)⟩,⟨Z1481,Z4936,Z1481,Z1481⟩,⟨(R u43 Z2210 43),(R (R Z5814 u60 60) u124 124),(R u43 Z2210 43),(R u43 Z2210 43)⟩⟩,⟨⟨Z162,(R u107 Z3042 107),(R Z7182 u16 16),Z162⟩,⟨(R Z959 u23 23),Z3879,(R Z959 u23 23),(R Z959 u23 23)⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z5150 u78 78),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u45 Z2330 45),(R Z6100 u64 64),(R u45 Z2330 45),(R u45 Z2330 45)⟩⟩,⟨⟨Z304,Z3314,(R Z7346 u16 16),Z304⟩,⟨Z1101,Z4554,Z1101,Z1101⟩,⟨Z1889,Z5308,Z1889,Z1889⟩,⟨(R u113 Z2518 113),Z6472,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z455,Z3498,Z7448,Z455⟩,⟨Z1254,(R Z4766 u78 78),Z1254,Z1254⟩,⟨Z2053,(R (R (R Z5496 u60 60) u86 86) u124 124),Z2053,Z2053⟩,⟨(R u49 Z2693 49),(R Z6805 u64 64),(R u49 Z2693 49),(R u49 Z2693 49)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z2870,Z7027,(R u65 Z28 65)⟩,⟨(R Z749 u16 16),Z3758,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u94 (R (R Z1569 u78 78) u86 86) 94),(R (R Z5018 u60 60) u124 124),(R u94 (R (R Z1569 u78 78) u86 86) 94),(R u94 (R (R Z1569 u78 78) u86 86) 94)⟩,⟨(R u107 Z2230 107),Z5841,(R u107 Z2230 107),(R u107 Z2230 107)⟩⟩,⟨⟨Z182,(R u109 Z3145 109),(R Z7277 u64 64),Z182⟩,⟨Z996,(R (R Z4110 u60 60) u124 124),Z996,Z996⟩,⟨Z1775,(R Z5179 u78 78),Z1775,Z1775⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z6232 u64 64),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩⟩,⟨⟨(R u87 Z340 87),Z3339,(R Z7372 u16 16),(R u87 Z340 87)⟩,⟨(R u87 Z1180 87),Z4676,(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z1955,(R (R Z5379 u60 60) u124 124),Z1955,Z1955⟩,⟨(R u113 Z2552 113),Z6616,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨(R Z507 u78 78),Z3553,Z7507,(R Z507 u78 78)⟩,⟨(R u94 (R u90 Z1339 90) 94),(R Z4803 u86 86),(R u94 (R u90 Z1339 90) 94),(R u94 (R u90 Z1339 90) 94)⟩,⟨Z2069,(R (R Z5729 u60 60) u124 124),Z2069,Z2069⟩,⟨Z2746,Z6870,Z2746,Z2746⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z2890,Z7068,(R u65 Z62 65)⟩,⟨Z821,Z3800,Z821,Z821⟩,⟨(R u91 Z1610 91),(R (R Z5051 u60 60) u124 124),(R u91 Z1610 91),(R u91 Z1610 91)⟩,⟨(R u43 Z2249 43),(R (R Z5863 u60 60) u124 124),(R u43 Z2249 43),(R u43 Z2249 43)⟩⟩,⟨⟨(R u1 Z206 1),(R u94 Z3199 94),(R Z7308 u16 16),(R u1 Z206 1)⟩,⟨Z1018,(R (R Z4244 u60 60) u124 124),Z1018,Z1018⟩,⟨(R u107 Z1819 107),(R Z5211 u86 86),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2477,(R Z6276 u16 16),Z2477,Z2477⟩⟩,⟨⟨(R Z374 u16 16),Z3393,(R Z7388 u16 16),(R Z374 u16 16)⟩,⟨(R u87 Z1196 87),(R (R Z4709 u60 60) u124 124),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z1985,(R (R Z5405 u60 60) u124 124),Z1985,Z1985⟩,⟨(R u113 Z2604 113),Z6727,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u107 (R u91 Z558 91) 107),Z3606,Z7628,(R u107 (R u91 Z558 91) 107)⟩,⟨(R u91 Z1393 91),(R (R Z4865 u60 60) u124 124),(R u91 Z1393 91),(R u91 Z1393 91)⟩,⟨Z2090,Z5753,Z2090,Z2090⟩,⟨Z2781,Z6905,Z2781,Z2781⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z2971 u26 26),Z7155,(R u65 Z116 65)⟩,⟨(R u113 (R u65 Z876 65) 113),Z3843,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R u94 Z1653 94),(R Z5084 u78 78),(R u94 Z1653 94),(R u94 Z1653 94)⟩,⟨(R u109 Z2313 109),Z6008,(R u109 Z2313 109),(R u109 Z2313 109)⟩⟩,⟨⟨Z258,Z3261,(R Z7328 u16 16),Z258⟩,⟨Z1039,(R Z4338 u86 86),Z1039,Z1039⟩,⟨Z1867,(R (R Z5274 u60 60) u124 124),Z1867,Z1867⟩,⟨(R u49 Z2499 49),Z6340,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z394,Z3454,Z7411,Z394⟩,⟨(R Z1222 u23 23),Z4744,(R Z1222 u23 23),(R Z1222 u23 23)⟩,⟨Z2017,(R Z5469 u86 86),Z2017,Z2017⟩,⟨(R Z2654 u60 60),(R Z6775 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z611,Z3653,(R Z7684 u64 64),Z611⟩,⟨(R (R (R Z1436 u26 26) u27 27) u60 60),(R (R Z4891 u60 60) u124 124),(R (R (R Z1436 u26 26) u27 27) u60 60),(R (R (R Z1436 u26 26) u27 27) u60 60)⟩,⟨(R u109 (R u107 Z2139 107) 109),(R (R Z5783 u60 60) u124 124),(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2816,Z6933,Z2816,Z2816⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z2847,Z6978,(R u1 Z9 1)⟩,⟨(R Z665 u78 78),Z3710,Z7827,(R Z665 u78 78)⟩,⟨(R Z1491 u30 30),(R (R Z4949 u60 60) u124 124),(R Z1491 u30 30),(R Z1491 u30 30)⟩,⟨(R u43 Z2216 43),(R (R Z5825 u60 60) u124 124),(R u43 Z2216 43),(R u43 Z2216 43)⟩⟩,⟨⟨Z166,(R u45 Z3108 45),(R Z7186 u16 16),Z166⟩,⟨(R u87 Z968 87),Z3884,(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1731,(R (R (R Z5162 u60 60) u78 78) u124 124),Z1731,Z1731⟩,⟨(R u45 Z2334 45),Z6116,(R u45 Z2334 45),(R u45 Z2334 45)⟩⟩,⟨⟨Z318,Z3318,(R Z7350 u16 16),Z318⟩,⟨Z1108,(R (R Z4578 u60 60) u124 124),Z1108,Z1108⟩,⟨Z1913,Z5363,Z1913,Z1913⟩,⟨(R u49 Z2524 49),Z6488,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z470,Z3505,Z7464,Z470⟩,⟨(R Z1279 u26 26),Z4776,(R Z1279 u26 26),(R Z1279 u26 26)⟩,⟨Z2057,(R (R (R Z5503 u60 60) u86 86) u124 124),Z2057,Z2057⟩,⟨(R u113 Z2712 113),Z6824,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z2875,Z7038,(R u65 Z34 65)⟩,⟨Z772,Z3762,Z772,Z772⟩,⟨Z1582,(R (R Z5033 u60 60) u124 124),Z1582,Z1582⟩,⟨(R u107 Z2235 107),(R (R Z5850 u60 60) u124 124),(R u107 Z2235 107),(R u107 Z2235 107)⟩⟩,⟨⟨Z186,Z3153,(R Z7295 u16 16),Z186⟩,⟨Z1000,(R Z4128 u78 78),Z1000,Z1000⟩,⟨Z1779,(R (R (R Z5187 u60 60) u78 78) u124 124),Z1779,Z1779⟩,⟨(R u109 (R u107 Z2409 107) 109),(R Z6242 u16 16),(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩⟩,⟨⟨(R u87 Z345 87),Z3357,(R (R Z7376 u16 16) u64 64),(R u87 Z345 87)⟩,⟨(R u87 Z1184 87),(R (R Z4682 u60 60) u124 124),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨Z1964,(R (R Z5387 u60 60) u124 124),Z1964,Z1964⟩,⟨(R u113 Z2556 113),Z6648,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨(R u43 Z521 43),Z3560,Z7558,(R u43 Z521 43)⟩,⟨(R u94 (R u90 Z1344 90) 94),(R (R (R Z4810 u60 60) u86 86) u124 124),(R u94 (R u90 Z1344 90) 94),(R u94 (R u90 Z1344 90) 94)⟩,⟨Z2078,Z5738,Z2078,Z2078⟩,⟨Z2752,Z6875,Z2752,Z2752⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),(R u49 Z2898 49),Z7076,(R u65 Z66 65)⟩,⟨(R Z825 u78 78),Z3816,(R Z825 u78 78),(R Z825 u78 78)⟩,⟨Z1614,(R Z5057 u78 78),Z1614,Z1614⟩,⟨(R u107 Z2272 107),(R (R Z5870 u60 60) u124 124),(R u107 Z2272 107),(R u107 Z2272 107)⟩⟩,⟨⟨(R u65 Z226 65),Z3205,(R Z7314 u16 16),(R u65 Z226 65)⟩,⟨Z1022,Z4274,Z1022,Z1022⟩,⟨Z1837,(R (R (R Z5219 u60 60) u86 86) u124 124),Z1837,Z1837⟩,⟨Z2481,(R Z6288 u16 16),Z2481,Z2481⟩⟩,⟨⟨(R Z379 u16 16),Z3399,(R Z7392 u16 16),(R Z379 u16 16)⟩,⟨(R u87 Z1200 87),(R (R Z4722 u60 60) u124 124),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1989,Z5410,Z1989,Z1989⟩,⟨(R u113 Z2617 113),Z6745,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z586 u16 16),Z3616,Z7646,(R Z586 u16 16)⟩,⟨(R u91 Z1403 91),Z4869,(R u91 Z1403 91),(R u91 Z1403 91)⟩,⟨Z2094,(R (R Z5758 u60 60) u124 124),Z2094,Z2094⟩,⟨(R Z2785 u86 86),(R Z6919 u16 16),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),(R u90 Z2982 90),Z7163,(R u65 Z127 65)⟩,⟨(R Z904 u26 26),Z3849,(R Z904 u26 26),(R Z904 u26 26)⟩,⟨(R u94 Z1663 94),(R (R Z5091 u78 78) u86 86),(R u94 Z1663 94),(R u94 Z1663 94)⟩,⟨(R u109 Z2317 109),(R Z6037 u16 16),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z265,Z3293,(R Z7332 u16 16),Z265⟩,⟨Z1050,(R (R (R Z4359 u60 60) u86 86) u124 124),Z1050,Z1050⟩,⟨Z1875,Z5290,Z1875,Z1875⟩,⟨(R u113 Z2506 113),Z6372,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z398,Z3460,Z7419,Z398⟩,⟨(R Z1226 u23 23),Z4749,(R Z1226 u23 23),(R Z1226 u23 23)⟩,⟨Z2022,(R Z5482 u86 86),Z2022,Z2022⟩,⟨Z2670,Z6779,Z2670,Z2670⟩⟩,⟨⟨Z615,Z3665,Z7744,Z615⟩,⟨(R u91 (R u90 Z1441 90) 91),(R (R Z4902 u60 60) u124 124),(R u91 (R u90 Z1441 90) 91),(R u91 (R u90 Z1441 90) 91)⟩,⟨Z2171,Z5789,Z2171,Z2171⟩,⟨(R u87 Z2820 87),Z6940,(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z2856,Z7012,(R u65 Z19 65)⟩,⟨(R (R Z694 u16 16) u30 30),Z3716,Z7837,(R (R Z694 u16 16) u30 30)⟩,⟨(R u94 Z1499 94),(R Z4961 u86 86),(R u94 Z1499 94),(R u94 Z1499 94)⟩,⟨(R u43 Z2222 43),(R (R Z5832 u60 60) u124 124),(R u43 Z2222 43),(R u43 Z2222 43)⟩⟩,⟨⟨Z174,(R u45 Z3117 45),Z7196,Z174⟩,⟨(R u91 (R u87 Z980 87) 91),Z4010,(R u91 (R u87 Z980 87) 91),(R u91 (R u87 Z980 87) 91)⟩,⟨Z1755,(R (R (R Z5169 u60 60) u78 78) u124 124),Z1755,Z1755⟩,⟨(R u45 Z2338 45),Z6140,(R u45 Z2338 45),(R u45 Z2338 45)⟩⟩,⟨⟨(R u87 Z329 87),Z3322,(R Z7355 u16 16),(R u87 Z329 87)⟩,⟨(R Z1117 u30 30),(R (R Z4610 u60 60) u124 124),(R Z1117 u30 30),(R Z1117 u30 30)⟩,⟨(R u109 Z1930 109),Z5369,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u49 Z2528 49),Z6540,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R Z484 u26 26),Z3521,Z7477,(R Z484 u26 26)⟩,⟨(R u90 Z1286 90),Z4788,(R u90 Z1286 90),(R u90 Z1286 90)⟩,⟨Z2061,(R (R (R Z5507 u60 60) u86 86) u124 124),Z2061,Z2061⟩,⟨(R u113 Z2719 113),Z6842,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z2880,(R Z7055 u16 16),(R u1 Z38 1)⟩,⟨Z776,Z3767,Z776,Z776⟩,⟨Z1602,(R (R Z5039 u60 60) u124 124),Z1602,Z1602⟩,⟨(R u107 Z2239 107),Z5855,(R u107 Z2239 107),(R u107 Z2239 107)⟩⟩,⟨⟨Z190,(R (R Z3180 u30 30) u64 64),(R Z7300 u16 16),Z190⟩,⟨Z1004,(R (R (R Z4179 u60 60) u78 78) u124 124),Z1004,Z1004⟩,⟨Z1784,(R (R (R Z5191 u60 60) u78 78) u124 124),Z1784,Z1784⟩,⟨Z2435,(R Z6252 u16 16),Z2435,Z2435⟩⟩,⟨⟨Z354,Z3378,(R Z7380 u16 16),Z354⟩,⟨(R u87 Z1188 87),Z4689,(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨Z1968,(R (R Z5394 u60 60) u124 124),Z1968,Z1968⟩,⟨Z2575,Z6696,Z2575,Z2575⟩⟩,⟨⟨(R u107 Z542 107),Z3583,Z7576,(R u107 Z542 107)⟩,⟨(R u90 Z1349 90),Z4851,(R u90 Z1349 90),(R u90 Z1349 90)⟩,⟨Z2082,Z5742,Z2082,Z2082⟩,⟨Z2757,Z6887,Z2757,Z2757⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),(R u113 Z2934 113),Z7080,(R u65 Z70 65)⟩,⟨(R Z829 u78 78),Z3823,(R Z829 u78 78),(R Z829 u78 78)⟩,⟨(R u87 Z1618 87),(R Z5066 u78 78),(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R Z2294 u124 124),(R Z5968 u16 16),(R Z2294 u124 124),(R Z2294 u124 124)⟩⟩,⟨⟨(R u65 Z233 65),(R Z3235 u64 64),(R (R Z7319 u16 16) u64 64),(R u65 Z233 65)⟩,⟨Z1028,(R (R Z4301 u60 60) u124 124),Z1028,Z1028⟩,⟨Z1853,Z5260,Z1853,Z1853⟩,⟨Z2485,Z6296,Z2485,Z2485⟩⟩,⟨⟨Z384,Z3420,(R (R Z7396 u16 16) u64 64),Z384⟩,⟨Z1214,(R (R Z4727 u60 60) u124 124),Z1214,Z1214⟩,⟨Z1993,(R Z5455 u86 86),Z1993,Z1993⟩,⟨Z2640,(R Z6765 u16 16),Z2640,Z2640⟩⟩,⟨⟨(R Z591 u16 16),Z3620,Z7663,(R Z591 u16 16)⟩,⟨(R u91 Z1409 91),Z4879,(R u91 Z1409 91),(R u91 Z1409 91)⟩,⟨Z2098,Z5766,Z2098,Z2098⟩,⟨Z2790,(R Z6924 u16 16),Z2790,Z2790⟩⟩⟩,⟨⟨⟨Z147,(R u90 Z2992 90),(R Z7173 u16 16),Z147⟩,⟨(R Z908 u26 26),Z3866,(R Z908 u26 26),(R Z908 u26 26)⟩,⟨(R u94 Z1667 94),(R (R Z5098 u78 78) u86 86),(R u94 Z1667 94),(R u94 Z1667 94)⟩,⟨(R u109 Z2322 109),Z6053,(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z286,Z3300,(R Z7337 u16 16),Z286⟩,⟨Z1067,(R Z4367 u86 86),Z1067,Z1067⟩,⟨Z1880,Z5298,Z1880,Z1880⟩,⟨(R u113 Z2510 113),Z6428,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨Z403,Z3465,Z7424,Z403⟩,⟨(R u87 Z1235 87),(R (R Z4753 u78 78) u86 86),(R u87 Z1235 87),(R u87 Z1235 87)⟩,⟨Z2044,(R Z5487 u86 86),Z2044,Z2044⟩,⟨Z2677,Z6788,Z2677,Z2677⟩⟩,⟨⟨(R u45 Z622 45),Z3672,(R Z7765 u64 64),(R u45 Z622 45)⟩,⟨(R u91 Z1447 91),(R Z4913 u78 78),(R u91 Z1447 91),(R u91 Z1447 91)⟩,⟨Z2177,Z5798,Z2177,Z2177⟩,⟨Z2827,(R Z6945 u64 64),Z2827,Z2827⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z2864 u64 64),Z7022,(R u65 Z23 65)⟩,⟨Z724,Z3735,Z724,Z724⟩,⟨(R u94 (R u90 Z1546 90) 94),(R (R Z5009 u60 60) u124 124),(R u94 (R u90 Z1546 90) 94),(R u94 (R u90 Z1546 90) 94)⟩,⟨(R u107 Z2226 107),Z5837,(R u107 Z2226 107),(R u107 Z2226 107)⟩⟩,⟨⟨Z178,(R u109 Z3137 109),Z7234,Z178⟩,⟨Z992,(R (R Z4039 u60 60) u124 124),Z992,Z992⟩,⟨Z1770,(R Z5174 u78 78),Z1770,Z1770⟩,⟨(R u109 Z2358 109),(R Z6170 u16 16),(R u109 Z2358 109),(R u109 Z2358 109)⟩⟩,⟨⟨Z333,Z3326,(R Z7360 u16 16),Z333⟩,⟨(R u87 Z1176 87),(R (R Z4640 u60 60) u124 124),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z1944,Z5373,Z1944,Z1944⟩,⟨(R u49 Z2532 49),Z6556,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨(R u90 Z499 90),Z3531,Z7483,(R u90 Z499 90)⟩,⟨(R u94 (R u90 Z1334 90) 94),(R (R Z4796 u60 60) u124 124),(R u94 (R u90 Z1334 90) 94),(R u94 (R u90 Z1334 90) 94)⟩,⟨Z2065,Z5713,Z2065,Z2065⟩,⟨Z2731,(R Z6862 u64 64),Z2731,Z2731⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z2885,(R Z7063 u16 16),(R u1 Z42 1)⟩,⟨Z811,Z3793,Z811,Z811⟩,⟨(R u87 Z1606 87),Z5045,(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u43 Z2243 43),Z5859,(R u43 Z2243 43),(R u43 Z2243 43)⟩⟩,⟨⟨Z194,(R (R Z3184 u30 30) u64 64),(R Z7304 u16 16),Z194⟩,⟨Z1008,Z4192,Z1008,Z1008⟩,⟨(R u43 Z1801 43),Z5201,(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R (R Z2459 u16 16) u64 64),(R Z6264 u16 16),(R (R Z2459 u16 16) u64 64),(R (R Z2459 u16 16) u64 64)⟩⟩,⟨⟨Z363,Z3385,(R Z7384 u16 16),Z363⟩,⟨(R u87 Z1192 87),(R (R Z4697 u60 60) u124 124),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z1979,Z5399,Z1979,Z1979⟩,⟨(R u49 Z2579 49),Z6716,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R u107 Z551 107),Z3591,Z7618,(R u107 Z551 107)⟩,⟨(R u90 Z1353 90),Z4860,(R u90 Z1353 90),(R u90 Z1353 90)⟩,⟨Z2086,(R (R Z5747 u60 60) u124 124),Z2086,Z2086⟩,⟨Z2771,Z6897,Z2771,Z2771⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z2952,Z7101,(R u1 Z89 1)⟩,⟨(R u49 (R u1 Z850 1) 49),Z3829,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨(R (R (R Z1648 u16 16) u30 30) u64 64),(R Z5080 u78 78),(R (R (R Z1648 u16 16) u30 30) u64 64),(R (R (R Z1648 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2309 45),Z5984,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z247,Z3242,(R Z7324 u16 16),Z247⟩,⟨Z1033,Z4312,Z1033,Z1033⟩,⟨Z1861,Z5266,Z1861,Z1861⟩,⟨(R u49 Z2492 49),Z6320,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z390,Z3434,Z7405,Z390⟩,⟨Z1218,(R Z4736 u86 86),Z1218,Z1218⟩,⟨Z1999,(R Z5459 u86 86),Z1999,Z1999⟩,⟨(R Z2650 u60 60),(R Z6769 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z603,Z3637,(R Z7677 u64 64),Z603⟩,⟨Z1413,Z4884,Z1413,Z1413⟩,⟨(R u45 (R u43 Z2103 43) 45),Z5775,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2804,(R Z6928 u16 16),Z2804,Z2804⟩⟩⟩,⟨⟨⟨Z158,(R u43 Z3016 43),(R Z7177 u16 16),Z158⟩,⟨(R Z932 u86 86),Z3875,(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1671,(R Z5140 u78 78),Z1671,Z1671⟩,⟨(R u109 Z2326 109),Z6072,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),Z3310,(R Z7341 u16 16),(R (R Z297 u78 78) u86 86)⟩,⟨(R Z1093 u86 86),(R (R Z4541 u60 60) u124 124),(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨Z1885,Z5302,Z1885,Z1885⟩,⟨(R u113 Z2514 113),Z6464,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u1 Z408 1),Z3491,Z7432,(R u1 Z408 1)⟩,⟨Z1245,(R Z4761 u78 78),Z1245,Z1245⟩,⟨Z2049,(R Z5492 u86 86),Z2049,Z2049⟩,⟨Z2681,Z6796,Z2681,Z2681⟩⟩,⟨⟨(R u45 Z631 45),Z3682,Z7805,(R u45 Z631 45)⟩,⟨Z1466,(R Z4922 u86 86),Z1466,Z1466⟩,⟨Z2203,Z5805,Z2203,Z2203⟩,⟨(R u87 Z2831 87),Z6963,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z2843,Z6972,(R u1 Z6 1)⟩,⟨(R u109 Z660 109),Z3691,Z7819,(R u109 Z660 109)⟩,⟨(R Z1487 u30 30),Z4942,(R Z1487 u30 30),(R Z1487 u30 30)⟩,⟨(R u43 Z2212 43),(R (R Z5815 u60 60) u124 124),(R u43 Z2212 43),(R u43 Z2212 43)⟩⟩,⟨⟨Z163,(R u107 (R u91 Z3044 91) 107),(R Z7183 u16 16),Z163⟩,⟨(R Z960 u27 27),Z3880,(R Z960 u27 27),(R Z960 u27 27)⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5151 u78 78),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u45 Z2331 45),(R Z6108 u16 16),(R u45 Z2331 45),(R u45 Z2331 45)⟩⟩,⟨⟨Z307,(R Z3315 u124 124),(R Z7347 u16 16),Z307⟩,⟨Z1102,Z4566,Z1102,Z1102⟩,⟨Z1890,(R (R Z5310 u60 60) u124 124),Z1890,Z1890⟩,⟨(R u113 Z2521 113),Z6476,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨Z459,Z3500,Z7449,Z459⟩,⟨(R (R Z1275 u26 26) u27 27),(R Z4767 u78 78),(R (R Z1275 u26 26) u27 27),(R (R Z1275 u26 26) u27 27)⟩,⟨Z2054,(R Z5498 u86 86),Z2054,Z2054⟩,⟨(R u49 Z2694 49),Z6812,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z2871,Z7032,(R u65 Z29 65)⟩,⟨Z750,Z3759,Z750,Z750⟩,⟨Z1572,Z5024,Z1572,Z1572⟩,⟨(R u107 Z2232 107),Z5842,(R u107 Z2232 107),(R u107 Z2232 107)⟩⟩,⟨⟨Z183,(R u109 Z3147 109),Z7279,Z183⟩,⟨Z997,(R (R Z4111 u60 60) u124 124),Z997,Z997⟩,⟨Z1776,(R (R (R Z5180 u60 60) u78 78) u124 124),Z1776,Z1776⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6234 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩⟩,⟨⟨Z341,Z3351,(R Z7373 u16 16),Z341⟩,⟨(R u87 Z1181 87),Z4677,(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z1956,Z5380,Z1956,Z1956⟩,⟨(R u113 Z2553 113),Z6620,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z512,Z3555,Z7526,Z512⟩,⟨(R u94 (R u90 Z1340 90) 94),(R Z4805 u86 86),(R u94 (R u90 Z1340 90) 94),(R u94 (R u90 Z1340 90) 94)⟩,⟨Z2072,Z5730,Z2072,Z2072⟩,⟨Z2748,Z6871,Z2748,Z2748⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z2891,Z7069,(R u65 Z63 65)⟩,⟨Z822,Z3810,Z822,Z822⟩,⟨(R u91 Z1611 91),Z5052,(R u91 Z1611 91),(R u91 Z1611 91)⟩,⟨(R u43 Z2251 43),(R (R Z5866 u60 60) u124 124),(R u43 Z2251 43),(R u43 Z2251 43)⟩⟩,⟨⟨(R u1 Z213 1),(R u94 Z3200 94),(R Z7309 u16 16),(R u1 Z213 1)⟩,⟨Z1019,Z4246,Z1019,Z1019⟩,⟨(R u107 Z1827 107),(R Z5214 u86 86),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2478,(R Z6278 u16 16),Z2478,Z2478⟩⟩,⟨⟨(R Z375 u16 16),Z3394,(R Z7389 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1197 87),(R (R Z4710 u60 60) u124 124),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z1986,Z5406,Z1986,Z1986⟩,⟨(R u113 Z2605 113),(R Z6730 u64 64),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z565,Z3613,Z7635,Z565⟩,⟨(R u91 Z1394 91),Z4866,(R u91 Z1394 91),(R u91 Z1394 91)⟩,⟨Z2091,Z5754,Z2091,Z2091⟩,⟨(R Z2782 u86 86),Z6913,(R Z2782 u86 86),(R Z2782 u86 86)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z2972 u26 26) u60 60),Z7158,(R u65 Z117 65)⟩,⟨Z883,Z3845,Z883,Z883⟩,⟨(R u94 Z1654 94),(R (R (R Z5085 u60 60) u78 78) u124 124),(R u94 Z1654 94),(R u94 Z1654 94)⟩,⟨(R u109 Z2314 109),(R Z6026 u64 64),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z261,Z3262,(R Z7329 u16 16),Z261⟩,⟨Z1040,(R Z4340 u86 86),Z1040,Z1040⟩,⟨Z1869,(R (R Z5282 u60 60) u124 124),Z1869,Z1869⟩,⟨(R u49 Z2500 49),(R Z6348 u64 64),(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z395,Z3455,Z7413,Z395⟩,⟨(R Z1223 u23 23),Z4746,(R Z1223 u23 23),(R Z1223 u23 23)⟩,⟨Z2018,(R (R (R Z5470 u60 60) u86 86) u124 124),Z2018,Z2018⟩,⟨Z2660,(R Z6776 u16 16),Z2660,Z2660⟩⟩,⟨⟨Z612,Z3654,(R Z7686 u64 64),Z612⟩,⟨(R (R (R Z1437 u26 26) u27 27) u60 60),(R (R Z4895 u60 60) u124 124),(R (R (R Z1437 u26 26) u27 27) u60 60),(R (R (R Z1437 u26 26) u27 27) u60 60)⟩,⟨(R u109 (R u107 Z2140 107) 109),Z5784,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u87 Z2817 87),Z6934,(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z2850,(R Z6981 u64 64),(R u1 Z12 1)⟩,⟨Z676,Z3712,(R Z7831 u64 64),Z676⟩,⟨(R u94 Z1494 94),Z4951,(R u94 Z1494 94),(R u94 Z1494 94)⟩,⟨(R u43 Z2217 43),Z5827,(R u43 Z2217 43),(R u43 Z2217 43)⟩⟩,⟨⟨Z167,(R u45 Z3111 45),(R (R Z7187 u16 16) u64 64),Z167⟩,⟨(R u91 Z970 91),Z3885,(R u91 Z970 91),(R u91 Z970 91)⟩,⟨Z1742,(R Z5163 u78 78),Z1742,Z1742⟩,⟨(R u45 Z2335 45),Z6120,(R u45 Z2335 45),(R u45 Z2335 45)⟩⟩,⟨⟨(R Z321 u23 23),Z3319,(R Z7351 u16 16),(R Z321 u23 23)⟩,⟨Z1111,(R (R Z4580 u60 60) u124 124),Z1111,Z1111⟩,⟨(R u109 Z1918 109),Z5365,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u49 Z2525 49),(R Z6489 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z472,Z3506,Z7474,Z472⟩,⟨(R u91 (R u90 Z1281 90) 91),Z4777,(R u91 (R u90 Z1281 90) 91),(R u91 (R u90 Z1281 90) 91)⟩,⟨Z2058,(R Z5504 u86 86),Z2058,Z2058⟩,⟨(R u113 Z2713 113),Z6825,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩⟩,⟨⟨⟨Z35,Z2877,Z7050,Z35⟩,⟨Z773,Z3763,Z773,Z773⟩,⟨Z1588,Z5034,Z1588,Z1588⟩,⟨(R u107 Z2236 107),(R (R Z5851 u60 60) u124 124),(R u107 Z2236 107),(R u107 Z2236 107)⟩⟩,⟨⟨Z187,Z3158,(R Z7296 u16 16),Z187⟩,⟨Z1001,(R Z4150 u78 78),Z1001,Z1001⟩,⟨Z1780,(R Z5188 u78 78),Z1780,Z1780⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z6244 u16 16),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩⟩,⟨⟨(R u87 Z346 87),Z3359,(R Z7377 u16 16),(R u87 Z346 87)⟩,⟨(R u87 Z1185 87),(R (R Z4683 u60 60) u124 124),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨Z1965,Z5390,Z1965,Z1965⟩,⟨(R u113 Z2557 113),(R Z6649 u64 64),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨(R u43 Z525 43),Z3561,Z7570,(R u43 Z525 43)⟩,⟨(R u94 (R u90 Z1345 90) 94),(R Z4811 u86 86),(R u94 (R u90 Z1345 90) 94),(R u94 (R u90 Z1345 90) 94)⟩,⟨Z2079,Z5739,Z2079,Z2079⟩,⟨Z2754,(R Z6882 u64 64),Z2754,Z2754⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),(R u49 Z2902 49),Z7077,(R u65 Z67 65)⟩,⟨(R Z826 u78 78),Z3817,(R Z826 u78 78),(R Z826 u78 78)⟩,⟨(R u91 (R u87 Z1615 87) 91),(R (R Z5058 u78 78) u86 86),(R u91 (R u87 Z1615 87) 91),(R u91 (R u87 Z1615 87) 91)⟩,⟨(R u107 Z2273 107),(R (R Z5872 u60 60) u124 124),(R u107 Z2273 107),(R u107 Z2273 107)⟩⟩,⟨⟨(R u65 Z227 65),Z3211,(R Z7316 u16 16),(R u65 Z227 65)⟩,⟨Z1024,Z4275,Z1024,Z1024⟩,⟨Z1841,(R Z5220 u86 86),Z1841,Z1841⟩,⟨Z2482,(R (R Z6289 u16 16) u64 64),Z2482,Z2482⟩⟩,⟨⟨Z380,Z3412,(R Z7393 u16 16),Z380⟩,⟨Z1201,(R (R Z4724 u60 60) u124 124),Z1201,Z1201⟩,⟨Z1990,(R (R Z5412 u60 60) u124 124),Z1990,Z1990⟩,⟨Z2628,(R Z6748 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R Z587 u16 16),Z3617,Z7647,(R Z587 u16 16)⟩,⟨(R u91 Z1404 91),Z4872,(R u91 Z1404 91),(R u91 Z1404 91)⟩,⟨Z2095,Z5760,Z2095,Z2095⟩,⟨(R Z2786 u86 86),(R Z6920 u16 16),(R Z2786 u86 86),(R Z2786 u86 86)⟩⟩⟩,⟨⟨⟨Z139,Z2989,Z7164,Z139⟩,⟨(R Z905 u26 26),Z3852,(R Z905 u26 26),(R Z905 u26 26)⟩,⟨(R u94 Z1664 94),(R (R Z5094 u78 78) u86 86),(R u94 Z1664 94),(R u94 Z1664 94)⟩,⟨(R u109 Z2319 109),(R Z6040 u16 16),(R u109 Z2319 109),(R u109 Z2319 109)⟩⟩,⟨⟨Z267,Z3294,(R Z7333 u16 16),Z267⟩,⟨(R Z1063 u23 23),(R (R (R Z4360 u60 60) u86 86) u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1876,Z5292,Z1876,Z1876⟩,⟨(R u113 Z2507 113),(R Z6400 u64 64),(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z399,Z3462,Z7420,Z399⟩,⟨(R u87 Z1232 87),Z4750,(R u87 Z1232 87),(R u87 Z1232 87)⟩,⟨Z2032,(R Z5484 u86 86),Z2032,Z2032⟩,⟨Z2673,Z6781,Z2673,Z2673⟩⟩,⟨⟨Z616,Z3668,(R Z7747 u64 64),Z616⟩,⟨(R u91 (R u90 Z1442 90) 91),Z4903,(R u91 (R u90 Z1442 90) 91),(R u91 (R u90 Z1442 90) 91)⟩,⟨Z2173,Z5792,Z2173,Z2173⟩,⟨Z2821,Z6941,Z2821,Z2821⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z2859,(R Z7015 u64 64),(R u65 Z20 65)⟩,⟨(R (R Z695 u16 16) u30 30),Z3719,Z7838,(R (R Z695 u16 16) u30 30)⟩,⟨(R u94 Z1500 94),(R (R (R Z4963 u60 60) u86 86) u124 124),(R u94 Z1500 94),(R u94 Z1500 94)⟩,⟨(R u43 Z2223 43),Z5833,(R u43 Z2223 43),(R u43 Z2223 43)⟩⟩,⟨⟨Z175,(R u45 Z3119 45),Z7198,Z175⟩,⟨Z989,Z4012,Z989,Z989⟩,⟨Z1756,(R Z5170 u78 78),Z1756,Z1756⟩,⟨(R u45 Z2339 45),Z6152,(R u45 Z2339 45),(R u45 Z2339 45)⟩⟩,⟨⟨Z330,Z3323,(R Z7356 u16 16),Z330⟩,⟨(R Z1119 u30 30),(R (R Z4612 u60 60) u124 124),(R Z1119 u30 30),(R Z1119 u30 30)⟩,⟨(R u109 Z1931 109),(R (R Z5370 u60 60) u124 124),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u49 Z2529 49),Z6544,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u90 Z488 90),Z3522,(R Z7478 u64 64),(R u90 Z488 90)⟩,⟨(R u90 Z1287 90),Z4789,(R u90 Z1287 90),(R u90 Z1287 90)⟩,⟨Z2062,(R Z5508 u86 86),Z2062,Z2062⟩,⟨(R u113 Z2720 113),Z6843,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z2881,(R Z7056 u16 16),(R u1 Z39 1)⟩,⟨Z808,Z3769,Z808,Z808⟩,⟨(R u91 (R u87 Z1603 87) 91),Z5041,(R u91 (R u87 Z1603 87) 91),(R u91 (R u87 Z1603 87) 91)⟩,⟨(R u107 Z2240 107),Z5856,(R u107 Z2240 107),(R u107 Z2240 107)⟩⟩,⟨⟨Z191,(R (R Z3181 u30 30) u64 64),(R Z7301 u16 16),Z191⟩,⟨Z1005,(R (R (R Z4180 u60 60) u78 78) u124 124),Z1005,Z1005⟩,⟨(R u43 Z1789 43),(R Z5192 u78 78),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R Z2456 u64 64),(R Z6254 u16 16),(R Z2456 u64 64),(R Z2456 u64 64)⟩⟩,⟨⟨Z356,Z3380,(R Z7381 u16 16),Z356⟩,⟨(R u87 Z1189 87),Z4691,(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1969,Z5395,Z1969,Z1969⟩,⟨(R u49 Z2576 49),(R Z6708 u64 64),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨(R u107 Z545 107),Z3585,(R Z7577 u64 64),(R u107 Z545 107)⟩,⟨(R u94 (R u90 Z1350 90) 94),(R (R Z4856 u60 60) u124 124),(R u94 (R u90 Z1350 90) 94),(R u94 (R u90 Z1350 90) 94)⟩,⟨Z2083,Z5743,Z2083,Z2083⟩,⟨Z2762,Z6888,Z2762,Z2762⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),(R u113 Z2937 113),Z7089,(R u65 Z71 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z3825,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1625,(R Z5069 u78 78),Z1625,Z1625⟩,⟨(R u45 Z2299 45),Z5972,(R u45 Z2299 45),(R u45 Z2299 45)⟩⟩,⟨⟨(R u65 Z237 65),(R Z3236 u64 64),(R Z7320 u16 16),(R u65 Z237 65)⟩,⟨Z1030,(R (R Z4302 u60 60) u124 124),Z1030,Z1030⟩,⟨Z1856,Z5262,Z1856,Z1856⟩,⟨Z2486,Z6300,Z2486,Z2486⟩⟩,⟨⟨Z385,Z3424,(R (R Z7397 u16 16) u64 64),Z385⟩,⟨Z1215,(R (R Z4728 u60 60) u124 124),Z1215,Z1215⟩,⟨Z1994,(R Z5456 u86 86),Z1994,Z1994⟩,⟨Z2641,(R Z6766 u16 16),Z2641,Z2641⟩⟩,⟨⟨Z593,Z3632,(R Z7666 u64 64),Z593⟩,⟨(R u91 Z1410 91),(R (R Z4880 u60 60) u124 124),(R u91 Z1410 91),(R u91 Z1410 91)⟩,⟨Z2099,Z5768,Z2099,Z2099⟩,⟨Z2793,(R Z6925 u16 16),Z2793,Z2793⟩⟩⟩,⟨⟨⟨Z149,(R Z2993 u124 124),(R Z7174 u16 16),Z149⟩,⟨(R u90 Z923 90),Z3868,(R u90 Z923 90),(R u90 Z923 90)⟩,⟨Z1668,(R (R (R (R Z5099 u60 60) u78 78) u86 86) u124 124),Z1668,Z1668⟩,⟨(R u109 Z2323 109),Z6056,(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),Z3304,(R Z7338 u16 16),(R (R Z294 u78 78) u86 86)⟩,⟨(R Z1068 u23 23),(R Z4368 u86 86),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1882,Z5299,Z1882,Z1882⟩,⟨(R u113 Z2511 113),Z6440,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z404,Z3467,Z7426,Z404⟩,⟨(R u87 Z1236 87),(R Z4757 u78 78),(R u87 Z1236 87),(R u87 Z1236 87)⟩,⟨Z2046,(R Z5489 u86 86),Z2046,Z2046⟩,⟨(R Z2678 u124 124),Z6790,(R Z2678 u124 124),(R Z2678 u124 124)⟩⟩,⟨⟨(R u45 Z625 45),Z3675,Z7799,(R u45 Z625 45)⟩,⟨(R u90 Z1450 90),(R Z4917 u78 78),(R u90 Z1450 90),(R u90 Z1450 90)⟩,⟨Z2178,(R (R Z5799 u60 60) u124 124),Z2178,Z2178⟩,⟨(R u87 Z2828 87),Z6953,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),(R Z2865 u64 64),Z7023,(R u65 Z24 65)⟩,⟨(R Z746 u16 16),Z3739,(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u94 Z1549 94),Z5010,(R u94 Z1549 94),(R u94 Z1549 94)⟩,⟨(R u107 Z2227 107),Z5838,(R u107 Z2227 107),(R u107 Z2227 107)⟩⟩,⟨⟨Z179,(R u109 Z3139 109),(R Z7237 u64 64),Z179⟩,⟨Z993,(R (R Z4040 u60 60) u124 124),Z993,Z993⟩,⟨Z1771,(R (R (R Z5175 u60 60) u78 78) u124 124),Z1771,Z1771⟩,⟨(R u109 Z2360 109),(R Z6172 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨(R u87 Z334 87),Z3327,(R (R Z7361 u16 16) u64 64),(R u87 Z334 87)⟩,⟨(R u87 Z1177 87),(R (R Z4662 u60 60) u124 124),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z1949,Z5374,Z1949,Z1949⟩,⟨(R u113 Z2549 113),Z6564,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z500,Z3545,Z7484,Z500⟩,⟨(R u90 Z1336 90),Z4797,(R u90 Z1336 90),(R u90 Z1336 90)⟩,⟨Z2066,(R (R Z5714 u60 60) u124 124),Z2066,Z2066⟩,⟨Z2734,Z6863,Z2734,Z2734⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z2886,(R Z7064 u16 16),(R u1 Z43 1)⟩,⟨Z812,Z3794,Z812,Z812⟩,⟨(R u87 Z1607 87),Z5046,(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u43 Z2244 43),(R (R Z5860 u60 60) u124 124),(R u43 Z2244 43),(R u43 Z2244 43)⟩⟩,⟨⟨(R u1 Z195 1),(R u94 Z3188 94),(R Z7305 u16 16),(R u1 Z195 1)⟩,⟨Z1009,(R (R Z4241 u60 60) u124 124),Z1009,Z1009⟩,⟨(R u43 Z1802 43),(R (R Z5205 u60 60) u124 124),(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R (R Z2460 u16 16) u64 64),(R Z6265 u16 16),(R (R Z2460 u16 16) u64 64),(R (R Z2460 u16 16) u64 64)⟩⟩,⟨⟨Z365,Z3388,(R Z7385 u16 16),Z365⟩,⟨(R u87 Z1193 87),(R (R Z4698 u60 60) u124 124),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1981,(R (R Z5400 u60 60) u124 124),Z1981,Z1981⟩,⟨(R u49 Z2588 49),Z6718,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u107 (R u91 Z554 91) 107),Z3594,Z7620,(R u107 (R u91 Z554 91) 107)⟩,⟨(R u90 Z1357 90),Z4861,(R u90 Z1357 90),(R u90 Z1357 90)⟩,⟨Z2087,Z5749,Z2087,Z2087⟩,⟨Z2772,Z6898,Z2772,Z2772⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z2963,Z7102,(R u1 Z91 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z3830,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R (R Z1649 u16 16) u30 30) u64 64),(R Z5081 u78 78),(R (R (R Z1649 u16 16) u30 30) u64 64),(R (R (R Z1649 u16 16) u30 30) u64 64)⟩,⟨(R u45 Z2310 45),Z5992,(R u45 Z2310 45),(R u45 Z2310 45)⟩⟩,⟨⟨Z249,Z3246,(R Z7325 u16 16),Z249⟩,⟨Z1034,(R Z4326 u86 86),Z1034,Z1034⟩,⟨Z1862,Z5268,Z1862,Z1862⟩,⟨(R u49 Z2493 49),Z6324,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z391,Z3439,Z7406,Z391⟩,⟨Z1219,Z4741,Z1219,Z1219⟩,⟨Z2000,(R Z5460 u86 86),Z2000,Z2000⟩,⟨Z2651,(R Z6772 u16 16),Z2651,Z2651⟩⟩,⟨⟨Z605,Z3639,Z7678,Z605⟩,⟨Z1430,Z4885,Z1430,Z1430⟩,⟨(R u45 (R u43 Z2114 43) 45),(R (R Z5776 u60 60) u124 124),(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,⟨(R Z2809 u23 23),(R Z6929 u16 16),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩⟩,⟨⟨⟨Z159,(R (R Z3021 u27 27) u60 60),(R Z7178 u16 16),Z159⟩,⟨Z936,Z3876,Z936,Z936⟩,⟨Z1676,(R Z5144 u78 78),Z1676,Z1676⟩,⟨(R u109 Z2327 109),Z6073,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R Z3311 u124 124),(R (R Z7342 u16 16) u64 64),(R (R Z298 u78 78) u86 86)⟩,⟨Z1096,(R (R Z4542 u60 60) u124 124),Z1096,Z1096⟩,⟨Z1886,(R (R Z5304 u60 60) u124 124),Z1886,Z1886⟩,⟨(R u113 Z2515 113),Z6466,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z414 1),Z3493,(R Z7433 u64 64),(R u1 Z414 1)⟩,⟨Z1246,(R Z4763 u78 78),Z1246,Z1246⟩,⟨Z2050,(R Z5493 u86 86),Z2050,Z2050⟩,⟨(R u49 Z2682 49),Z6800,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u45 Z633 45),Z3683,Z7808,(R u45 Z633 45)⟩,⟨Z1477,Z4926,Z1477,Z1477⟩,⟨Z2204,Z5806,Z2204,Z2204⟩,⟨(R u87 Z2833 87),Z6965,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p43199 ok43199)
