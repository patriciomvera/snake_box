import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1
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
private def s33306 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 16779231422) (lf 1071954575231483954) (lf 57349)) (node (lf 1946361873) (lf 6198790635077291409424) (lf 1946361873) (lf 1946361873)) (node (lf 35737953558553) (lf 9297942726354516951070) (lf 35737953558553) (lf 35737953558553)) (node (lf 1007699) (lf 1044951123436044330) (lf 1007699) (lf 1007699))) (node (node (lf 84122371432583) (lf 3309867) (lf 84122371432583) (lf 84122371432583)) (node (lf 31338833158153) (lf 9150666003643397701648) (lf 31338833158153) (lf 31338833158153)) (node (lf 35738356244527) (lf 9150539916047970631720) (lf 35738356244527) (lf 35738356244527)) (node (lf 7449927719) (lf 846751500763267080) (lf 7449927719) (lf 7449927719))) (node (node (lf 96216999387271) (lf 3473749) (lf 96216999387271) (lf 96216999387271)) (node (lf 61026049810471) (lf 1116976278525132824) (lf 61026049810471) (lf 61026049810471)) (node (lf 13490512007) (lf 9298113871936450363438) (lf 13490512007) (lf 13490512007)) (node (lf 16980517037) (lf 6272631656766815633428) (lf 16980517037) (lf 16980517037))) (node (node (lf 7822230218758660702340) (lf 107214463729692) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 33538930286643) (lf 1116991671687872540) (lf 33538930286643) (lf 33538930286643)) (node (lf 131405532684431) (lf 950349690455752712) (lf 131405532684431) (lf 131405532684431)) (node (lf 139104933028021) (lf 6567806593440074252326) (lf 139104933028021) (lf 139104933028021)))) (node (node (node (lf 1597587) (lf 3285391) (lf 8560172059089269456956) (lf 1597587)) (node (lf 88255274378863047984037892) (lf 1080943082922541072) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 94300641436780481642561560) (lf 864777994169171998) (lf 94300641436780481642561560) (lf 94300641436780481642561560)) (node (lf 14832804045) (lf 116012436832306) (lf 14832804045) (lf 14832804045))) (node (node (lf 7379454317793767399558) (lf 3506485) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 1400875) (lf 1116976278524887064) (lf 1400875) (lf 1400875)) (node (lf 12819226783) (lf 7379508371979579588652) (lf 12819226783) (lf 12819226783)) (node (lf 62129453998121) (lf 1098992667415445512) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 1140973581) (lf 3195235) (lf 1140973581) (lf 1140973581)) (node (lf 131403384938639) (lf 810734797835190300) (lf 131403384938639) (lf 131403384938639)) (node (lf 114912455598217) (lf 9150539922645040398388) (lf 114912455598217) (lf 114912455598217)) (node (lf 13503521126143666995246) (lf 846758097833033748) (lf 13503521126143666995246) (lf 13503521126143666995246))) (node (node (lf 6715326495144419672198) (lf 878301993499017246) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 33538661720085) (lf 138546787074076) (lf 33538661720085) (lf 33538661720085)) (node (lf 1080978823360118984) (lf 950352989393338382) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 7986896951) (lf 7231970444888118886438) (lf 7986896951) (lf 7986896951)))) (node (node (node (lf 13221568645) (lf 3293455) (lf 13221568645) (lf 13221568645)) (node (lf 30239724216359) (lf 6715371526736136437776) (lf 30239724216359) (lf 30239724216359)) (node (lf 35738222026797) (lf 8855355976573503766558) (lf 35738222026797) (lf 35738222026797)) (node (lf 1925349) (lf 950367286265937982) (lf 1925349) (lf 1925349))) (node (node (lf 1155085) (lf 3522875) (lf 1155085) (lf 1155085)) (node (lf 33538393350187) (lf 6715371531134182948888) (lf 33538393350187) (lf 33538393350187)) (node (lf 12953567420) (lf 1116987273641410604) (lf 12953567420) (lf 12953567420)) (node (lf 136904835899561) (lf 765688906225369100) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 114358941237388) (lf 3277173) (lf 114358941237388) (lf 114358941237388)) (node (lf 62125695688721) (lf 927833887449874460) (lf 62125695688721) (lf 62125695688721)) (node (lf 13893214411) (lf 1116998268757737530) (lf 13893214411) (lf 13893214411)) (node (lf 7584211049) (lf 747687701855387684) (lf 7584211049) (lf 7584211049))) (node (node (lf 2080612379) (lf 900827139401121836) (lf 2080612379) (lf 2080612379)) (node (lf 134702322458773) (lf 1135020364117164060) (lf 134702322458773) (lf 134702322458773)) (node (lf 134704738771093) (lf 1044951121959649300) (lf 134704738771093) (lf 134704738771093)) (node (lf 13872496543863466164280) (lf 9002812842170206535722) (lf 13872496543863466164280) (lf 13872496543863466164280)))) (node (node (node (lf 13355786375) (lf 3178789) (lf 13355786375) (lf 13355786375)) (node (lf 1035927981128999046) (lf 7084360451406527102992) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 68723570745373) (lf 783718698031890472) (lf 68723570745373) (lf 68723570745373)) (node (lf 6778560549) (lf 7010402333927667777544) (lf 6778560549) (lf 6778560549))) (node (node (lf 7527046280383705464964) (lf 3457353) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11611185293) (lf 9297933715856727310360) (lf 11611185293) (lf 11611185293)) (node (lf 97926681115941660810297348) (lf 9298276000423524368428) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1925291) (lf 936852085981806604) (lf 1925291) (lf 1925291))) (node (node (lf 46730922074117) (lf 878307490117713936) (lf 46730922074117) (lf 46730922074117)) (node (lf 1466419) (lf 810743593928343580) (lf 1466419) (lf 1466419)) (node (lf 14027432077) (lf 8855392024062220468288) (lf 14027432077) (lf 14027432077)) (node (lf 68727597867093) (lf 1098968476816900132) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10551816850382935736334) (lf 927848738507571264) (lf 10551816850382935736334) (lf 10551816850382935736334)) (node (lf 93696104730989123407855654) (lf 9297915704756752678942) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1777815) (lf 116009617260582) (lf 1777815) (lf 1777815)) (node (lf 2056435) (lf 1098976173398310960) (lf 2056435) (lf 2056435))))) (node (node (node (node (lf 548875) (lf 1024121) (lf 8781496953679609561138) (lf 548875)) (node (lf 4362280977) (lf 8855121781696298680336) (lf 4362280977) (lf 4362280977)) (node (lf 66524279136281) (lf 7379508364282998194206) (lf 66524279136281) (lf 66524279136281)) (node (lf 1558312546783019034) (lf 14160429104) (lf 1558312546783019034) (lf 1558312546783019034))) (node (node (lf 92918464454789) (lf 3522863) (lf 92918464454789) (lf 92918464454789)) (node (lf 57728186064937) (lf 756688302966538264) (lf 57728186064937) (lf 57728186064937)) (node (lf 34638576082975) (lf 9298275998224501112872) (lf 34638576082975) (lf 34638576082975)) (node (lf 16577798375) (lf 936846588155150344) (lf 16577798375) (lf 16577798375))) (node (node (lf 113811198713999) (lf 3408215) (lf 113811198713999) (lf 113811198713999)) (node (lf 61027123585063) (lf 7600923333064909127704) (lf 61027123585063) (lf 61027123585063)) (node (lf 1646665) (lf 7084369478396991160372) (lf 1646665) (lf 1646665)) (node (lf 15369609389) (lf 6936714443421567451156) (lf 15369609389) (lf 15369609389))) (node (node (lf 3691192343) (lf 105557613084700) (lf 3691192343) (lf 3691192343)) (node (lf 33538661834789) (lf 900819985864507420) (lf 33538661834789) (lf 33538661834789)) (node (lf 1071971074416623758) (lf 950357387037261832) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 139104664461525) (lf 801731996492890150) (lf 139104664461525) (lf 139104664461525)))) (node (node (node (lf 1409359877) (lf 3514795) (lf 8781695117560772362300) (lf 1409359877)) (node (lf 95119098552453) (lf 6346391609265000529936) (lf 95119098552453) (lf 95119098552453)) (node (lf 33539064487963) (lf 1116979577060016158) (lf 33539064487963) (lf 33539064487963)) (node (lf 843877) (lf 116011093688376) (lf 843877) (lf 843877))) (node (node (lf 2885787659) (lf 3424567) (lf 2885787659) (lf 2885787659)) (node (lf 90067113590792198824411146) (lf 6420178589958019465240) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 35738356260913) (lf 9150395803058917769260) (lf 35738356260913) (lf 35738356260913)) (node (lf 108807751456828358694338600) (lf 666609714423037964) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 3288473615) (lf 3178857) (lf 3288473615) (lf 3288473615)) (node (lf 1071952929991475342) (lf 900806791724777500) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 128107132035209) (lf 7379562420672666271798) (lf 128107132035209) (lf 128107132035209)) (node (lf 16175194343) (lf 936846588960456724) (lf 16175194343) (lf 16175194343))) (node (node (lf 31337759285257) (lf 927848736225869854) (lf 31337759285257) (lf 31337759285257)) (node (lf 93089501971846011145191444) (lf 954868679756480540) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 1080978823225868432) (lf 950363984509779982) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 16712130791) (lf 9002857875967457067046) (lf 16712130791) (lf 16712130791)))) (node (node (node (lf 11074183301) (lf 3293461) (lf 11074183301) (lf 11074183301)) (node (lf 88859811084653856798556166) (lf 9150341744470226436112) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 33539064504349) (lf 9150512888952648220702) (lf 33539064504349) (lf 33539064504349)) (node (lf 1990887) (lf 1044951125180874820) (lf 1990887) (lf 1990887))) (node (node (lf 42334217805837) (lf 3309885) (lf 42334217805837) (lf 42334217805837)) (node (lf 33538124898317) (lf 7822176175558769311768) (lf 33538124898317) (lf 33538124898317)) (node (lf 1581244) (lf 7822284272944942678060) (lf 1581244) (lf 1581244)) (node (lf 136904835670185) (lf 9002776796880513089548) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 3422724115) (lf 3375481) (lf 3422724115) (lf 3422724115)) (node (lf 62126769446957) (lf 1134999473395925020) (lf 62126769446957) (lf 62126769446957)) (node (lf 1679437) (lf 7600959383852160712768) (lf 1679437) (lf 1679437)) (node (lf 16175194345) (lf 765702099828031524) (lf 16175194345) (lf 16175194345))) (node (node (lf 10671579275) (lf 1135014320024813612) (lf 10671579275) (lf 10671579275)) (node (lf 1098977826827436180) (lf 1117024657037197340) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 8117540287063797563540) (lf 950352990869733412) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 136905708437736) (lf 114360618254378) (lf 136905708437736) (lf 136905708437736)))) (node (node (node (lf 11208417415) (lf 3309861) (lf 11208417415) (lf 11208417415)) (node (lf 31338833174565) (lf 1116971880478621712) (lf 31338833174565) (lf 31338833174565)) (node (lf 106115557138605) (lf 9150368779262130241576) (lf 106115557138605) (lf 106115557138605)) (node (lf 15638241445) (lf 6936714436824497684488) (lf 15638241445) (lf 15638241445))) (node (node (lf 1171471) (lf 3440973) (lf 1171471) (lf 1171471)) (node (lf 26941189349415) (lf 7084360455804573614104) (lf 26941189349415) (lf 26941189349415)) (node (lf 117111478853765) (lf 9150404811357684154414) (lf 117111478853765) (lf 117111478853765)) (node (lf 16846250155) (lf 9003056020057410568204) (lf 16846250155) (lf 16846250155))) (node (node (lf 83417800140907063963435012) (lf 878288798956634136) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 92487031319406406334308386) (lf 918829986595848220) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 8117504253868195217548) (lf 9298239982621621616704) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 112434676557187077582389300) (lf 9002812838871671652388) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 104464276209814) (lf 1116998268757762112) (lf 104464276209814) (lf 104464276209814)) (node (lf 105015642841239) (lf 774706001218994206) (lf 105015642841239) (lf 105015642841239)) (node (lf 2023623) (lf 1044951123167608870) (lf 2023623) (lf 2023623)) (node (lf 8389566525) (lf 134148203675696) (lf 8389566525) (lf 8389566525))))) (node (node (node (node (lf 1138821) (lf 991297) (lf 1044938474622779448) (lf 1138821)) (node (lf 303139) (lf 774698303697944592) (lf 303139) (lf 303139)) (node (lf 66524279119913) (lf 9150395795362336374814) (lf 66524279119913) (lf 66524279119913)) (node (lf 1810587) (lf 127557509644336) (lf 1810587) (lf 1810587))) (node (node (lf 92919001391241) (lf 3309873) (lf 92919001391241) (lf 92919001391241)) (node (lf 128104447402149) (lf 819738698689249304) (lf 128104447402149) (lf 128104447402149)) (node (lf 106115691372703) (lf 7084333445201925619756) (lf 106115691372703) (lf 106115691372703)) (node (lf 16040911047) (lf 1098953083654176776) (lf 16040911047) (lf 16040911047))) (node (node (lf 6420178585566483398790) (lf 3359067) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 105015105904807) (lf 9298023787849274884120) (lf 105015105904807) (lf 105015105904807)) (node (lf 1477220814650114056) (lf 7379562419573154644020) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 1080992568731861164) (lf 6936723450620822208532) (lf 1080992568731861164) (lf 1080992568731861164))) (node (node (lf 10671562903) (lf 116561319460892) (lf 10671562903) (lf 10671562903)) (node (lf 64324987412517) (lf 1080963973643681820) (lf 64324987412517) (lf 64324987412517)) (node (lf 114912858316945) (lf 950367282642059272) (lf 114912858316945) (lf 114912858316945)) (node (lf 9298276040563618513108) (lf 1044926379994775590) (lf 9298276040563618513108) (lf 9298276040563618513108)))) (node (node (node (lf 2483134469) (lf 3293449) (lf 2483134469) (lf 2483134469)) (node (lf 99517413499013) (lf 711647909854298128) (lf 99517413499013) (lf 99517413499013)) (node (lf 34638576115755) (lf 7600923336363444011038) (lf 34638576115755) (lf 34638576115755)) (node (lf 827427) (lf 127557509644344) (lf 827427) (lf 827427))) (node (node (lf 11476770955) (lf 3227961) (lf 11476770955) (lf 11476770955)) (node (lf 96218878664843) (lf 7084261376612771282968) (lf 96218878664843) (lf 96218878664843)) (node (lf 4362575929) (lf 7379517379178834346028) (lf 4362575929) (lf 4362575929)) (node (lf 132506789404873) (lf 6567779557548658819084) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 3288473609) (lf 3342697) (lf 3288473609) (lf 3288473609)) (node (lf 35737416622125) (lf 1116979577059786780) (lf 35737416622125) (lf 35737416622125)) (node (lf 8560226109437932765320) (lf 9150449851752004452406) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507191861423) (lf 114359141859348) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 119307280490633) (lf 1135014319085289502) (lf 119307280490633) (lf 119307280490633)) (node (lf 103915996995733) (lf 1117002666804314140) (lf 103915996995733) (lf 103915996995733)) (node (lf 1728707) (lf 950352989795991572) (lf 1728707) (lf 1728707)) (node (lf 2023655) (lf 846770192460939306) (lf 2023655) (lf 2023655)))) (node (node (node (lf 1105927) (lf 3473693) (lf 1105927) (lf 1105927)) (node (lf 127005338443943) (lf 6715389541134645952528) (lf 127005338443943) (lf 127005338443943)) (node (lf 68723570860061) (lf 9298113863140357341214) (lf 68723570860061) (lf 68723570860061)) (node (lf 1990851) (lf 1071984268823871592) (lf 1990851) (lf 1990851))) (node (node (lf 81000834017453136196747268) (lf 3178821) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 33538124849165) (lf 6715389545532692463640) (lf 33538124849165) (lf 33538124849165)) (node (lf 1630403) (lf 7822320301741961707564) (lf 1630403) (lf 1630403)) (node (lf 9150634525732254580904) (lf 1044912086343614476) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 62125695639569) (lf 94561892663324) (lf 62125695639569) (lf 62125695639569)) (node (lf 182524098199564) (lf 7600977398250670227520) (lf 182524098199564) (lf 182524098199564)) (node (lf 132507124957392) (lf 936842191987621924) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 33537051025421) (lf 1080971125033140276) (lf 33537051025421) (lf 33537051025421)) (node (lf 31339772796967) (lf 6420223629252828135454) (lf 31339772796967) (lf 31339772796967)) (node (lf 680007) (lf 950363985986175012) (lf 680007) (lf 680007)) (node (lf 136905574121688) (lf 936852087995072554) (lf 136905574121688) (lf 136905574121688)))) (node (node (node (lf 22541666164743) (lf 3227943) (lf 22541666164743) (lf 22541666164743)) (node (lf 26940786663433) (lf 7600923328666862616592) (lf 26940786663433) (lf 26940786663433)) (node (lf 105565801316524) (lf 819747495050919976) (lf 105565801316524) (lf 105565801316524)) (node (lf 16443547845) (lf 936839991085285384) (lf 16443547845) (lf 16443547845))) (node (node (lf 43433863536651) (lf 3408207) (lf 43433863536651) (lf 43433863536651)) (node (lf 34637904994343) (lf 9297969744653746339864) (lf 34637904994343) (lf 34637904994343)) (node (lf 7822338331541218279556) (lf 7527136368864564609070) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16175161517) (lf 6936741461720796839950) (lf 16175161517) (lf 16175161517))) (node (node (lf 99516071190675) (lf 107212584730648) (lf 99516071190675) (lf 99516071190675)) (node (lf 133602810945683) (lf 1135002771930857500) (lf 133602810945683) (lf 133602810945683)) (node (lf 1504245711217672206) (lf 9150666037728258162766) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 139104933028083) (lf 1098968476816965668) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 2080612377) (lf 1080976073842098252) (lf 2080612377) (lf 2080612377)) (node (lf 1107989974220161190) (lf 8855211861385427648542) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 14564368585) (lf 950357389318963242) (lf 14564368585) (lf 14564368585)) (node (lf 16980549821) (lf 1044938474622779440) (lf 16980549821) (lf 16980549821))))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 134154378182712) (lf 1204359)) (node (lf 1351717) (lf 79168729743376) (lf 1351717) (lf 1351717)) (node (lf 66524816023577) (lf 7822239229252087496734) (lf 66524816023577) (lf 66524816023577)) (node (lf 2056395) (lf 950362887414054962) (lf 2056395) (lf 2056395))) (node (node (lf 6198790635083801870468) (lf 3277107) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 127554691580068) (lf 918817891967795224) (lf 127554691580068) (lf 127554691580068)) (node (lf 12953575583) (lf 9297942734051098345516) (lf 12953575583) (lf 12953575583)) (node (lf 9076870068535266164902) (lf 936853185225015304) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 7600842271574581174406) (lf 3539291) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 131404458746027) (lf 9298275989428408090648) (lf 131404458746027) (lf 131404458746027)) (node (lf 128107132035271) (lf 8855301945472603127860) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 6936741465019331723284) (lf 1957999) (lf 1957999))) (node (node (lf 12282159251) (lf 878294296917508126) (lf 12282159251) (lf 12282159251)) (node (lf 64325524332597) (lf 112155286781980) (lf 64325524332597) (lf 64325524332597)) (node (lf 132505178579145) (lf 950352989259120652) (lf 132505178579145) (lf 132505178579145)) (node (lf 9298262528114529304756) (lf 114360349818918) (lf 9298262528114529304756) (lf 9298262528114529304756)))) (node (node (node (lf 4630814725) (lf 3260685) (lf 4630814725) (lf 4630814725)) (node (lf 1026915284316102788) (lf 9150296708473952649232) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 94905178124558541550600218) (lf 9298023791147809767454) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 942187) (lf 116012436914236) (lf 942187) (lf 942187))) (node (node (lf 13624270987) (lf 3391803) (lf 13624270987) (lf 13624270987)) (node (lf 128654404575370) (lf 9297870665461944008728) (lf 128654404575370) (lf 128654404575370)) (node (lf 4362543153) (lf 9150404810258172526636) (lf 4362543153) (lf 4362543153)) (node (lf 136905372803301) (lf 9002749775282748817420) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 114908697043081) (lf 3482023) (lf 114908697043081) (lf 114908697043081)) (node (lf 26941189333009) (lf 810740295393411100) (lf 26941189333009) (lf 26941189333009)) (node (lf 1663051) (lf 918839882200645690) (lf 1663051) (lf 1663051)) (node (lf 16040911023) (lf 1098992668220751892) (lf 16040911023) (lf 16040911023))) (node (node (lf 972861642219094152) (lf 878297596391964716) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 134702322573461) (lf 1117004865827602460) (lf 134702322573461) (lf 134702322573461)) (node (lf 64327135043605) (lf 950362885400789012) (lf 64327135043605) (lf 64327135043605)) (node (lf 8121131113) (lf 1098971775351783466) (lf 8121131113) (lf 8121131113)))) (node (node (node (lf 79187223900077411688054791) (lf 3440927) (lf 79187223900077411688054791) (lf 79187223900077411688054791)) (node (lf 127005875298439) (lf 7084333429808762830864) (lf 127005875298439) (lf 127005875298439)) (node (lf 68723839311917) (lf 7084324435803647606824) (lf 68723839311917) (lf 68723839311917)) (node (lf 7047258181) (lf 936825697433911304) (lf 7047258181) (lf 7047258181))) (node (node (lf 112709673787525) (lf 3342661) (lf 112709673787525) (lf 112709673787525)) (node (lf 12684992683) (lf 7600833261072361553944) (lf 12684992683) (lf 12684992683)) (node (lf 55530505183301) (lf 9150539918246993887276) (lf 55530505183301) (lf 55530505183301)) (node (lf 7449960491) (lf 846753699786588172) (lf 7449960491) (lf 7449960491))) (node (node (lf 1220629) (lf 3383707) (lf 1220629) (lf 1220629)) (node (lf 91882494582086001678942224) (lf 954857684640038940) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 13758980237) (lf 9298077853035035983936) (lf 13758980237) (lf 13758980237)) (node (lf 16577880243) (lf 90163711967268) (lf 16577880243) (lf 16577880243))) (node (node (lf 33537050976269) (lf 131954482479162) (lf 33537050976269) (lf 33537050976269)) (node (lf 31339772698647) (lf 7084306415907579953182) (lf 31339772698647) (lf 31339772698647)) (node (lf 1540295949250248726) (lf 1098994318561935396) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 8255266875) (lf 936856486041649194) (lf 8255266875) (lf 8255266875)))) (node (node (node (lf 79791760533807327459983364) (lf 3162411) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 57727112241161) (lf 9298023783451228373008) (lf 57727112241161) (lf 57727112241161)) (node (lf 138551150149804) (lf 8855301938875533361192) (lf 138551150149804) (lf 138551150149804)) (node (lf 7449944167) (lf 6936741458422261956616) (lf 7449944167) (lf 7449944167))) (node (node (lf 87420906365067) (lf 3539279) (lf 87420906365067) (lf 87420906365067)) (node (lf 61027123601455) (lf 9297978751853001097240) (lf 61027123601455) (lf 61027123601455)) (node (lf 5302198343) (lf 9150449847353957941294) (lf 5302198343) (lf 5302198343)) (node (lf 16980517093) (lf 7231970431693979353102) (lf 16980517093) (lf 16980517093))) (node (node (lf 117110136316053) (lf 107212987154460) (lf 117110136316053) (lf 117110136316053)) (node (lf 1089971177462849682) (lf 918833285130780700) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 131405666967751) (lf 9298276022413756923988) (lf 131405666967751) (lf 131405666967751)) (node (lf 139104664576181) (lf 9002857874867945439268) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 2080579601) (lf 1135039060579942512) (lf 2080579601) (lf 2080579601)) (node (lf 35737953558581) (lf 783713200473751582) (lf 35737953558581) (lf 35737953558581)) (node (lf 14564270233) (lf 950363986388828202) (lf 14564270233) (lf 14564270233)) (node (lf 16846348479) (lf 1099005860212703280) (lf 16846348479) (lf 16846348479)))))) (node (node (node (node (node (lf 90119) (lf 16779165886) (lf 1098976173398360114) (lf 90119)) (node (lf 237593) (lf 6420151563962208682000) (lf 237593) (lf 237593)) (node (lf 66524816023607) (lf 6715425577628246376478) (lf 66524816023607) (lf 66524816023607)) (node (lf 679963) (lf 1071972721200316458) (lf 679963) (lf 679963))) (node (node (lf 92918464454791) (lf 3326251) (lf 92918464454791) (lf 92918464454791)) (node (lf 57728185999397) (lf 9298239956233342550032) (lf 57728185999397) (lf 57728185999397)) (node (lf 35738356211759) (lf 9298113868637915480104) (lf 35738356211759) (lf 35738356211759)) (node (lf 7986798631) (lf 855758700152225800) (lf 7986798631) (lf 7986798631))) (node (node (lf 113809185431687) (lf 3490133) (lf 113809185431687) (lf 113809185431687)) (node (lf 34637770743823) (lf 1134990677303050264) (lf 34637770743823) (lf 34637770743823)) (node (lf 15503843527) (lf 9150666020136072118318) (lf 15503843527) (lf 15503843527)) (node (lf 16174915757) (lf 738671705970737172) (lf 16174915757) (lf 16174915757))) (node (node (lf 954862087049461892) (lf 107214597963804) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 31339638579237) (lf 1135006070465789980) (lf 31339638579237) (lf 31339638579237)) (node (lf 1071971074416656582) (lf 950350789967396872) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 136905641205973) (lf 765703199876530214) (lf 136905641205973) (lf 136905641205973)))) (node (node (node (lf 873778601320824964) (lf 3293443) (lf 8781532987974186729532) (lf 873778601320824964)) (node (lf 88255274414891845003001860) (lf 1116971880478375952) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 34638710399027) (lf 918821190502924318) (lf 34638710399027) (lf 34638710399027)) (node (lf 16980353237) (lf 1044951123972915250) (lf 16980353237) (lf 16980353237))) (node (node (lf 7379454317793767399556) (lf 3522869) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 32438747504683) (lf 1134990677302804504) (lf 32438747504683) (lf 32438747504683)) (node (lf 864796144030826654) (lf 7600869300864496861228) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66527500509225) (lf 6936615359831718608908) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 26939175854093) (lf 3228003) (lf 26939175854093) (lf 26939175854093)) (node (lf 131404458745999) (lf 819741997224149020) (lf 131404458745999) (lf 131404458745999)) (node (lf 128107668906181) (lf 9298113875234985246772) (lf 128107668906181) (lf 128107668906181)) (node (lf 13503516619794991923246) (lf 1098959680723877908) (lf 13503516619794991923246) (lf 13503516619794991923246))) (node (node (lf 1253401) (lf 107212987383838) (lf 1253401) (lf 1253401)) (node (lf 64325524299813) (lf 900825483422728220) (lf 64325524299813) (lf 64325524299813)) (node (lf 941365585509941392) (lf 950357387439915022) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 7986798647) (lf 936852087726637094) (lf 7986798647) (lf 7986798647)))) (node (node (node (lf 10000375941) (lf 3178773) (lf 10000375941) (lf 10000375941)) (node (lf 56628540137479) (lf 7084306408210998558736) (lf 56628540137479) (lf 56628540137479)) (node (lf 35738222026781) (lf 9150503881753393463326) (lf 35738222026781) (lf 35738222026781)) (node (lf 1990885) (lf 1044951124778221630) (lf 1990885) (lf 1990885))) (node (node (lf 24740957921293) (lf 3178813) (lf 24740957921293) (lf 24740957921293)) (node (lf 26941055131661) (lf 756688304174596120) (lf 26941055131661) (lf 26941055131661)) (node (lf 12953567420) (lf 7379562415175108132908) (lf 12953567420) (lf 12953567420)) (node (lf 136905372803273) (lf 6936741460621285212172) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 114358941237384) (lf 3309941) (lf 114358941237384) (lf 114358941237384)) (node (lf 26941055115281) (lf 954855485616750620) (lf 26941055115281) (lf 26941055115281)) (node (lf 13758980235) (lf 1135012667535654970) (lf 13758980235) (lf 13758980235)) (node (lf 62129856913457) (lf 6936723459416915230756) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3959660571) (lf 954870334929666092) (lf 3959660571) (lf 3959660571)) (node (lf 846776247694688404) (lf 1080980466318344220) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 134705007206549) (lf 1071972719723921428) (lf 134705007206549) (lf 134705007206549)) (node (lf 136905775554793) (lf 846770192461004842) (lf 136905775554793) (lf 136905775554793)))) (node (node (node (lf 10134610055) (lf 3195173) (lf 10134610055) (lf 10134610055)) (node (lf 1035927981531652230) (lf 7084369458605781860368) (lf 1035927981531652230) (lf 1035927981531652230)) (node (lf 95507501207548606221221916) (lf 7084333443002902364200) (lf 95507501207548606221221916) (lf 95507501207548606221221916)) (node (lf 1908965) (lf 936826796945555464) (lf 1908965) (lf 1908965))) (node (node (lf 918828891648401546) (lf 3539273) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 12684992653) (lf 7084333434206809341976) (lf 12684992653) (lf 12684992653)) (node (lf 97926681115943859833552900) (lf 6715425586424339398702) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 16846282987) (lf 8560136003903971360780) (lf 16846282987) (lf 16846282987))) (node (node (lf 46732801155093) (lf 954870333050617872) (lf 46732801155093) (lf 46732801155093)) (node (lf 32439284441139) (lf 819750793317302300) (lf 32439284441139) (lf 32439284441139)) (node (lf 14832738501) (lf 9150539929242110165056) (lf 14832738501) (lf 14832738501)) (node (lf 68727597867061) (lf 801730897383931940) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 105014032031887) (lf 954870336271843392) (lf 105014032031887) (lf 105014032031887)) (node (lf 93696104730989123407855638) (lf 6420241643651337650206) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728711) (lf 950362886608748582) (lf 1728711) (lf 1728711)) (node (lf 2056427) (lf 103358120001584) (lf 2056427) (lf 2056427))))) (node (node (node (node (lf 548883) (lf 1024113) (lf 9002857882564526833714) (lf 548883)) (node (lf 204817) (lf 9297843639466133225488) (lf 204817) (lf 204817)) (node (lf 35737953542185) (lf 7600869293167915466782) (lf 35737953542185) (lf 35737953542185)) (node (lf 1810643) (lf 103359663538224) (lf 1810643) (lf 1810643))) (node (node (lf 110510650499205) (lf 3178801) (lf 110510650499205) (lf 110510650499205)) (node (lf 57727649128457) (lf 774702701744455704) (lf 57727649128457) (lf 57727649128457)) (node (lf 34638307647519) (lf 6641611587432091074604) (lf 34638307647519) (lf 34638307647519)) (node (lf 15638257863) (lf 846751500763332616) (lf 15638257863) (lf 15638257863))) (node (node (lf 96217938911371) (lf 3424599) (lf 96217938911371) (lf 96217938911371)) (node (lf 61026049777679) (lf 7822284261949826400280) (lf 61026049777679) (lf 61026049777679)) (node (lf 57729259987013) (lf 9150404814656219037748) (lf 57729259987013) (lf 57729259987013)) (node (lf 16980222125) (lf 936838892378947604) (lf 16980222125) (lf 16980222125))) (node (node (lf 3691241495) (lf 107215269134364) (lf 3691241495) (lf 3691241495)) (node (lf 33538661834773) (lf 918834384642424860) (lf 33538661834773) (lf 33538661834773)) (node (lf 1071970524325265550) (lf 116007603994632) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 139104664461493) (lf 91263223595046) (lf 139104664461493) (lf 139104664461493)))) (node (node (node (lf 2483101701) (lf 3522823) (lf 9003056046445689634876) (lf 2483101701)) (node (lf 125905692598437) (lf 6420178585559972954128) (lf 125905692598437) (lf 125905692598437)) (node (lf 67624059232307) (lf 1134993975837933598) (lf 67624059232307) (lf 67624059232307)) (node (lf 876645) (lf 116011227922488) (lf 876645) (lf 876645))) (node (node (lf 2885804043) (lf 3506487) (lf 2885804043) (lf 2885804043)) (node (lf 90068884532267570048622626) (lf 6641539518842936737816) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 35738356228145) (lf 9297969755648862617644) (lf 35738356228145) (lf 35738356228145)) (node (lf 108807751488355205487591464) (lf 9002677717688710758412) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 1140957193) (lf 3211625) (lf 1140957193) (lf 1140957193)) (node (lf 1071961176664260750) (lf 918821190502694940) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 128107668906121) (lf 7527136373262611120182) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192058031) (lf 9002812830075578630164) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 3825410057) (lf 954870333990141982) (lf 3825410057) (lf 3825410057)) (node (lf 93091568025198314593337364) (lf 1080969471201902620) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1728595) (lf 1071972719321268238) (lf 1728595) (lf 1728595)) (node (lf 16712130743) (lf 936856485773213734) (lf 16712130743) (lf 16712130743)))) (node (node (node (lf 13221666949) (lf 3408153) (lf 13221666949) (lf 13221666949)) (node (lf 88859811120682653817520134) (lf 9297915697060171284496) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 68723570860085) (lf 9298086841542593069086) (lf 68723570860085) (lf 68723570860085)) (node (lf 1892547) (lf 127557510496360) (lf 1892547) (lf 1892547))) (node (node (lf 80999653353768227677749252) (lf 3211583) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 33538393350181) (lf 9297915701458217795608) (lf 33538393350181) (lf 33538393350181)) (node (lf 1597507) (lf 8855301941074556616748) (lf 1597507) (lf 1597507)) (node (lf 9150666052579048063176) (lf 801717702841729036) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 3422740499) (lf 3408249) (lf 3422740499) (lf 3422740499)) (node (lf 62125695672337) (lf 783720896249823260) (lf 62125695672337) (lf 62125695672337)) (node (lf 42336231399437) (lf 8855337980866691924032) (lf 42336231399437) (lf 42336231399437)) (node (lf 16175194321) (lf 6567806592340562624548) (lf 16175194321) (lf 16175194321))) (node (node (lf 86871821664394) (lf 878307492130979886) (lf 86871821664394) (lf 86871821664394)) (node (lf 1098981675319459988) (lf 1135039055815114780) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 9003002018649834406036) (lf 950357388916310052) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 136905708437720) (lf 1098971775351849002) (lf 136905708437720) (lf 136905708437720)))) (node (node (node (lf 13356032135) (lf 3326245) (lf 13356032135) (lf 13356032135)) (node (lf 22542605918217) (lf 1134986279256539152) (lf 22542605918217) (lf 22542605918217)) (node (lf 139101174472885) (lf 9297942731852075089960) (lf 139101174472885) (lf 139101174472885)) (node (lf 2007269) (lf 747672308155727880) (lf 2007269) (lf 2007269))) (node (node (lf 43431850270727) (lf 3457357) (lf 43431850270727) (lf 43431850270727)) (node (lf 34637904994347) (lf 7379508360984463310872) (lf 34637904994347) (lf 34637904994347)) (node (lf 125907571875973) (lf 864786790262194222) (lf 125907571875973) (lf 125907571875973)) (node (lf 15772246187) (lf 6936714440123032567822) (lf 15772246187) (lf 15772246187))) (node (node (lf 83418980840614172431630340) (lf 878296495538143256) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 92487031301390908245950482) (lf 954858784151683100) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1695823) (lf 9298276011418640646208) (lf 1695823) (lf 1695823)) (node (lf 112434528969722038816768052) (lf 846766893926121508) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 104464276209806) (lf 1116999922857476160) (lf 104464276209806) (lf 104464276209806)) (node (lf 105015642742935) (lf 7084324430306089467934) (lf 105015642742935) (lf 105015642742935)) (node (lf 1630359) (lf 1071972720931880998) (lf 1630359) (lf 1630359)) (node (lf 1711436586065756220) (lf 855787287454646320) (lf 1711436586065756220) (lf 1711436586065756220))))) (node (node (node (node (lf 1204357) (lf 925761) (lf 1071960072789655608) (lf 1204357)) (node (lf 319523) (lf 783705503086903312) (lf 319523) (lf 319523)) (node (lf 66524279119897) (lf 9297969747952281223198) (lf 66524279119897) (lf 66524279119897)) (node (lf 1728715) (lf 130856044576816) (lf 1728715) (lf 1728715))) (node (node (lf 110511187435657) (lf 3162419) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402121) (lf 83566776254488) (lf 128104447402121) (lf 128104447402121)) (node (lf 12953575607) (lf 7822203208151649861676) (lf 12953575607) (lf 12953575607)) (node (lf 16040911015) (lf 936852085713371144) (lf 16040911015) (lf 16040911015))) (node (node (lf 7600770206283894702214) (lf 3391835) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 96218744414351) (lf 9298077831044803428376) (lf 96218744414351) (lf 96218744414351)) (node (lf 1477237857281687560) (lf 7527136372163099492404) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 1135039063197843628) (lf 765693303735009300) (lf 1135039063197843628) (lf 1135039063197843628))) (node (node (lf 10268893319) (lf 131954482479132) (lf 10268893319) (lf 10268893319)) (node (lf 64324987412501) (lf 1116992771199516700) (lf 64324987412501) (lf 64324987412501)) (node (lf 132505178595529) (lf 116012436488200) (lf 132505178595529) (lf 132505178595529)) (node (lf 9298276040563618513076) (lf 801731996895559718) (lf 9298276040563618513076) (lf 9298276040563618513076)))) (node (node (node (lf 4630618117) (lf 3178765) (lf 4630618117) (lf 4630618117)) (node (lf 125906229502117) (lf 7084261372214724771856) (lf 125906229502117) (lf 125906229502117)) (node (lf 94902964506261946789871642) (lf 7822284265248361283614) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 876647) (lf 130856044576824) (lf 876647) (lf 876647))) (node (node (lf 13624254603) (lf 3277113) (lf 13624254603) (lf 13624254603)) (node (lf 95669055742090) (lf 7822131139562495524888) (lf 95669055742090) (lf 95669055742090)) (node (lf 4362575921) (lf 7600878308063751618604) (lf 4362575921) (lf 4362575921)) (node (lf 132506789404841) (lf 738667308461096972) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 79724190736521) (lf 3162479) (lf 79724190736521) (lf 79724190736521)) (node (lf 26941189365777) (lf 1134993975837704220) (lf 26941189365777) (lf 26941189365777)) (node (lf 8560262138234951729288) (lf 9298023804341949300790) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16040943823) (lf 1098959680723943444) (lf 16040943823) (lf 16040943823))) (node (node (lf 84122707067016) (lf 878296496611885096) (lf 84122707067016) (lf 84122707067016)) (node (lf 134702859460787) (lf 1135017065582231580) (lf 134702859460787) (lf 134702859460787)) (node (lf 1990867) (lf 116008409235476) (lf 1990867) (lf 1990867)) (node (lf 2023607) (lf 855777391849898026) (lf 2023607) (lf 2023607)))) (node (node (node (lf 1006706695) (lf 3490077) (lf 1006706695) (lf 1006706695)) (node (lf 100616656707719) (lf 7084324422609508073488) (lf 100616656707719) (lf 100616656707719)) (node (lf 35738221977645) (lf 9150666011339979096094) (lf 35738221977645) (lf 35738221977645)) (node (lf 1089999768121016514) (lf 1099005866588143720) (lf 1089999768121016514) (lf 1089999768121016514))) (node (node (lf 95117487743115) (lf 3195205) (lf 95117487743115) (lf 95117487743115)) (node (lf 11068316686594672508940) (lf 774702702684110872) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 1663171) (lf 7822338316140471222316) (lf 1663171) (lf 1663171)) (node (lf 9150666052579047833768) (lf 1098955282677366796) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 62126769446929) (lf 864785690750451740) (lf 62126769446929) (lf 62126769446929)) (node (lf 182524098150412) (lf 7822338327135587500096) (lf 182524098150412) (lf 182524098150412)) (node (lf 1990771) (lf 8560054952304818077732) (lf 1990771) (lf 1990771))) (node (node (lf 1946329101) (lf 878307492667850806) (lf 1946329101) (lf 1946329101)) (node (lf 31339772796951) (lf 6641584558137745408030) (lf 31339772796951) (lf 31339772796951)) (node (lf 974931) (lf 116012436717604) (lf 974931) (lf 974931)) (node (lf 2056315) (lf 8560136020396645777450) (lf 2056315) (lf 2056315)))) (node (node (node (lf 40134925950983) (lf 3260711) (lf 40134925950983) (lf 40134925950983)) (node (lf 57727649128487) (lf 7822284257551779889168) (lf 57727649128487) (lf 57727649128487)) (node (lf 1135012671898681516) (lf 864783491727310888) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 16443547813) (lf 8560036922513145774088) (lf 16443547813) (lf 16443547813))) (node (node (lf 43433863536647) (lf 3440975) (lf 43433863536647) (lf 43433863536647)) (node (lf 26941189316623) (lf 7084369463003828371480) (lf 26941189316623) (lf 26941189316623)) (node (lf 8412634141899923931268) (lf 7600923345159537033262) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 16980467917) (lf 846754799298150414) (lf 16980467917) (lf 16980467917))) (node (node (lf 117108257235091) (lf 878307490654584856) (lf 117108257235091) (lf 117108257235091)) (node (lf 133602945163411) (lf 819754091852234780) (lf 133602945163411) (lf 133602945163411)) (node (lf 1504262753983479822) (lf 9298276019115222040654) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 136905641320661) (lf 7231970443788607258660) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 2080612369) (lf 1080980471888609364) (lf 2080612369) (lf 2080612369)) (node (lf 1107989974220161174) (lf 9150359766565317345310) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 16711885013) (lf 93464058855466) (lf 16711885013) (lf 16711885013)) (node (lf 139104664395965) (lf 1071960072789655600) (lf 139104664395965) (lf 139104664395965))))) (node (node (node (node (lf 1597575) (lf 3219847) (lf 1099005860212703288) (lf 1597575)) (node (lf 29140078370853) (lf 864770297587531792) (lf 29140078370853) (lf 29140078370853)) (node (lf 66524279021593) (lf 8855256897381701435422) (lf 66524279021593) (lf 66524279021593)) (node (lf 1663131) (lf 855781791305809970) (lf 1663131) (lf 1663131))) (node (node (lf 7379382255801213173892) (lf 3309875) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 1044928033423917192) (lf 927825091356753944) (lf 1044928033423917192) (lf 1044928033423917192)) (node (lf 105015642808479) (lf 6715425585324827770924) (lf 105015642808479) (lf 105015642808479)) (node (lf 1908841) (lf 936856483759947784) (lf 1908841) (lf 1908841))) (node (node (lf 7600842271574514024582) (lf 3318163) (lf 7600842271574514024582) (lf 7600842271574514024582)) (node (lf 131403384971407) (lf 756691601501437980) (lf 131403384971407) (lf 131403384971407)) (node (lf 114912455614601) (lf 9150449850652492824628) (lf 114912455614601) (lf 114912455614601)) (node (lf 62129856897071) (lf 9002776801278559600660) (lf 62129856897071) (lf 62129856897071))) (node (node (lf 10671546503) (lf 878296495940796446) (lf 10671546503) (lf 10671546503)) (node (lf 31339638464533) (lf 116553870163996) (lf 31339638464533) (lf 31339638464533)) (node (lf 114912724066449) (lf 950362884863918092) (lf 114912724066449) (lf 114912724066449)) (node (lf 9298276040562678857908) (lf 1044926379994841126) (lf 9298276040562678857908) (lf 9298276040562678857908)))) (node (node (node (lf 9463472261) (lf 3293453) (lf 9463472261) (lf 9463472261)) (node (lf 1026919682362613892) (lf 9297870661063897497616) (lf 1026919682362613892) (lf 1026919682362613892)) (node (lf 94905178124557991190806554) (lf 9150485867354883948574) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 942147) (lf 1044951124644003900) (lf 942147) (lf 942147))) (node (node (lf 11476885643) (lf 3440955) (lf 11476885643) (lf 11476885643)) (node (lf 128654538793098) (lf 6346436649659320827928) (lf 128654538793098) (lf 128654538793098)) (node (lf 532537) (lf 864785690750566444) (lf 532537) (lf 532537)) (node (lf 132506789388489) (lf 6936723446222775697420) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 79724123619464) (lf 3178869) (lf 79724123619464) (lf 79724123619464)) (node (lf 62125695688745) (lf 819747494782369820) (lf 62125695688745) (lf 62125695688745)) (node (lf 5302231115) (lf 927847081589604410) (lf 5302231115) (lf 5302231115)) (node (lf 16040714415) (lf 9003056024455457079316) (lf 16040714415) (lf 16040714415))) (node (node (lf 118757524684936) (lf 810742495423397932) (lf 118757524684936) (lf 118757524684936)) (node (lf 103915996881045) (lf 1135019264605519900) (lf 103915996881045) (lf 103915996881045)) (node (lf 1531287650685304900) (lf 950363984912433172) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 8121131065) (lf 801734195918815274) (lf 8121131065) (lf 8121131065)))) (node (node (node (lf 9597689991) (lf 3473695) (lf 9597689991) (lf 9597689991)) (node (lf 819750800968704134) (lf 8855220860888101011472) (lf 819750800968704134) (lf 819750800968704134)) (node (lf 68723839311901) (lf 7822194198753371848744) (lf 68723839311901) (lf 68723839311901)) (node (lf 7047258149) (lf 6272532570977943535624) (lf 7047258149) (lf 7047258149))) (node (node (lf 112711552868493) (lf 3375433) (lf 112711552868493) (lf 112711552868493)) (node (lf 11611234445) (lf 7822194189957278826520) (lf 11611234445) (lf 11611234445)) (node (lf 55531042054213) (lf 9298113870836938735660) (lf 55531042054213) (lf 55531042054213)) (node (lf 1958123) (lf 1044912086343680012) (lf 1958123) (lf 1958123))) (node (node (lf 46730922074131) (lf 107212047613968) (lf 46730922074131) (lf 46730922074131)) (node (lf 91882494649641645491191824) (lf 1080958476085461020) (lf 91882494649641645491191824) (lf 91882494649641645491191824)) (node (lf 14027432133) (lf 7822347334334842257472) (lf 14027432133) (lf 14027432133)) (node (lf 16846315699) (lf 846766893926055972) (lf 16846315699) (lf 16846315699))) (node (node (lf 10478020865789331144716) (lf 136352529055802) (lf 10478020865789331144716) (lf 10478020865789331144716)) (node (lf 34638307680295) (lf 7822176178857304195102) (lf 34638307680295) (lf 34638307680295)) (node (lf 1777875) (lf 950352991003951142) (lf 1777875) (lf 1777875)) (node (lf 2072827) (lf 97860293378096) (lf 2072827) (lf 2072827)))) (node (node (node (lf 79791760605864921497911300) (lf 3195179) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 31339370061861) (lf 9298059812248247402512) (lf 31339370061861) (lf 31339370061861)) (node (lf 1135012671898681516) (lf 9150449844055423057960) (lf 1135012671898681516) (lf 1135012671898681516)) (node (lf 7047274535) (lf 7010528434717234380808) (lf 7047274535) (lf 7047274535))) (node (node (lf 96216999387275) (lf 3375445) (lf 96216999387275) (lf 96216999387275)) (node (lf 61026184060943) (lf 864774695634288664) (lf 61026184060943) (lf 61026184060943)) (node (lf 5302181895) (lf 9298023799943902789678) (lf 5302181895) (lf 5302181895)) (node (lf 16175112397) (lf 936852086116024334) (lf 16175112397) (lf 16175112397))) (node (node (lf 810731505810817156) (lf 107213658325020) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 133052988022930) (lf 927840484519739420) (lf 133052988022930) (lf 133052988022930)) (node (lf 114912858267791) (lf 9298276037806919712880) (lf 114912858267791) (lf 114912858267791)) (node (lf 134706483601589) (lf 1098992669294493732) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 253977) (lf 1135043458626453624) (lf 253977) (lf 253977)) (node (lf 31339772813353) (lf 7822203200455068467230) (lf 31339772813353) (lf 31339772813353)) (node (lf 16711884953) (lf 950367284923760682) (lf 16711884953) (lf 16711884953)) (node (lf 16846282943) (lf 846774590507515954) (lf 16846282943) (lf 16846282943)))))) (node (node (node (node (node (lf 155655) (lf 16510730430) (lf 7010609522600271380530) (lf 155655)) (node (lf 237585) (lf 7084234350616960499728) (lf 237585) (lf 237585)) (node (lf 31339772715033) (lf 810734798238023710) (lf 31339772715033) (lf 31339772715033)) (node (lf 1007691) (lf 1098994318964588586) (lf 1007691) (lf 1007691))) (node (node (lf 110511187370119) (lf 3375405) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727112224777) (lf 9298275985030361579536) (lf 57727112224777) (lf 57727112224777)) (node (lf 34638576148527) (lf 9150666016837537234984) (lf 34638576148527) (lf 34638576148527)) (node (lf 6912794663) (lf 114358336487432) (lf 6912794663) (lf 6912794663))) (node (node (lf 96217938927759) (lf 3539285) (lf 96217938927759) (lf 96217938927759)) (node (lf 61027123585067) (lf 7379562404179991855128) (lf 61027123585067) (lf 61027123585067)) (node (lf 13893165191) (lf 9298239972726016966702) (lf 13893165191) (lf 13893165191)) (node (lf 16980418765) (lf 6567779561946705330196) (lf 16980418765) (lf 16980418765))) (node (node (lf 954862087250813060) (lf 13086703644) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 31339638579221) (lf 100059450884124) (lf 31339638579221) (lf 31339638579221)) (node (lf 936862535504150670) (lf 950352988990685192) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 136905641205941) (lf 6936741474914936373286) (lf 136905641205941) (lf 136905641205941)))) (node (node (node (lf 1089541) (lf 3318163) (lf 1044949475376562236) (lf 1089541)) (node (lf 88255274414894044026257412) (lf 1134986279256293392) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 34638710399019) (lf 954849988058759198) (lf 34638710399019) (lf 34638710399019)) (node (lf 16980353229) (lf 1071972721737187378) (lf 16980353229) (lf 16980353229))) (node (node (lf 1138699) (lf 3359031) (lf 1138699) (lf 1138699)) (node (lf 58827831894059) (lf 6198817661073102192664) (lf 58827831894059) (lf 58827831894059)) (node (lf 1581121) (lf 7822230229749414133804) (lf 1581121) (lf 1581121)) (node (lf 108807751488355205487820840) (lf 6051198665889813790732) (lf 108807751488355205487820840) (lf 108807751488355205487820840))) (node (node (lf 1140973577) (lf 3309923) (lf 1140973577) (lf 1140973577)) (node (lf 855780147877691534) (lf 86865311154204) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 128106595131529) (lf 864791188308705334) (lf 128106595131529) (lf 128106595131529)) (node (lf 16175194347) (lf 801722101290909716) (lf 16175194347) (lf 16175194347))) (node (node (lf 1677893641) (lf 878307491057238046) (lf 1677893641) (lf 1677893641)) (node (lf 64325524299797) (lf 918839882200645660) (lf 64325524299797) (lf 64325524299797)) (node (lf 1080978823360118928) (lf 116008006647822) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 16712130803) (lf 8560136018197622521894) (lf 16712130803) (lf 16712130803)))) (node (node (node (lf 11074117765) (lf 3227925) (lf 11074117765) (lf 11074117765)) (node (lf 88858040197222780681601030) (lf 7379454313390888255504) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 68723839311931) (lf 9298077834343338311710) (lf 68723839311931) (lf 68723839311931)) (node (lf 1876163) (lf 1071972722542493758) (lf 1876163) (lf 1876163))) (node (node (lf 42333143965709) (lf 3244349) (lf 42333143965709) (lf 42333143965709)) (node (lf 33538124898341) (lf 7084306412609045069848) (lf 33538124898341) (lf 33538124898341)) (node (lf 12953567420) (lf 7527136367765052981292) (lf 12953567420) (lf 12953567420)) (node (lf 136905372803241) (lf 7231889365801174908940) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 114358941221000) (lf 3342709) (lf 114358941221000) (lf 114358941221000)) (node (lf 62125695672361) (lf 1080956277062172700) (lf 62125695672361) (lf 62125695672361)) (node (lf 13893197963) (lf 1117024657037197370) (lf 13893197963) (lf 13893197963)) (node (lf 7584210993) (lf 936839992964333604) (lf 7584210993) (lf 7584210993))) (node (node (lf 3959676955) (lf 1080971124496269356) (lf 3959676955) (lf 3959676955)) (node (lf 1098981675319574692) (lf 1117009263874179100) (lf 1098981675319574692) (lf 1098981675319574692)) (node (lf 134704470204565) (lf 1098994317488193556) (lf 134704470204565) (lf 134704470204565)) (node (lf 136905641238745) (lf 855777391849963562) (lf 136905641238745) (lf 136905641238745)))) (node (node (node (lf 11208351879) (lf 3227941) (lf 11208351879) (lf 11208351879)) (node (lf 1384489) (lf 9297978747454954586128) (lf 1384489) (lf 1384489)) (node (lf 95509714830349899919687724) (lf 7600842277067709333544) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 16443580645) (lf 6272559592575707807752) (lf 16443580645) (lf 16443580645))) (node (node (lf 918828891447050372) (lf 3375437) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 846771849111306380) (lf 8855220865286147522584) (lf 846771849111306380) (lf 846771849111306380)) (node (lf 117111747322053) (lf 810743594331045934) (lf 117111747322053) (lf 117111747322053)) (node (lf 16040943819) (lf 8781496932788888633356) (lf 16040943819) (lf 16040943819))) (node (node (lf 46731190509573) (lf 1080971122617221136) (lf 46731190509573) (lf 46731190509573)) (node (lf 32439284424723) (lf 95661404307484) (lf 32439284424723) (lf 32439284424723)) (node (lf 13758931085) (lf 9298113881832055013440) (lf 13758931085) (lf 13758931085)) (node (lf 66528305913909) (lf 6936777502612443775012) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 105014031999119) (lf 1080971125838446656) (lf 105014031999119) (lf 105014031999119)) (node (lf 93696104730989123407757334) (lf 6641602572536254922782) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2023635) (lf 950367284655325222) (lf 2023635) (lf 2023635)) (node (lf 2072701) (lf 13959102512) (lf 2072701) (lf 2072701))))) (node (node (node (node (lf 77978150488493595035746308) (lf 1024065) (lf 8781505960878864318514) (lf 77978150488493595035746308)) (node (lf 532505) (lf 711647907975233552) (lf 532505) (lf 532505)) (node (lf 35737953542169) (lf 7822230222052832739358) (lf 35737953542169) (lf 35737953542169)) (node (lf 1810635) (lf 116011093688368) (lf 1810635) (lf 1810635))) (node (node (lf 92919001325701) (lf 3211569) (lf 92919001325701) (lf 92919001325701)) (node (lf 57728185999369) (lf 783709901133414424) (lf 57728185999369) (lf 57728185999369)) (node (lf 11732417495893935570990) (lf 6715398563727063498796) (lf 11732417495893935570990) (lf 11732417495893935570990)) (node (lf 15638257831) (lf 114358336552968) (lf 15638257831) (lf 15638257831))) (node (node (lf 96217938911367) (lf 3473751) (lf 96217938911367) (lf 96217938911367)) (node (lf 91277957943850287122169870) (lf 8855301930079440338968) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 57729259970569) (lf 864790088797077556) (lf 57729259970569) (lf 57729259970569)) (node (lf 1135039063198040268) (lf 9002749779680795328532) (lf 1135039063198040268) (lf 1135039063198040268))) (node (node (lf 3691175943) (lf 109964249595932) (lf 3691175943) (lf 3691175943)) (node (lf 64325524299827) (lf 927841584031383580) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858317001) (lf 950362884595482632) (lf 114912858317001) (lf 114912858317001)) (node (lf 139104664330421) (lf 846767993437683750) (lf 139104664330421) (lf 139104664330421)))) (node (node (node (lf 4630585349) (lf 3178761) (lf 1044949475913433156) (lf 4630585349)) (node (lf 99517145063557) (lf 6641539514444890226704) (lf 99517145063557) (lf 99517145063557)) (node (lf 33539064422427) (lf 7379562407478526738462) (lf 33539064422427) (lf 33539064422427)) (node (lf 942181) (lf 116011630624824) (lf 942181) (lf 942181))) (node (node (lf 9597722763) (lf 3178809) (lf 9597722763) (lf 9597722763)) (node (lf 90068884478223274941366282) (lf 6715326495137909162008) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 4362592313) (lf 819749694074175532) (lf 4362592313) (lf 4362592313)) (node (lf 108807751488355205353373736) (lf 6272631652368769122316) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 26939175837705) (lf 3228009) (lf 26939175837705) (lf 26939175837705)) (node (lf 1071961176664227982) (lf 954849988058529820) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 8560262142083443769540) (lf 7822284278442500816950) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16175194319) (lf 846758097833099284) (lf 16175194319) (lf 16175194319))) (node (node (lf 10330428896601853558792) (lf 1080971123556745246) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 93091568025198314593222676) (lf 1116998268757737500) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 696403) (lf 950349691261059092) (lf 696403) (lf 696403)) (node (lf 2023667) (lf 801734195516145706) (lf 2023667) (lf 2023667)))) (node (node (node (lf 13221798021) (lf 3375389) (lf 13221798021) (lf 13221798021)) (node (lf 100617059377319) (lf 6420241635954756255760) (lf 100617059377319) (lf 100617059377319)) (node (lf 33539064438813) (lf 8855392005370522796062) (lf 33539064438813) (lf 33539064438813)) (node (lf 1990891) (lf 130856045379694) (lf 1990891) (lf 1990891))) (node (node (lf 81000833945388945089052676) (lf 3350935) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 26941055082509) (lf 6420241640352802766872) (lf 26941055082509) (lf 26941055082509)) (node (lf 565315) (lf 9150449846254446313516) (lf 565315) (lf 565315)) (node (lf 9150666052579048063144) (lf 76969572433932) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 3422773267) (lf 3449251) (lf 3422773267) (lf 3422773267)) (node (lf 35737416572945) (lf 810742494416699420) (lf 35737416572945) (lf 35737416572945)) (node (lf 182524098199620) (lf 9150485886046581620800) (lf 182524098199620) (lf 182524098199620)) (node (lf 132507192074449) (lf 765702100364902436) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 1946378253) (lf 1080971124630487086) (lf 1946378253) (lf 1946378253)) (node (lf 1499191) (lf 1135043453861691420) (lf 1499191) (lf 1499191)) (node (lf 9002984002601856041108) (lf 116009483042852) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 1121531563521933528) (lf 7010609518202224869418) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 7305658333200028598407) (lf 3162407) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 57727112241189) (lf 7379562399781945344016) (lf 57727112241189) (lf 57727112241189)) (node (lf 139101174472877) (lf 810740295796162600) (lf 139101174472877) (lf 139101174472877)) (node (lf 1876165) (lf 747672308692598792) (lf 1876165) (lf 1876165))) (node (node (lf 25840603766799) (lf 3490125) (lf 25840603766799) (lf 25840603766799)) (node (lf 26941189349391) (lf 7822230218754297856024) (lf 26941189349391) (lf 26941189349391)) (node (lf 125908377247941) (lf 1116988373153038382) (lf 125908377247941) (lf 125908377247941)) (node (lf 16980517099) (lf 6936723447322287325198) (lf 16980517099) (lf 16980517099))) (node (node (lf 83418980840616371454885892) (lf 878297595049787416) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 92487031319405306755432466) (lf 1080959575597105180) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028197556239) (lf 9150666036628746534988) (lf 61028197556239) (lf 61028197556239)) (node (lf 112434676543674628493180980) (lf 114360215601188) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 104464276177038) (lf 1135014321366990912) (lf 104464276177038) (lf 104464276177038)) (node (lf 135802505322663) (lf 7600833264370896437278) (lf 135802505322663) (lf 135802505322663)) (node (lf 2023575) (lf 1098994318696153126) (lf 2023575) (lf 2023575)) (node (lf 16980598973) (lf 882808885621522480) (lf 16980598973) (lf 16980598973))))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1098981670956531768) (lf 1597573)) (node (lf 352291) (lf 810727101253779472) (lf 352291) (lf 352291)) (node (lf 35737953443865) (lf 819741997492781086) (lf 35737953443865) (lf 35737953443865)) (node (lf 2056403) (lf 116010422566962) (lf 2056403) (lf 2056403))) (node (node (lf 110512261177481) (lf 3195187) (lf 110512261177481) (lf 110512261177481)) (node (lf 128104447385737) (lf 864774695634042904) (lf 128104447385737) (lf 128104447385737)) (node (lf 106115691307167) (lf 8855220876281263800364) (lf 106115691307167) (lf 106115691307167)) (node (lf 16577781927) (lf 8560136001704948105224) (lf 16577781927) (lf 16577781927))) (node (node (lf 7600842263877932630150) (lf 3440987) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 131403384971431) (lf 8855392002071987912728) (lf 131403384971431) (lf 131403384971431)) (node (lf 1477237857281671176) (lf 7600923348458071916596) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 1135035764260307116) (lf 6567806583544469602324) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 12282175639) (lf 136352529055772) (lf 12282175639) (lf 12282175639)) (node (lf 33538930286629) (lf 1135007169977434140) (lf 33538930286629) (lf 33538930286629)) (node (lf 114912858284177) (lf 1071972718918615048) (lf 114912858284177) (lf 114912858284177)) (node (lf 9298276040563618382004) (lf 6936777503711955402790) (lf 9298276040563618382004) (lf 9298276040563618382004)))) (node (node (node (lf 2483200005) (lf 3195149) (lf 2483200005) (lf 2483200005)) (node (lf 810742502202318980) (lf 7822131135164449013776) (lf 810742502202318980) (lf 810742502202318980)) (node (lf 94905178124558541550665770) (lf 8855301933377975222302) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 942183) (lf 134154579509304) (lf 942183) (lf 942183))) (node (node (lf 10403045515) (lf 3326265) (lf 10403045515) (lf 10403045515)) (node (lf 128654538801323) (lf 8855148807692109463576) (lf 128654538801323) (lf 128654538801323)) (node (lf 532541) (lf 7822239236948668891180) (lf 532541) (lf 532541)) (node (lf 136904835915977) (lf 6936714439023520940044) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 114908697059469) (lf 3285391) (lf 114908697059469) (lf 114908697059469)) (node (lf 62125695688749) (lf 774711497837576220) (lf 62125695688749) (lf 62125695688749)) (node (lf 8560262142083443769480) (lf 9150666024534118629430) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 16040943791) (lf 7231970434992514236436) (lf 16040943791) (lf 16040943791))) (node (node (lf 972861642219094152) (lf 878307491728326696) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 99517816152213) (lf 954875276826345500) (lf 99517816152213) (lf 99517816152213)) (node (lf 1728659) (lf 950357387842568212) (lf 1728659) (lf 1728659)) (node (lf 16577781943) (lf 114360618188842) (lf 16577781943) (lf 16577781943)))) (node (node (node (lf 2617319431) (lf 3522845) (lf 2617319431) (lf 2617319431)) (node (lf 127005875314855) (lf 8855211853688846254096) (lf 127005875314855) (lf 127005875314855)) (node (lf 35738221977629) (lf 9298239963929923944478) (lf 35738221977629) (lf 35738221977629)) (node (lf 1876069) (lf 1099009165123027054) (lf 1876069) (lf 1876069))) (node (node (lf 112709673787531) (lf 3227973) (lf 112709673787531) (lf 112709673787531)) (node (lf 103915460059301) (lf 7084324427007554584600) (lf 103915460059301) (lf 103915460059301)) (node (lf 1613893) (lf 7822347323339725979692) (lf 1613893) (lf 1613893)) (node (lf 9150666052578913616040) (lf 801717703244398604) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 12013723795) (lf 3416479) (lf 12013723795) (lf 12013723795)) (node (lf 91880723694654925561987088) (lf 900814488306286620) (lf 91880723694654925561987088) (lf 91880723694654925561987088)) (node (lf 14027432139) (lf 8855355995265201438784) (lf 14027432139) (lf 14027432139)) (node (lf 7852679219) (lf 9002776810074652622884) (lf 7852679219) (lf 7852679219))) (node (node (lf 4093878293) (lf 107215269134394) (lf 4093878293) (lf 4093878293)) (node (lf 65424767508531) (lf 6715371534432717832222) (lf 65424767508531) (lf 65424767508531)) (node (lf 974919) (lf 1044951123033391140) (lf 974919) (lf 974919)) (node (lf 8389615675) (lf 8781496949281563050026) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 40134926082057) (lf 3309863) (lf 40134926082057) (lf 40134926082057)) (node (lf 31338833174537) (lf 8855301925681393827856) (lf 31338833174537) (lf 31338833174537)) (node (lf 138551351550132) (lf 7527136365566029725736) (lf 138551351550132) (lf 138551351550132)) (node (lf 15369543845) (lf 765686706665242632) (lf 15369543845) (lf 15369543845))) (node (node (lf 43433863667727) (lf 3457359) (lf 43433863667727) (lf 43433863667727)) (node (lf 61026184060967) (lf 7822239225953552613400) (lf 61026184060967) (lf 61026184060967)) (node (lf 8412670170696942895236) (lf 7822284274044454305838) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16980467885) (lf 6936777490517815869454) (lf 16980467885) (lf 16980467885))) (node (node (lf 99516071190661) (lf 1080971123154092056) (lf 99516071190661) (lf 99516071190661)) (node (lf 100067639189650) (lf 98959939239964) (lf 100067639189650) (lf 100067639189650)) (node (lf 1504262753983447054) (lf 9150666041026793046100) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 136905641320629) (lf 936852087592419364) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 4362330141) (lf 1135023667417153620) (lf 4362330141) (lf 4362330141)) (node (lf 1107986125593821334) (lf 9297933719155262193694) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 14564368537) (lf 116009885696042) (lf 14564368537) (lf 14564368537)) (node (lf 16980353213) (lf 1098981670956531760) (lf 16980353213) (lf 16980353213))))) (node (node (node (node (lf 1204363) (lf 3227907) (lf 8781505966376422457404) (lf 1204363)) (node (lf 88253503491431971867082756) (lf 900799095143366672) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 94298575369917379513745432) (lf 9150404802561591132190) (lf 94298575369917379513745432) (lf 94298575369917379513745432)) (node (lf 2056347) (lf 950363986925699122) (lf 2056347) (lf 2056347))) (node (node (lf 7379454313395251101828) (lf 3375413) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 127554691580040) (lf 954846689523630104) (lf 127554691580040) (lf 127554691580040)) (node (lf 12819292335) (lf 810742494819418156) (lf 12819292335) (lf 12819292335)) (node (lf 66528037642313) (lf 1044949471886901256) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 1187857) (lf 3514795) (lf 1187857) (lf 1187857)) (node (lf 105015105872015) (lf 774706000279355420) (lf 105015105872015) (lf 105015105872015)) (node (lf 128106595147913) (lf 9298023803242437673012) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856700463) (lf 801722100888240148) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 12282224791) (lf 878297595452440606) (lf 12282224791) (lf 12282224791)) (node (lf 64325255864357) (lf 131948912001052) (lf 64325255864357) (lf 64325255864357)) (node (lf 132505178579089) (lf 950340894765252622) (lf 132505178579089) (lf 132505178579089)) (node (lf 2023543) (lf 1098969576328593446) (lf 2023543) (lf 2023543)))) (node (node (node (lf 10000343173) (lf 3326221) (lf 10000343173) (lf 10000343173)) (node (lf 1026919682631049348) (lf 6346436645261274316816) (lf 1026919682631049348) (lf 1026919682631049348)) (node (lf 1548349) (lf 9298059819944828796958) (lf 1548349) (lf 1548349)) (node (lf 106994141370981130044981282) (lf 1071972722408276028) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 13624500363) (lf 3473723) (lf 13624500363) (lf 13624500363)) (node (lf 1417261) (lf 6420223625954293252120) (lf 1417261) (lf 1417261)) (node (lf 532529) (lf 954857684640153644) (lf 532529) (lf 532529)) (node (lf 132506789388457) (lf 765688905688498188) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 936828446616682632) (lf 3195253) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 35737416622097) (lf 92362869375004) (lf 35737416622097) (lf 35737416622097)) (node (lf 7181295691) (lf 954868679756480570) (lf 7181295691) (lf 7181295691)) (node (lf 8855513644349823500462) (lf 6272640672762163413028) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 118757524668552) (lf 107213926907948) (lf 118757524668552) (lf 118757524668552)) (node (lf 134702859460773) (lf 954876376337989660) (lf 134702859460773) (lf 134702859460773)) (node (lf 1531270608053633044) (lf 950367283447365652) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 66528306077753) (lf 6936777505910978658346) (lf 66528306077753) (lf 66528306077753)))) (node (node (node (lf 10134560903) (lf 3490079) (lf 10134560903) (lf 10134560903)) (node (lf 1035927981531660455) (lf 9150368766067990708240) (lf 1035927981531660455) (lf 1035927981531660455)) (node (lf 33538661785629) (lf 9150359772062875484200) (lf 33538661785629) (lf 33538661785629)) (node (lf 7852564549) (lf 639585917098639368) (lf 7852564549) (lf 7852564549))) (node (node (lf 774698310208405636) (lf 3408201) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 103915460010125) (lf 8855211858086892765208) (lf 103915460010125) (lf 103915460010125)) (node (lf 46734143692805) (lf 9150666019036560490540) (lf 46734143692805) (lf 46734143692805)) (node (lf 2056427) (lf 1098955282677432332) (lf 2056427) (lf 2056427))) (node (node (lf 29139004497941) (lf 878288798419763216) (lf 29139004497941) (lf 29139004497941)) (node (lf 91882494649641645491159056) (lf 1116987273641295900) (lf 91882494649641645491159056) (lf 91882494649641645491159056)) (node (lf 114912724033677) (lf 9150512907644345892928) (lf 114912724033677) (lf 114912724033677)) (node (lf 9224480056519836713138) (lf 114360215535652) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 1302559) (lf 900827140743299136) (lf 1302559) (lf 1302559)) (node (lf 65424633258023) (lf 8855193846986918133790) (lf 65424633258023) (lf 65424633258023)) (node (lf 1777863) (lf 116009617195046) (lf 1777863) (lf 1777863)) (node (lf 16980599027) (lf 846774590507466800) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 79791760605869320014209030) (lf 3244331) (lf 79791760605869320014209030) (lf 79791760605869320014209030)) (node (lf 26940786647049) (lf 9298077826646756917264) (lf 26940786647049) (lf 26940786647049)) (node (lf 1564735) (lf 9298023796645367906344) (lf 1564735) (lf 1564735)) (node (lf 7986864231) (lf 936842190108573704) (lf 7986864231) (lf 7986864231))) (node (node (lf 113809185431691) (lf 3391829) (lf 113809185431691) (lf 113809185431691)) (node (lf 34637770743847) (lf 954846689523875864) (lf 34637770743847) (lf 34637770743847)) (node (lf 13893181639) (lf 9150503890549486485550) (lf 13893181639) (lf 13893181639)) (node (lf 16175112365) (lf 8560136005003482988558) (lf 16175112365) (lf 16175112365))) (node (node (lf 954846693886673028) (lf 107213926793244) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 133053122240658) (lf 954862082686615580) (lf 133053122240658) (lf 133053122240658)) (node (lf 131405666967695) (lf 950337595827666952) (lf 131405666967695) (lf 131405666967695)) (node (lf 139104933028069) (lf 9003056033251550101540) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 253969) (lf 684626310076760080) (lf 253969) (lf 253969)) (node (lf 31339772813337) (lf 8855220868584682405918) (lf 31339772813337) (lf 31339772813337)) (node (lf 1117012018828214424) (lf 114360618475562) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 16577847487) (lf 855781789896474674) (lf 16577847487) (lf 16577847487)))))) (node (node (node (node (node (lf 155659) (lf 137455464202430) (lf 936852088531943474) (lf 155659)) (node (lf 532509) (lf 7822104113566684741648) (lf 532509) (lf 532509)) (node (lf 66524279136297) (lf 7084360459103108497438) (lf 66524279136297) (lf 66524279136297)) (node (lf 1007643) (lf 116010422517808) (lf 1007643) (lf 1007643))) (node (node (lf 84122371432581) (lf 3506477) (lf 84122371432581) (lf 84122371432581)) (node (lf 31339370061833) (lf 711652306021744664) (lf 31339370061833) (lf 31339370061833)) (node (lf 34638576148511) (lf 9298239969427482083368) (lf 34638576148511) (lf 34638576148511)) (node (lf 16040927463) (lf 1044909887320358920) (lf 16040927463) (lf 16040927463))) (node (node (lf 113810124972175) (lf 3359063) (lf 113810124972175) (lf 113810124972175)) (node (lf 61026049810447) (lf 7527136356769936703512) (lf 61026049810447) (lf 61026049810447)) (node (lf 8486430125394151096454) (lf 9298276001523035996206) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16980418733) (lf 738671706507608084) (lf 16980418733) (lf 16980418733))) (node (node (lf 1237015) (lf 105557411520540) (lf 1237015) (lf 1237015)) (node (lf 64325255864371) (lf 864791188308672540) (lf 64325255864371) (lf 64325255864371)) (node (lf 1071971074416656526) (lf 116007603929096) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 136905641074869) (lf 936842192121839654) (lf 136905641074869) (lf 136905641074869)))) (node (node (node (lf 872488965) (lf 3350935) (lf 1071971073140834364) (lf 872488965)) (node (lf 99517413531813) (lf 6198817656675055681552) (lf 99517413531813) (lf 99517413531813)) (node (lf 33539064487979) (lf 1080950779504181278) (lf 33539064487979) (lf 33539064487979)) (node (lf 138553297895628) (lf 1098994319501459506) (lf 138553297895628) (lf 138553297895628))) (node (node (lf 1006739467) (lf 3408183) (lf 1006739467) (lf 1006739467)) (node (lf 58827831861259) (lf 6346391613663047041048) (lf 58827831861259) (lf 58827831861259)) (node (lf 35738356260921) (lf 8855247897879028072492) (lf 35738356260921) (lf 35738356260921)) (node (lf 108807456308923179341512744) (lf 6567707499954620760076) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 26939175854089) (lf 3342691) (lf 26939175854089) (lf 26939175854089)) (node (lf 1071961176664260774) (lf 864777994168942620) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 128107668971721) (lf 1116992771199549494) (lf 128107668971721) (lf 128107668971721)) (node (lf 132507192090799) (lf 6936777493816350752788) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 3825410069) (lf 900827138461597726) (lf 3825410069) (lf 3825410069)) (node (lf 64324987297813) (lf 927847081589604380) (lf 64324987297813) (lf 64324987297813)) (node (lf 1080978823360086160) (lf 950362884998135822) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 2040055) (lf 8781496947082539794470) (lf 2040055) (lf 2040055)))) (node (node (node (lf 13221601413) (lf 3277077) (lf 13221601413) (lf 13221601413)) (node (lf 88859811120685952419553314) (lf 8855193839290336739344) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 33539064504365) (lf 8855364983772758523934) (lf 33539064504365) (lf 33539064504365)) (node (lf 1925351) (lf 1098994320306765886) (lf 1925351) (lf 1925351))) (node (node (lf 42334217707533) (lf 3277117) (lf 42334217707533) (lf 42334217707533)) (node (lf 24741897609229) (lf 7379454317788934766616) (lf 24741897609229) (lf 24741897609229)) (node (lf 1581246) (lf 7600923344060025405484) (lf 1581246) (lf 1581246)) (node (lf 132506789159081) (lf 936842190377009164) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (node (lf 35737416605713) (lf 1116985074618007580) (lf 35737416605713) (lf 35737416605713)) (node (lf 8634004080183119200394) (lf 7527172407557188288576) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7584161841) (lf 8560036937906308562980) (lf 7584161841) (lf 7584161841))) (node (node (lf 10671579283) (lf 1116999921515298860) (lf 10671579283) (lf 10671579283)) (node (lf 1098981675319574676) (lf 1135023662652096540) (lf 1098981675319574676) (lf 1098981675319574676)) (node (lf 9003002018649834406084) (lf 950350791846445092) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1121531563521933528) (lf 882798990016839722) (lf 1121531563521933528) (lf 1121531563521933528)))) (node (node (node (lf 13355835527) (lf 3260709) (lf 13355835527) (lf 13355835527)) (node (lf 26940786663461) (lf 864770297587777552) (lf 26940786663461) (lf 26940786663461)) (node (lf 95509714830349899516968988) (lf 8855220874082240544808) (lf 95509714830349899516968988) (lf 95509714830349899516968988)) (node (lf 15638241477) (lf 936830095480487944) (lf 15638241477) (lf 15638241477))) (node (node (lf 918828891648401540) (lf 3391821) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 1433647) (lf 9297942723055982067736) (lf 1433647) (lf 1433647)) (node (lf 125908377215173) (lf 7084360467899201519662) (lf 125908377215173) (lf 125908377215173)) (node (lf 16040943787) (lf 9002857861673805905932) (lf 16040943787) (lf 16040943787))) (node (node (lf 46732801187861) (lf 107212584484888) (lf 46732801187861) (lf 46732801187861)) (node (lf 92484965266054652776169490) (lf 864786790262095900) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 14832738445) (lf 9150666030031676768320) (lf 14832738445) (lf 14832738445)) (node (lf 68727329169461) (lf 936846590034198564) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 87421510402190) (lf 1116998268757737507) (lf 87421510402190) (lf 87421510402190)) (node (lf 105015642841255) (lf 6715389548831227346974) (lf 105015642841255) (lf 105015642841255)) (node (lf 1728663) (lf 116012436733990) (lf 1728663) (lf 1728663)) (node (lf 68727732084797) (lf 127550328602672) (lf 68727732084797) (lf 68727732084797))))) (node (node (node (node (lf 1106053) (lf 991345) (lf 114361826246712) (lf 1106053)) (node (lf 532497) (lf 756683904920027152) (lf 532497) (lf 532497)) (node (lf 31339638497305) (lf 8855247890182446678046) (lf 31339638497305) (lf 31339638497305)) (node (lf 2056413) (lf 14161674288) (lf 2056413) (lf 2056413))) (node (node (lf 110511187370117) (lf 3244337) (lf 110511187370117) (lf 110511187370117)) (node (lf 92919941079177) (lf 810731499300290584) (lf 92919941079177) (lf 92919941079177)) (node (lf 106115691372719) (lf 783720897055146028) (lf 106115691372719) (lf 106115691372719)) (node (lf 16577847527) (lf 1044909887320424456) (lf 16577847527) (lf 16577847527))) (node (node (lf 113811198828687) (lf 3490135) (lf 113811198828687) (lf 113811198828687)) (node (lf 91277957943849737030778894) (lf 9150449835259330035736) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 1477237857281687620) (lf 1135006070465839156) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 1135039063198040236) (lf 747678905225494548) (lf 1135039063198040236) (lf 1135039063198040236))) (node (node (lf 10268893331) (lf 113262784528412) (lf 10268893331) (lf 10268893331)) (node (lf 29140480991253) (lf 954863182198259740) (lf 29140480991253) (lf 29140480991253)) (node (lf 132505178595533) (lf 950363984107126792) (lf 132505178595533) (lf 132505178595533)) (node (lf 134705544077493) (lf 114360349753382) (lf 134705544077493) (lf 134705544077493)))) (node (node (node (lf 1409392645) (lf 3227913) (lf 1409392645) (lf 1409392645)) (node (lf 125906229469349) (lf 6715326490739862650896) (lf 125906229469349) (lf 125906229469349)) (node (lf 67624059232299) (lf 7527136360068471586846) (lf 67624059232299) (lf 67624059232299)) (node (lf 827459) (lf 14161674296) (lf 827459) (lf 827459))) (node (node (lf 10403029131) (lf 3211577) (lf 10403029131) (lf 10403029131)) (node (lf 90068884532266470469812234) (lf 711652307900809240) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 35738222010417) (lf 7084369473998944649260) (lf 35738222010417) (lf 35738222010417)) (node (lf 136905372803303) (lf 738667307924226060) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 3288473613) (lf 3309929) (lf 3288473613) (lf 3288473613)) (node (lf 26941189365801) (lf 1080950779503951900) (lf 26941189365801) (lf 26941189365801)) (node (lf 7969930299079227113608) (lf 8855301946572114755638) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 16175194287) (lf 882786895388934164) (lf 16175194287) (lf 16175194287))) (node (node (lf 84122774184073) (lf 1116999920575774750) (lf 84122774184073) (lf 84122774184073)) (node (lf 103915996995749) (lf 1135012667535654940) (lf 103915996995749) (lf 103915996995749)) (node (lf 1745107) (lf 950350790772703252) (lf 1745107) (lf 1745107)) (node (lf 16577880247) (lf 93462246850602) (lf 16577880247) (lf 16577880247)))) (node (node (node (lf 7231862348606289805445) (lf 3391773) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 96218610196615) (lf 6641602564839673528336) (lf 96218610196615) (lf 96218610196615)) (node (lf 68723570860077) (lf 9150539910550412492830) (lf 68723570860077) (lf 68723570860077)) (node (lf 1925315) (lf 134154580263028) (lf 1925315) (lf 1925315))) (node (node (lf 81000834017446539126980612) (lf 3547567) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 33538393350157) (lf 6641602569237720039448) (lf 33538393350157) (lf 33538393350157)) (node (lf 1614019) (lf 9298023798844391161900) (lf 1614019) (lf 1614019)) (node (lf 8855486620552901755048) (lf 846753699786522636) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 62126769446953) (lf 819749693805658140) (lf 62126769446953) (lf 62126769446953)) (node (lf 1495237412451287052) (lf 9298059838636526469184) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 16175145169) (lf 6936741473815424745508) (lf 16175145169) (lf 16175145169))) (node (node (lf 15944730714125) (lf 878307492533633076) (lf 15944730714125) (lf 15944730714125)) (node (lf 34638441930803) (lf 6346436652957855711262) (lf 34638441930803) (lf 34638441930803)) (node (lf 9003002017000365523092) (lf 950362886474530852) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 136905708339416) (lf 7231970447087142141994) (lf 136905708339416) (lf 136905708339416)))) (node (node (node (lf 1122313) (lf 3211559) (lf 1122313) (lf 1122313)) (node (lf 31339370061863) (lf 7527136352371890192400) (lf 31339370061863) (lf 31339370061863)) (node (lf 139100905971885) (lf 7084360464600666636328) (lf 139100905971885) (lf 139100905971885)) (node (lf 1876133) (lf 6936723444023752441864) (lf 1876133) (lf 1876133))) (node (node (lf 43433863553039) (lf 3359055) (lf 43433863553039) (lf 43433863553039)) (node (lf 61026184060971) (lf 9150395792063801491480) (lf 61026184060971) (lf 61026184060971)) (node (lf 8412670172896167502018) (lf 7379562416274619760686) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16175161549) (lf 765690005200125966) (lf 16175161549) (lf 16175161549))) (node (node (lf 83418980840616371656237060) (lf 878301993096364056) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 133602945179827) (lf 1116988373152940060) (lf 133602945179827) (lf 133602945179827)) (node (lf 1504262753983479878) (lf 9298276018015710412876) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 112434676557187076642734132) (lf 1044925280483213348) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 855771350710796430) (lf 1080973874818842696) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 855784546461073558) (lf 7822194193255813709854) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 1108004269683425430) (lf 116009885630506) (lf 1108004269683425430) (lf 1108004269683425430)) (node (lf 16980549853) (lf 114361826246704) (lf 16980549853) (lf 16980549853))))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 114362363183160) (lf 1138823)) (node (lf 417827) (lf 819734300642738192) (lf 417827) (lf 417827)) (node (lf 66524816023593) (lf 7527091324072197799966) (lf 66524816023593) (lf 66524816023593)) (node (lf 1728667) (lf 846774592051052594) (lf 1728667) (lf 1728667))) (node (node (lf 110512261243017) (lf 3227955) (lf 110512261243017) (lf 110512261243017)) (node (lf 92919873962120) (lf 900803493189877784) (lf 92919873962120) (lf 92919873962120)) (node (lf 12953575599) (lf 9150368781461153497132) (lf 12953575599) (lf 12953575599)) (node (lf 15503777959) (lf 8781496930589865377800) (lf 15503777959) (lf 15503777959))) (node (node (lf 7600842271574581174410) (lf 3490139) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 105015105904783) (lf 9150539907251877609496) (lf 105015105904783) (lf 105015105904783)) (node (lf 128106595147973) (lf 7822284277342989189172) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135039062795190444) (lf 765693304271880212) (lf 1135039062795190444) (lf 1135039062795190444))) (node (node (lf 10671546515) (lf 138551552344092) (lf 10671546515) (lf 10671546515)) (node (lf 33538930286613) (lf 105557411708956) (lf 33538930286613) (lf 33538930286613)) (node (lf 132505178595473) (lf 1098994316682887176) (lf 132505178595473) (lf 132505178595473)) (node (lf 9150688575524852891828) (lf 846767993437749286) (lf 9150688575524852891828) (lf 9150688575524852891828)))) (node (node (node (lf 4630683653) (lf 3244301) (lf 4630683653) (lf 4630683653)) (node (lf 1026919682631073957) (lf 8855148803294062952464) (lf 1026919682631073957) (lf 1026919682631073957)) (node (lf 94905178124558541550665754) (lf 9150449838557864919070) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 843843) (lf 950367286131720252) (lf 843843) (lf 843843))) (node (node (lf 11476787339) (lf 3359035) (lf 11476787339) (lf 11476787339)) (node (lf 1053937981860438154) (lf 9150296712871999160344) (lf 1053937981860438154) (lf 1053937981860438154)) (node (lf 4362543153) (lf 8855256905078282829868) (lf 4362543153) (lf 4362543153)) (node (lf 136904835915945) (lf 8560027917512914272268) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 114908697059465) (lf 3342703) (lf 114908697059465) (lf 114908697059465)) (node (lf 35737416622121) (lf 783718697226534940) (lf 35737416622121) (lf 35737416622121)) (node (lf 8560262142083443753096) (lf 900825483422728250) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 16040911055) (lf 9002857866071852417044) (lf 16040911055) (lf 16040911055))) (node (node (lf 118757524684948) (lf 1080971124227833896) (lf 118757524684948) (lf 118757524684948)) (node (lf 134702322573477) (lf 1080976068271767580) (lf 134702322573477) (lf 134702322573477)) (node (lf 1744981) (lf 116008409301012) (lf 1744981) (lf 1744981)) (node (lf 2039929) (lf 1044928579018031146) (lf 2039929) (lf 2039929)))) (node (node (node (lf 2617368583) (lf 3408159) (lf 2617368583) (lf 2617368583)) (node (lf 127005338427527) (lf 6641611572038928285712) (lf 127005338427527) (lf 127005338427527)) (node (lf 68723839311925) (lf 9298275992726942973982) (lf 68723839311925) (lf 68723839311925)) (node (lf 7852597349) (lf 6936606350433440595976) (lf 7852597349) (lf 7852597349))) (node (node (lf 95117487743109) (lf 3260741) (lf 95117487743109) (lf 95117487743109)) (node (lf 11611234469) (lf 7379472332187444281368) (lf 11611234469) (lf 11611234469)) (node (lf 46734412161093) (lf 8855392013067104190508) (lf 46734412161093) (lf 46734412161093)) (node (lf 1925227) (lf 9002812825677532119052) (lf 1925227) (lf 1925227))) (node (node (lf 12013756563) (lf 3506557) (lf 12013756563) (lf 12013756563)) (node (lf 91882494649641645491191848) (lf 927836086473162780) (lf 91882494649641645491191848) (lf 91882494649641645491191848)) (node (lf 13758980293) (lf 9150503900445091135552) (lf 13758980293) (lf 13758980293)) (node (lf 16443662515) (lf 801730896981262372) (lf 16443662515) (lf 16443662515))) (node (node (lf 4093878285) (lf 116561319460922) (lf 4093878285) (lf 4093878285)) (node (lf 34638441930791) (lf 756691602709479454) (lf 34638441930791) (lf 34638441930791)) (node (lf 974871) (lf 1071972720797663268) (lf 974871) (lf 974871)) (node (lf 8255332411) (lf 9002857878166480322602) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 79790579942186610048679940) (lf 3326247) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57728185999399) (lf 9150449830861283524624) (lf 57728185999399) (lf 57728185999399)) (node (lf 138551351550124) (lf 7822284270745919422504) (lf 138551351550124) (lf 138551351550124)) (node (lf 1892455) (lf 765686707202113544) (lf 1892455) (lf 1892455))) (node (node (lf 81604190059559036492267526) (lf 3490127) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 34637904994319) (lf 9150404799263056248856) (lf 34637904994319) (lf 34637904994319)) (node (lf 8412670172895966150788) (lf 8855301942174068244526) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15772262573) (lf 846754799298215950) (lf 15772262573) (lf 15772262573))) (node (node (lf 117108257235077) (lf 1135014318682636312) (lf 117108257235077) (lf 117108257235077)) (node (lf 133053122248883) (lf 864790088797028380) (lf 133053122248883) (lf 133053122248883)) (node (lf 131405666967755) (lf 9298239993616737894484) (lf 131405666967755) (lf 131405666967755)) (node (lf 139104664576213) (lf 8560136017098110894116) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 253981) (lf 1117024662070427760) (lf 253981) (lf 253981)) (node (lf 1107989974220062870) (lf 6641611579735509680158) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 16711885001) (lf 950362886877184042) (lf 16711885001) (lf 16711885001)) (node (lf 1139548161054572732) (lf 127557308317744) (lf 1139548161054572732) (lf 1139548161054572732))))) (node (node (node (node (lf 1597579) (lf 3252619) (lf 936856487249608764) (lf 1597579)) (node (lf 88255274414894044227608610) (lf 954842291477118992) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 94300641436780481776877608) (lf 9297978755151535980574) (lf 94300641436780481776877608) (lf 94300641436780481776877608)) (node (lf 1126020867216195738) (lf 950367285460631602) (lf 1126020867216195738) (lf 1126020867216195738))) (node (node (lf 7379454317793297612932) (lf 3391797) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 127554691563656) (lf 1080947480969052184) (lf 127554691563656) (lf 127554691563656)) (node (lf 12819292319) (lf 7084360466799689891884) (lf 12819292319) (lf 12819292319)) (node (lf 66528037642281) (lf 1071971069651173384) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9346855575561) (lf 3162467) (lf 9346855575561) (lf 9346855575561)) (node (lf 131404458746023) (lf 783713199668314140) (lf 131404458746023) (lf 131404458746023)) (node (lf 128107132035269) (lf 8855392017465150701620) (lf 128107132035269) (lf 128107132035269)) (node (lf 61029808201775) (lf 81367618945044) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 12282159239) (lf 878300893987373086) (lf 12282159239) (lf 12282159239)) (node (lf 64325255864341) (lf 136347495383068) (lf 64325255864341) (lf 64325255864341)) (node (lf 132505178546321) (lf 950349690858405902) (lf 132505178546321) (lf 132505178546321)) (node (lf 8121147447) (lf 7010609516003201613862) (lf 8121147447) (lf 8121147447)))) (node (node (node (lf 11074084997) (lf 3162383) (lf 11074084997) (lf 11074084997)) (node (lf 1368103) (lf 6420223621556246741008) (lf 1368103) (lf 1368103)) (node (lf 35738222026805) (lf 7822338308443889827870) (lf 35738222026805) (lf 35738222026805)) (node (lf 1892581) (lf 1098994320172548156) (lf 1892581) (lf 1892581))) (node (node (lf 7453250302387237781643) (lf 3506491) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 26941055131685) (lf 6641584554839210524696) (lf 26941055131685) (lf 26941055131685)) (node (lf 12953567420) (lf 1080958476085575724) (lf 12953567420) (lf 12953567420)) (node (lf 136904835899593) (lf 6567806579146423091212) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 936828446616682632) (lf 3228021) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 62126769446959) (lf 864783491727163420) (lf 62126769446959) (lf 62126769446959)) (node (lf 5302214667) (lf 1080969471201902650) (lf 5302214667) (lf 5302214667)) (node (lf 1974385) (lf 747687701318516772) (lf 1974385) (lf 1974385))) (node (node (lf 1269787) (lf 878307491996762156) (lf 1269787) (lf 1269787)) (node (lf 134702859460757) (lf 1117005965339246620) (lf 134702859460757) (lf 134702859460757)) (node (lf 1531287650685304852) (lf 116012436586516) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 8121032761) (lf 936846590436851754) (lf 8121032761) (lf 8121032761)))) (node (node (node (lf 11208302727) (lf 3522847) (lf 11208302727) (lf 11208302727)) (node (lf 1035923583082487942) (lf 9297942718657935556624) (lf 1035923583082487942) (lf 1035923583082487942)) (node (lf 68723570810909) (lf 6715398561528040243240) (lf 68723570810909) (lf 68723570810909)) (node (lf 7852564517) (lf 6936615357632695353352) (lf 7852564517) (lf 7852564517))) (node (node (lf 918813498284261508) (lf 3424585) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12684992677) (lf 9150359763266782461976) (lf 12684992677) (lf 12684992677)) (node (lf 97926681079912863791333380) (lf 9298239971626505338924) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 1925323) (lf 7231970430594467725324) (lf 1925323) (lf 1925323))) (node (node (lf 46731190542357) (lf 878297594512916496) (lf 46731190542357) (lf 46731190542357)) (node (lf 91882494649641645356941328) (lf 1135001672419213340) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (node (lf 14832771277) (lf 9298086860234290741312) (lf 14832771277) (lf 14832771277)) (node (lf 2007157) (lf 1044925280483147812) (lf 2007157) (lf 2007157))) (node (node (lf 2080563215) (lf 918841539252813888) (lf 2080563215) (lf 2080563215)) (node (lf 93694038668630720082395158) (lf 9150341752166807830558) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 2023641) (lf 950357389050527782) (lf 2023641) (lf 2023641)) (node (lf 16980599019) (lf 1071954575231434800) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 79791760605869320014209028) (lf 3260715) (lf 79791760605869320014209028) (lf 79791760605869320014209028)) (node (lf 57727649128485) (lf 9298113855443775946768) (lf 57727649128485) (lf 57727649128485)) (node (lf 35738356244535) (lf 9298059825442386935848) (lf 35738356244535) (lf 35738356244535)) (node (lf 7449927751) (lf 74770549178376) (lf 7449927751) (lf 7449927751))) (node (node (lf 87420906365063) (lf 3424597) (lf 87420906365063) (lf 87420906365063)) (node (lf 25841409253391) (lf 1080947480969297944) (lf 25841409253391) (lf 25841409253391)) (node (lf 15503794375) (lf 8855392014166615818286) (lf 15503794375) (lf 15503794375)) (node (lf 16980517069) (lf 8781496933888400261134) (lf 16980517069) (lf 16980517069))) (node (node (lf 954862087250813074) (lf 107214061027356) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 1482805) (lf 1080962874132037660) (lf 1482805) (lf 1482805)) (node (lf 131405532717199) (lf 950340894362599432) (lf 131405532717199) (lf 131405532717199)) (node (lf 139104933028053) (lf 765703199339659302) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 532511) (lf 5829855753602429288464) (lf 532511) (lf 532511)) (node (lf 66524279136309) (lf 9150368773764572102686) (lf 66524279136309) (lf 66524279136309)) (node (lf 680011) (lf 116012436766762) (lf 680011) (lf 680011)) (node (lf 16779231470) (lf 114361155125298) (lf 16779231470) (lf 16779231470)))))))
set_option maxRecDepth 524288 in
private def p33306 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0xb0c73e86e1019a3a841de90b7057105b602483bb047903363af82bd1d0a0b0c73e86e120861064132906d1b26056420d823d075e3a24746814910423a6c2b185490aae0ae43f680a5016e1c3c731873f0246074c066816d106a41ec40d85090d8e24ac74e87bd0d5505b60b680cd108a251c41b4563899e13dc38a907d0c4617c42e545578ac6155c30f4c5b902e224c1b5482182921d5415e84cd0cba16e446b84e30a92032438a87e51041106e74282c31cfa0af420d44199d0a106415e866f047200440228e59058641dc73e4943929e224a412c4a9084a118a20cc4191d1920863b6816d0c6320944a1441988323a4c8648ea118ba3964410862b0c62197474d9067217a0b5c73e90c701520ab443c88171066231473383b50fd2316a462ce5901523a4c74281d9005e20e2410c4191d26432475087e9104121260eb8462907304bc06548218cde317472c8e8508323a4c25790c91d4241b462d90cf109208ec16b83b51cfa431c7338215015207640178467118623144638817103e208443c893f10720ab406886390a921db42db85b91d36437626784f6a19f317472c8e8508323a4c25790c91d4241b402680491d36399c0ec85b908ce231440f893f0f761dba62dc66f083243247448c5b109208dc02483c698b7085c74284191d2612bc83682d71cfa431c62d50cd80d617ba84ac6870d9d421634386cc928324d44a04c5d808a0b844244c5b884e427c8428464909319bc11c4419a1923a847428d93219e0eec7338e8d0832011416e823920ce19a474d8e9d0b720a243de8c5b1092317220cc2df083219bc866441b80220ae220cce5905be419c74d90c91d42197486783bb1cce00bc26685b920da0ebc7448e8d11ae138c0a487551d0a39f4863866f0472003c84a88171086222c49d816b02da1dac062841b08320d5284ac0a9219e0eec73383af1d1205248648ea10eaa085c746906d1d0a21e44499095055a0dac84586d907a23a6474f8e710d260c7c12f48d782921d5410b88d111ae205c4108893108e25041b5876b081205aa867c66f05be08da864d0c905ae433a86dc06504bd436641a90d792a2223286ac2e71d0a0bd41798e9f1cc6434e05b9046a1a3096c12e80170c8e0aea867d0c90ce6433611c90cb802241da864c67320da3a1473e8215218e432411b823907820edc1de80451cce3a347448e931cb212bc2139086a19339f433982df1d2643242138e89076e4174009823aa1930b8472c82df1d26431c73e821520da3a1486583c12192399a863ce7d1d0a1b5417690c700ca398a865c2e11cb20b7c7498e7d042a19cc8368e850476003c0248e67218e432684384af1d19431e73e8e8505ce1b54177825f0d263a7a862c0190305430e2139098a183253c43650bf8cde08da85ec04d0cea08ea438c81f10e142ee44189278c7a209c49350b9808a08f285bc2bd216b0044859c66f047941b68368e8906fe3a341c08385070e3a4c7338ea1009219cc858c2df047942be02490ad8ce608f2855c4d100ce16043488506a1531b7436f861ea14f138474d509fa13e3a12852c8cb0919424e73e90a51d0941b68498e6706fe41b2852c6d505d60f9c74c506d82a60dd4024906ca1470d5c850c86d129e222a84dc6730eae08f40098378a127424c84d8e8ca13f425484ec2e11cb1426e1cb909985be3a4a84bd07d0a121aaa849ce8d073e424c750509581520b0c154509386fe416a848c86f211f254443d508d8c8e0ada845c42508623a241d78e9286cf05241b3489990422262844c2b70dce3a7a843c1d901520b2423182a9210b41d44615083929e22b2840d075106541fe1d79056a0fb133c026867509e541ee2db85b91d3641e6267804d0cea13d283bc6e1057121262f985cc904b20944245075929e21e2839c86f20e3254444a506f842e0014028836b079a0982836c18302f606542fa81baa0d700141b55069802e0ada41dc91b107523564a388d4a0cf013433a8238a0cb011406e50638b722b6a830c3d11d1921964a38864a0bf1bac05e82b8a0bb1d5c1bd505b8ce61d5c1bd80130479248e40f89230c7941667318e9f016e1b9c15b505786ea0ddc009864304793a0e14883bd1d3a3a843a186570cf21a92171c2e30e271c4c32087168233085402b82ff0491045e08b8017023139ee3ab83b70f2d3986203841b15e5397602a867b0491396e14e82970cd21b2a181c3031cb639ec1768e609cb70bdc1758e5a86073a0c72e83031ce941562ed80b50172187a829c0b720a31b8415d4f3d8582109c64748e19272238236ace711d0a0ba473e46d38daa18fc36945238426084410a8f3c8a2f148c28b85eea09f1b9c39e46e58392008a29bc4ff0a02098a298c5370bba14c2371c6e50dc6187a826c5f903751ab64aa88fc8d571ab431486aaa09714ec2a748f78bde1fe430f4829905223da824c4fd0a8216342c24e6b9cd639fc13b8e86a08f1b9c15d50458bf606ea0dec1c3089210da0d9c1bd0bc206ca821c0bb057141063998735022940fe1908262a07b1994365503b8de61c1432950398dea1c1c32943e386c60f8a81bd03703fe083c51c5037986e07f453b4d0ba06e342c69883fd1a3540de5878af707f22bba685c40d0802342a059ce67034e3a32057c0af0166187a81ac6412067012411e503182a60de2817c2110441) (ReplayFast.packedGroup 6 0x398c19184c919211c5e31287f688cf3a147468419053a19a411e8e7107a23a241d78e93095e0edc7508a4d1cce123417b86d5019a099444588c306aa119c08e81d901ba3962246d0610c6a3cf4744848d0e2e004417b86d51ce2033420c82651d0a3a3414e8669047a0ed41d783b71cce3a4c75084af20d621e440b888b118624ec1aa90610c521a0474f88251cc6048c72c906d10421fa43b644679d0a12bc066906d0fd2119a412c2f71cfa03348368e85015a0c8c72c8e9903b22092830cf3d1d1200442468419053a19a411e83af05ee0334132906b10f2205c41983b51cce41847388e7d0232398c05688c4a0d7418438b80a505ee1b547388e7d042a033420c826505520ab484586330db23a6408c8e9f0646398a830cf3d1d121234052801105ee1b5473e8215019a41b4436886f102e206c419893b10f60ab431586390cde08f41da83af076e399c7498ea10fd22314410876c9e7b123405282f70daa39c473e8215019a41b479e886f103621ec44a82a9055a109c31c8e930cde05b47338e8d02920f441b54f3d814a416417b86d51e79416617b86d51ce239f410a80cd0832099483686330c6a0ab443d887d1036207c746886f112e4182246c2f70daa39c473e821508320994836848d1d12232c43d887d1036207c437889720b218d4746906187a241ac122505985ee1b542468e89119621ec40d886f1e7b39c473e821508320994830824691970bdc73e82152186427a246c48d05be3a4c20c82270e2e029400e82f70daa39c473e821504ca0b8472c8f3d08320bdc73e8215019a0994742886d10de205c40d888b10f6427c15684250db23a6474f83231d1a398c25790ce891b0b7c7498717014a0bdc36a8e711cfa0854066841904ca3a143198681055a3a7c43c887b102e206c746888b119612bc1aa82e11cb2048c73183231d3210941eb848c99cb04bc1aa4a518832089c1ba47179d1a106438b822705ee1b5473e906d14a23a2484c842719c9294620c8717044e0bdc36a82df14a23a4a79ec247079a0dd26c9c0b30839294600e82f71cfa41b474284af19ce33941ba842509263a62526c3b520c23a2238bc2f70daa1c5a49ec36b20e6091238bc7171cc6033474281290286293240ac81500191c5e17b8e7d019a41b46458e85015a396438b8e931e7a3a241da8e6703b22d2a38bc419019a41b4645822f02da399c0e98b4a85ef1064132906d1d0a3a3416b90c9045e0bdc25784ab1d263a640b683bd075e399c7508e8902921d5410b87171ce243541e8836b112a206c4378247048a1a0402b8e9f1cc60c6486947179d1a3a1417b84ab1d320b5c18882f98dc20ad217bc2d7019a3a1417b8e990e2e39c418882f9016202dc72c813f1cc6048c52682fb1d3e20d637382b485f30bdc74c87171ce20c4417c471785ae41dc746871707a23a2486a83cd04260b5c066841904ca3a1400e80b1016e0df472c8e630c9a048c15a83552142364a38bc2f71d320b5c0668e85219602c405b8e59027e398c09182f3149a294c2478a5085f30b5c15942f785ae3a3420c82651d0a438440b886d05ee39c410982f107ae1c5c12382450d02015c82c42f7a11220d417c80b1016e0bda17cc2d7019a106474290df196e24f412682f8a1bf10641488e9d05ae3a143a18e9f14ab1b8418a82b6927b32541268cb6906b422416b8e8d079a0f3c744883514aa24f417b4a558626019415b864704c50bde72c841905223a7416b80cd1d0a398c09f82f70246293452a83150e863a7a41ad0c9075e3a4c1da8e67019a3a1405280b1016e437c72c8e63111a048c01781d9103620d40655089a1c2205c43682d71d1a033420c82651d0a432c05880b71cb204fc731812305ee293438b8e7105220c543a842f985f24222870c88b2196437e066841904ca3a1405880b71cb2398c17b90cf82460d52865c2d720ed432616b90c90cd2432c11e4a4f9cb203348368e851cc604fc0918a4ea193432416b80cd083241b47428e9d053a0c5474f87430ea2329a864c2d7216a431e37082b6a16b0b5c85a50bd84260f441b44d9385ce1c5c02b8e991b26092285bc86d129e222c1aa48199032003284bc66f0e1d295e72c906d1d0a398c09f812305e6295a741c1e50221033633782bd1d0a033474982cf0582396449e8e7c9b271a0418c8e9e927b02c483b471785ce084c1eb8247048a1a0402b8e9f0636398a1a5c7430d49033615e816d1cce0334012802f006e396474d856501ce047438b40cd857a05b4733906d019a3964022823d077a0ebc7508e891d1a20841a587170a92159474d865d11ae106a38bc16d1cce011411e83bd1d4220846c980e5016202b473e8e631d061c5c39f893c9d071fd43f680ae927b0ef475083af1d121d54746841904ca41b474287150db63a7c84b8e9d053a195c3de876b1d0624f44a8892aa12f3a14176841904ca0a44738868109720464271d0a106b90d2e15e80cd1cb2011411e8e8d075e3a241de8ea102da399c742811d0696138c2a480e1015a158e0948e6289c7011441081490eaa085c20c906d09c6158c40b8e9d11260a441b583d11ce120862db85b91d3613de267856509ed158e3de86570eaa1064132906d11ae1dac20d893d1d36206c2b2892b212d138e468841b1d361594073441b899a19742dc84e2819b0af40b68e671d0a)) (q (ReplayFast.packedGroup 6 0xc744deca4f008a42ca004c41903f20a4474e82f71cfa085406683bb077a399c75087550cae26ec40b8879123e0ab4004863c937710640fc8e8d05223a743de865704ca41b4494893b0d521dae3b5850920f524f61f3907e918b10640fc82911d3a3a3406682651d0a12bc23386d5076e3a8432b87bd08ca3a641f38563104a3a7c3a183570d4a2256447886d928e24b2412c1f907ce158c20c8e8d05223a7475087bd019a0c7c3498c9704c600641be87590f91158e0fc82f71cfa158c742446588ce0bdc73e8e8505d6422c23246d588ce3a1417b8e7d1d12109c232863785d618dc74c44658832119c1178e8503f23a3425782911d3a0bdc73e8215019a099483682ab10f2205c44588c306ae119439f87430fca3a7c36d870e8c6f07e417b8e7d1d0a0b9c17782ed1d3e398c349806504c60fb406689bd03f21a4c20c822f05223a7474686db0ca61efc66087750f9112360fc8e8508320a443a38e9c88cf0bdc73e80cd20da119c74484271939119e742841903f23a3425782f71cfa0854066906d091a3a64175842519160aac12688792136205c75088c308cd12360fc82f71cfa03348368e85091a0f9c2b1c2ef05da3a7c73182a78d26019481f4243842a1094254908683f30bdc36a8e711cfa0854066841904ca41b4746829d0cd207e41218e8907a2091c437881b10f622541538e93084e42f431c82aa854f232c17b8e7d042a0334836816d1cce05241b586390eaa0ab475080a9077a42e472c424383f23a3417b86d51ce239f410a841904ca090c74c83d7048e21bc40d887b054e427c2129098854f106413282f71cfa085473886d503f23a341218e9907ae091c436881711863a1425580cd20da0a9c1d783b721163a4c75084678fd21192153c41904ca3a3473882431d320f5c8368e8509560bdc73e82150daa07e4123886d102e22b420f87b7019a222c1ab873f10de206c43d88d1053a19a44dd8c8b047a0c9c0128045009a01243438e591d36399c72d80a90a120ab4315905b09c216e4750424388320a743348e8d05ee1b54066906d1d0a090c1538467095e3a4c1d78c8b047a0c8c0228a4e88cf090c17b86d5019a41b424683b708cd12362b18c9e88cf106414e8669054e1b6c3a482430e1e1fec388862520da033417b86d508ce1fda153c24303f21064746848d05ee1b547388e7d019a09948368e851d3e1b6415384670c6e205c419888b06aa04744628825193d231674f8e8505ee1b54746841904860a9c06682651cfa39c40fc86d90c6e205c4458355023a20cc8368467091a158c412c22d076a399c06e88c48c6f085443688790492000c15645639916123c82b4467875e41fc645848f193d0a9e25c8e84848707e474682f70daa39c473e8215019a10641328e8504863a7c36c82a70492000c1568879102e222c25b82f708321b5406682651d0a0d54170812f1cb10a9e17b8e7d1d3e1b6410a80cd10de206c43d8824848710641138e8d1ce241b47428243054e398c16f82e11d26396452b813f095e048c2478a60854f106411382f70daa41b47428323096e124c673424385ee1b5473e82150486427c23382a71499119e20c822705ee1b541ba81531cce3a3406682651d0a0b7c1708e931cb200bc25781d908ce0d5486c80ca88cf123417b86d520da3a1408e8123127a398a121c419044e07e4746848d05ee1b547388e7d019a09948368e8510f221ec40b881b111621bc08c8e6305be3a4c2578355023a24f20fcce8d05ee1b547388e7d042a3a14319863703f2119c1e683d104863a24526887910fa205c40f888b103a158c2578e9305ba294472c814702a602a4006802f1ccd293617b8e7d042a0334412c8250559158e7468e7108ce0f5c74c83d11d120f3420c81f9044e1a0474f848d05ee1b54066826520da3a141aa811d0ac624f61918ce706ea006424c811088cf07e417b8e7d08ce2096054909c904319341bd4467883207e411382291ce21a0474f86770c6e18cc3148e8d091a0bdc36a8e7d042a0334132906d1d0a41641568e8910f221ec40b881b111622b4468886f048a000402880571cc6208474c84ab08ce0d5c20f841d1cce1cfc3db81a302a6060472d80230b6e142426790a69043123417b86d5019a1064132906d1d0a0c8c67184b706aa339c08e84910221119e0ac82f70daa39f410a841904ca033431982ad10f2205c4568e8d20da3a142558d9283f339c43408e9f0cee18dc319862908320a743348e8d05ee1b5473e8215019a09948368e8503f20094022804d009208b472c8a4f1d36399c64580a9064641641568e991d1221e425583d7102e222c45688d106ae107c39f87b71cb6142427085b70b7239ec75041f98c6a106414e866905ee1b547388e7d042a0994836823d08ce07e474983af02da3a2473390590292000c49e41f988ce106414e8669047a39c43408e9f0c663a3417b86d51cfa0854066826520da3a14257882105560ab4845800301563a641228e63064621b46488c8d102e124444588ad17c60d540fc841c90433a1474684af08ce106414e8669047a39c417b86d51cfa0854132906d10f221ec40b881b115a21bc20e82450006416474483b50165119e17b86d51d1a106414e86690c6639c43408e9f047a0f4474483af1d263a1425783d71d3239f410a80cd08ce205c43c82ad0156) (ReplayFast.packedGroup 6 0x246c411478d8f1a43fa899c6630ca5172e2d786230b9544c6049859f028544be2fc8093028a050c05680e5008e010c29785eb036944b648e8902a2572564477512980760372879c5af21e5449e2d681670eca16fa86cc5af21b139f62d78e7ca24b1cbc40151238bc217b43e551218c3e1bb437f8546a23f1ea435787c6a23b0814529511b8f4e200288cd1190f9543ce3bf90f2a1ff16bc31190fea22f06440f381bb036e03e488b4e6b9f220a3473551198df21bb4876511782e24422444c8cf1111445612083e4a227080c56a50d78b5e43fa28dc5410c3d0fc628d85ee87df0fbc2f683f0966b1ecc59a487b90f6435c1aa51118bea06da887c57d022d44363089088a217024c826494b8d5a252a884c0870102008a883c437114e22e64aa88b8a20b16b426b85baa20700ec07048a592b2229282cc735179d316627c890792b2241c2ec4bcf8f5a1ec432945cb8bea172a47ac93911e92cd63ed880095771e3431187f693672cd44d98bce87c71e7c1ff83e2947b11ac26449b3966a26cc2f0820718b2177c87549b3966a416424c89b30406081455d8a3d032207a40f68e85038e03fc0118087037544061b181bca1ff05e42e550fd815e008a87dc5970b1143e63d587caa1ef19a411b50f58dda194a879c6230b95217e467885ea1e3190436750ef8c3a1fda454c94d115143b63d487a50ca524fe4a3893ea1d71264400861d03d143a63f187e10ca5439e021817b003a0392872c5b30fc21d72871c3071fe543862d786210b95437e2d785caa1b313942e350d58b2215042b450c98cc61c3a861c5af0b8d42e63128cc18db61d2466050a782a60dd2852c4a101471cbc40240a18142003c0514f3d8d723cf2066c6870cc6033284fc7350e72194a84ec7750f0a194a84cc7a70ee21df43ed87ff21271c943948652a11717ec0db5089833a07a2841c5fb1d4141ee0e480f903cd41b62fb86c30f9d41ae3618750a0d30d8c1d550618a2a23f647e905b92aa237282bc5fb20ad23fe4a688fe909723f44aa884aa0b331641038b34979f07dc5e75057832206da81fc6870ffd3cf63d386af0ca61f8c39287fe9d4306540db4e9f8b5e1e0c37186529d3b1dc43be865290bb247442e484f92aa213a74dc1950f660fca74cc7a71d1b1e1c744c5f30f953a160e481e8844300e41104e7d8c4213942e44e7b8d2e1a542f74e718f662002733c6570f721a92059c6970165398e3238e5980be097a6c9c04301c9338e33186cc9983198c3884ca98dc202c416d82b898db435c43149bb8d1a26ea62dc7f10cd61c5252bc0bb0c3d039e33587f681c7038c00880e694a305f40d18420949f17dc2f74a4d8bf606e24dec6930dce41a413149bb80ca098a4a2c6710f2524f63dd8768925b1b6418380ab0559231e49a88c69197081454a48c58406283a1dcc15307724172457c2110cb61efc10f841f10c62544457489381560bfc15648798bee1b243e64827a0ea2182412c00f0221207e8608860903715642b3861e88f71fc423d481796421f460fd8a8e8ed731bc636844316711b560a9804302f51406280802289c313342dc84e0891b191c326826300320df2233c017003a098c324837c8833054c0c142f7814e048c06541f98cca1b3a066c7490d9d02ce035826080133a1420c8265019a0bdc73e821503f20a447468e9d001202cc2468e93095e119c74c8425213e21e443d88171036222c1ab83550e863a7c34982e11cb2048c7318065207e0f3485244678012119c84e46378eae0dda233ce85083207e4746848d1d2612bc05982911d3a0bdc73e80cd04ca02a431b8879102e222c233463781661064004822703f20bdc73e8215019a232c1568e890db20f9c1ba83771d3e00643248563863e098a246c2df001102ce00482f71cfa158c8498e89218602cc17b8e7d1d0a0bac74c84190ac60024113906d1a1a124460282a583ee2dd2059ce85096e3a32004c1f905ee39f4066906d00121b6474f866f016608f40228a4f0642322c1528c9c8167002417b8e7d1d0a02cc1528636816707e417b8e7d00121b6474f863308320a4474e8e8d019a02cc74983af077a3a2475089bb0f7a0f3c3e844678e8e0d5a232c827128902ce7428e8d095e07e400486330c5610641488e9d1d1a03341328e850e8e0d5c447881f0f7e24b43524009883207e41488e9d001219e474f80b31d26119c36a8465076e209474c40b3883207e41488e9d001219e474f80cd20da12340598c8b064226f2059c48d05ee39f474282eb0ac602cc74c448d801218d4314841903f20a4474e8e8d05ee39f410a826520da0ebc1dd83bd1d12399c75081490f7a23142b183cd091a0dac4498817125224ec3b586aa918b10640fc8e8d05223a741de8ea10f7a0ebc74480090cf23a7c06688c50fa33a6418f8c970f931f242ef87d0918b106474682f71cfa0854066826520da3a14255908b079e0aac20f908310f1002617b8e7d1d0a2314749893d1d320bac52683af00123a22526c41903f23a34742893d1d320bdc73e82eb019a41b4645824d19360f3c82b8e88927b231474981f9127a3a245268563079a02cc4ddc2f71cfa085483683bb077a399c75081490eaa316c4dd40b383f20fac20c82911d3a3a34066906d0f7e19bc654816d208a02cc5674a4d83f22314749893d1d12033483680091916))) (q (q (ReplayFast.packedGroup 6 0x17a42c551ad893e07a2830c4d720c216f28d5c04709e546a62f681e8a34f058c3b385bea34b06743d9849f07e5468e3d9849f100d46862a888eb10a1467e36486c109e5467602d809a90b723d442d519b8ac20382470c5e90f9d0dbe3d7836f0eb9144e2ec88e10a2523f600e817a8a2b145447e85baa33300ec07080170135465e371857f0a8d465627e8584a23f447c8c9c7df0fed150e2a18568a32313e42b8518f80120a7a8c6c6a5122624aa8c5c04109e14626335870ea30f02543638145028614c402380ad01c946163f6861ea2d302542fb86c922d1460e26b85bd0a9a46064758900a2ff12848b8514d89ae45342de517d832e008a3cdc75f0fd51e563cd86430f2931b68178c6d06bd455629d8570a227444c5a9442b885624328a8c7db100524564118914a277199c27951398dce0ae2843c04d0cea08f274fc72d1cc31f6c3ff4e5d8f121ffa4acc53b0add25561da829107e925462a08584929f1eac131494d801a20da4a3cad516a524e601e80410b9124de03085ee926b13b486149338a9a15bc89588e492631dcc74f49258bea4542273c5af09cd24862fd9152923f44ec89c48d7870e235a457c283115d247610a908684870bac121491b874a4552110c6610441224e1098892882f105c7304367842e0d9a467c2791cb90916109824486d7085c1b54369842e0da21b6c21706d909261098248848f084c12342ad842a0ab2154c21505510abe10a82ae8557085415544df899a137a10fc211043d089610882248b7f16b42df45bb8b5a16ea111c21104450876108821c80b3233c02c48c1919e2302451c8cf1145243e48e890e905724744154853923a214a006c947001921164a38844905f251c41748b1928e22c2489c951122520664a8881891a72544469486392a2218a475c93911d524264a689089217255448548e792aa239a44fc955113d24364ac890c916f256445b48cd919a24da48cc8cd1261236646688d89083246c4204831923620c2459c9351165211e49a88468c7b253c31e4815929e205248bc94f126520fe4a7883e8c7b247c31e4915924a18f2489c9210c79182648c860892232454304490f922e1822486c9110c11242e48986088bb324342ec490992161762415c90f0bb1207648485d880b320ac02c400d903a00328bdc67b0497084c1255179856a1934159801d06f545de0c881e8a28b17ec8a251758fb6449220dc037083524b610a892ca1370edc84d44ef899e13ba27ac4cf09e91d762d9875c8b9f16bc2e745c98b5e17222e6c5af0b99151e269854689e3133c27844f3899e13ca283c4d10a0d45ce0ca9044a2e31f6c88d4b3589262cd2872c7ad21c945be0c781b4a2db1f8c3f087291e7a42743e4516b89fe17ba8b4c4fd0b2a14d28b3c6c30f8d459683d8022a2c700ec04c510d893e44328b0c18907c940fe3d8903e8f131e243bb9092a2bf1bb45e7515d8d121b428adc5ed036d456627e85eea2af395c75d82791dc545561cf83a71ed5451e3e587cf0ee63cf256ad147120617cc4df8203040a07dc56a8a5317d6064483d9151836e06ec0b991088a3b14742f749039206080c10281f715aa294c5f5914f8126416e0c8904c9207451c48185fb2225240e4818cc891db24744764957a25a255a65dc4f92096144482d88e69207080c3508ccf1206202c6654caf8cd21b3a481cad51986451c35089b3137e1e9c8a98c9f03ee240c5f583fb03221f2c65781b70772127c74d4903937e333c8a98c9f02ce1e9c8a8845f0b5a16fc481891d11420eac8a7869b228a32ec1b18caea2a71e9c3e587cf0eea3cf28a7cccf040a294c23b8cbb08a2453a8a8c75f0f95453e2d6900f0b3a165c6628cc709ae13e42dd914d91fa143a8a5c0f901fe008a8a4c5eb0a69451e3508ccf1012333287ac4bb1fc51f7e3ef87dd0ca5237e4a688dea1e3194c74e87a50f8d384637c90f499231e0488c4855919e2152350c2070d4125263ed84a12249225e4a388968d431a8488948ef8f561e043e546a18fb623bc88d9147227e1e9c3ff9143094244740c885fb129226cc6578c910482332c19d8cc30d42452470885ef0d2215e4059873d21e23e42708c6171c2237744dd81e6a293383c7c780b30bdd451e47789bf0bf61e9c84c87caa28b1eac3e751418f021f22477d11311de44fe0fb8beaa2731cb43ff88030bd21ecc251810921f523be666880f199644740c8910b11dd252604981ba91df1f6c89d8cc7227233348a18caf0f3e26cc2038191137e330c35184f9227e1674662853b1292256447785710ade03a438c81e70ffe071c0e485df221206ea4a4c94911b61f04287875f09ae1fdc66484710f1b17d43c6513f8fb644ec6638ccd228632bc4d98407228244fa8a1c49f1ce144fe3ed913b198e330c27c8ccd13661a8c89f87190ade23bc4ac88db11ca144c03786ff198a05140608550a28314ec37f8cc4a27f26cc3ed87ff10061ecc3d884a1195e324412e913d84823e6289dc72d020e1ffc2f490faa273064466689b30c22189431181e903ce3314664849f094203a407f8107195e096c6488cc7080e090489c8cc30b3e3e6289cc53b0d46135c27c850f21b315c489588da8b8f036401145bd8b5a16f2273c5c721b2139c388513789f2144a879c5f321e532963c0877f194944d63d387caa1ff270c84c4823801a) (ReplayFast.packedGroup 6 0x3d8a1c5c38b07123c1a916c495245915ce38e8572a4ef17b43ff88010d260c7c1f582629e533ca47988f6d071e3ffa8ead1d524ed4b2e0f284c6a4fb00ec099927c9ecf2d7c1018ae09e534b2c794839b1ecd4b2e1c183851e154b2636d870ca58f17cc311877f21854b162928667008213d2961c6630cd61f1a960c151016a008a3e0c79f0d461f0295fc75521794af602086670a4a13ca95dc6e10cde0b5c3884ac188220ffc2098ac0a573080c55a5297a52e2cc495bc203156d3ede20382411f353d4e311862521b93b4e7b082d11da5209641280de9da33b447e98f77057e3fc2768ced105820b2c7a94ed19ebe0b147db4eb79d6e3ddc77182cd1fe13ade95b8ed105963ada95bc2d1059e3d7a95ac03d013d4ace1e5815306f94ac62dc8c80a55f09b41398f5aa55b1d2467152ab845e1e2c1e252a980362f3a953c66f251608e2952c7bf1db14a8e0fb8c24846f19cc11b43ad8eca0eb2950c487090a2fda76ac2bf05863d8c9068ed4a53f0c5441a43ada24e059c48288a30759410e821861e9f670cd47d9529ba5364a7650c81fd16494a6e0fb820514614a665c08b9f06c62e4a94bc1f703f62a8294ad29525260d8c0fb8b80a48730449218c1ca52b07dc5c9529383ee2e7a948c1f717214a260e29219090e4a227a5c01d03053b2e7658f4b1ed20e7c7824f4b873a0e6c7954ecba0063c941d38f629d633d2c75882bf1d954a3e0fb8bf29e970b1c1618f569d7f3afc7d682cd1e954a360218182a51700545e75289914e22e421952878192076a942cee70f723b8a941c803100a1ec4874528189321b922ffc5ff121149fe023927d815a037a93dcc110f3e300a93cc049009a172293bc64b0c9e1cf293ac089053601140a252618b1e4982939ce5d0fed49c63358792a4db430c93690dea4df437c861815324db012c0bd526b8b3e1b1c29a45458a8a008a73ec5f11cf949a602180470b911b9692286e49cbb1f6c8af8e5ca297198c14d46e5a296066e92281ed03d6066c3725267979e201207dc0fb0202008a932c0890106008a906c0452419498e0568114a4c31cb42a087510b061acc35e85e923c5497e874905990024164401525d8b26496e3968750a4b302540a152578d4e495648c886aa4a7135c27c8cc7209623a4928c8df0f72143a927c4f9229a143c46e88e7249b074c825524b8a0a040c2c2524983f62c82923c1fd13f93abe04a8eaea48b071c0cb81e8a4870d8c61452418b3e051291fc1c508961f54915523d890e062c90c81c5115621740f0523b8cb631b291cd12702ce11241b188a0925f20c449751878b3e461a91bc57d0b4948d601d80dea46714ec2b95231979e2002917c619100545f60cd917ca45b04140f5522b86c6121c8839218a453125408281eca44f177c2f090eaa44b414c172522389322002910c7190ffd487e01d919c8a2713e428952198316486290ec64d0e21486e07a91f9a3f2078290cc48707c5485e2df88a191420eaa7dcced3058e3ee2834c31b05653d2645090689d5f1b1c2cf85309d5b3ab47a48eaf1f620b4475e4f49857e0b341658ec29d5f0b141638ece9d5b3ab47ad8eaf05923d22756d2171d5a0b3c7a7521785860b0475a4ec9857e0b347645215829e0682909c04b21b9149e29d91828a33149c28c85eea4231a2c34485eea41f1bfc38080e0a41b19bc170823ca417041c0f3520989ae16f2903c0ab05da0aa2896c2db218d228689688a0a0d3112c8345205a11e2232901c097032a41320c2c7ab20d905fe0c2801302fd45b63d3880122da2012900c68d04c547fe2ce813ea3fb004404d504f8b0a413a8fdc49922e1425e3709096a3f3216c2ba51f78b1e161a8fac04121b947ce269861ea3e31cb42c151ef8d821f228f6c4d7203d47ae24b873b100947a63d5913509261f3c40088050f0a479e34390e8a3cb1a1c3328652a3c743a43ff51e18cd6477636d8652a3ab125c40051818f661cdc81a513f86421cf288ec6c90f9d444e36489b2a06b124c8748800a02f1cdc3998652999f437c8618177199b19b42794ccb8a0e17ba664d1810aa5331e82591810b7533163ea890c9987064c04e4c9f815a03725f5c4fd0b052d4e0ca81ba95ab41ec49245518c0a1542481d113120617d45a98ad503ee2fac0c8911d0375251e04981b2920744fc66591dd128e333c3ed8902937f1cb43ff49039992330c5a98159137e240c2df88fb22561bfc66291d514a7457c3ff49039992330c4819035199a056488987650f721eec64f81750dfe331427884d7229a405c27c8cc7040a165c5295035a22626fc36291d123b21f243d48e9d040a40d48e68a52a2bf1be48af51df8a7624324a3cccb128e444a8eed11316a6240c0d9911d812244728edc04709e147663629140a3af19c427a4947901233343d391d1128d475638c872d198e474e27c8958a3a317ec8e7c6c50f9d4736048829ea3971b143e451c98cda13d2085c10b021a008a8e0c7a70f9d463e34d850d231d332e66591c1101e33328e3c091036547068e08a53040a2d4a8e0d1130bf647045f5819116a646fc48151c58fb6470e3d387fea38307dc5a951bf812206ea8dec6c10ca519d633a90dca37717b40dd51b9832206ea89fd1130bf22d4c48180970376064489f51b789fa16928dac7390e6a3a728d9c6db0e2146c602f8298a35f)) (q (ReplayFast.packedGroup 6 0x509e18b9052a84b01248595423844e0f2a959d2b3078950860568110a83f198c14f541d82a60deaa0dc25b04ba01a473d5419817a0aea90ec6432439505e11382e4a07b0a7c14b868d207944ee28f913aa82b19bc11d54138c8e1c32a08c5df0bc20fca129c5e10bbe094c1fa540f80b60262a06c4931ce1502e1708712a8130f9c1be419987de0fdc0cc837a8ce319c402390dca80f1ecc40254058c86193438654038ce608eaa00c5970b0d4ffe282858aa7fb19e449153fb8e6204242c3425384a6008a8d8d1b1053d4fe63d7864920694fde3788652a36346c404d53f58926130a9f9c72d14a71f6c52953f18932041c0f551b78a6646dc29853ef80be02729f6c5870b1613f42d453eb854610e2273c5f109cd291634e869f14894fa638e9232a7cf003c0088110a4431e7491053e58d661af487453e3a7c61d8c3b08d16a7c734743b28d648c830ae4320823ca7c313442d885ee81a7034c06b8022a2df17d40b9916ea63707fc98d53df8bb6179c0da53dd8bb6179c0db515b8bbe456a9edc19300d94f66906829ea7af17942d9837b07e94ec67f68ff50b723c829cec09327624e729eac05b007602729e9c7db0e5e1ffa9e8c5ad12154f3e4c88022a79b260c011407f82f2471a03ec07d000201fa662c1c519894f2e0ca91bea7930f2c1e1875706f94f1e4d08022a78b1f6c2508800a78716548ca41df8a7613e428788db2256241c0ef8570a7831ecc3d68378a5bf067424d81eca59f07fc10789fea4af09fc92b47c1880e1f02966c273259d4a261b19288a457071491540b98c1a02e295fc2c325994ab623484c4a4ef0e1c95f4197832e079a90ac39f25bd10d63388434a35b1a1c95650af80d249da02ec05d242908860ce91ac8423084411049bd862a26f22c4c3c1215d15162c485870a0a15129dfc7b10f5a43a484988028adf13e42b751978c3e02e605c9196926714ec499479187960f0c3ab8790a77b06440dd907b22114eee29d9190a7734ee4406880913d54ee64f6881113f54ede2d884d10bf61e9c2f749f593c620344fa53b582764ece04a85a0a763192c32286d1271a1b329d7c0910d9d4eb62ce8568a75711a426453a988fa131a9d3c7a725c14e9624b84c68f27133c32886450bea172486181790f2547563d391d4a7473b2c79983831e1947568ea87fea74307dc4be539f8c8a193c32587f313254e362cf938ca73b133c26885f90a654e6e0fb81fd12b54e660fd81f712cd4e5e23684c8a72b1bfc07253938b6213449c3c7b3270d4e467f68ef905da3f3a9c7c4cf02b205742e485f512e54e3626784d1012617e429753858b2e25de26984d123e11fce329880f1016204c3f98977147a27ac9ba938092ef27ec4bb89ec8fe7204c329880f0fe64e129c5c5f30b914e262fd85b109a21eac9c3c1950bdd1fce40587f313f625de4cb87a703ee080c4d88977032243aa3f9c01509a616c4010801f166a131c3ed83790932072c30f862303064e1c4bc89950f4e07ec4b385fb0f961fcc26453878c46131c24c8b3503ee080c4d789a3133e26ac4d089690f4e11241b181670bf63c9c3f987caa70b27ac9c093838b621e9c26885fb0bde06449a0538192e64dfe101898aa6fb06741fb537b844e0a7a9bcc5f722394dde0c885eea6eb1e049b9c5fb2269181e4ef84d713c51716964870d0dba1ffa21ac5c509e910ce21a8607086546f635b91bca0d302dc8345371954e080c58e536f83ee080c553536d99520caa9b5c00f002e038227bc0470cda13da9b4c1fd14091c9e39587270ca54d9e4ff8205150d491e0fb81fb248d44b6058912ca143015c85048cf8426233a9b2c05f01314d8e334804504714d8641392e4a6bf1a3412e535d8eaa0db29adc27f059a26ca9acc0c924a54d5e3348295266b00fc11c492985264cd248bc91712514d564188868a6a7191c38852d185864b429a8c1fb12f14d3e1018ab8a69b017c9a5c69304c14d26294809ca68f07dc5c2534583ee30a29a1c1a715294d064d281f713154cfe0fd8a94a67b1a34130533b80be016c194533984062ac299bcc3309ae30b299ac68d00be0982999cc39266307dc5d7532f83f62a7a996c1fb16654cae349825ca65314a409d48c990762322993c06504b54c5e01781d9262d4c963469318a647017c12d53218d1a097a5a0cb3701ea2d0298fc3d116754c763a18356903f207c982442b885210aa98dc20f14194c6612f801b0ca54c5e41d80caa62b07dc61b52ff80aa4bfa989c431079e0da21acc863111a0d62988c05504954c3e2b09236a61b04e42d2530b8db20ab292bc65b0e8619e492b821ea6131d0c33c86a6a60f02b408d530580ae0c2c97f530386da002c4935301835601da97fc68104914bf636c9204a5f72f640fe8a42a5f328cc0f88a1aa5ef07dc5ec52f5923221da979cb4903ee2f82978c20315494bbe0fb8a88a5db07ec54452eb834e2a22974c2ed240b48141aa52e78d26436a972c03104394b8e2038fe6a5c317ec3e752df872e0e6c7bc52dd96b64b6e0fb8bf087c307ec54543df87c2175c1ef52d98bee17ec04f5215835e485296bc0b706260ada96ac06b00ca1612968c0a925a144fe36d86930e9615f489f52d3806240ba968c6d905de0d64902d20505594b3e02b867b21430bcc1ac90a104914b3605482e905590e2e1c58f250742) (q (ReplayFast.packedGroup 6 0x654074929525264a844058d751a8a34d46b88d6d0b5a07143ea94d50a765132950c1f717994a56407880918aa07dc5e5516fa2de203c4048c86a527314c4058c56a2df32144058c889ae707dc5ea4d6fa78e07dc9e64489812617e4244939d00fe4f2c82d93971ade07dc4c28983132a260491f89969adf26c440489ae9a4f26144c1848712f133b69aa821099d307dc4d64489812645bc244949d01a52e360fb8b4696f7202442bc80f1795122e05b82ba89134e5c04981450b2a04ec074867522de520c82681b320b6061c0ca817902ee03ec264843d27d2122c24481f710ae2de64048ba090af071491e92a116fe2d845bc885b16f5122624481f716c512265c68489268d122e2458ce91a4e12245c6448b891633b4683848710ad122e24592931ae62f346b78d7b0382216a949d29310af1f540e294d510ae22e494a8436a7d3546c60e8c431892315c5988c531852490c5ff93e90faa070c2428437118223e2a8dc8092a33203c62a4b8d83ee2e345b18b8b17222e140e2885aaa2f0a7c14c805f04c554568608943262218d41b555138932131aa88c1910f4e43aaa86d0eb0bbe5432a87c5fb2a1b06ec0db805b007a4b02a85c03f2a1319a411d5507816e0acaa82d1c7012205b414b55038b6a16bc0c155019c621eec72951858fea4612a7fd1c7012205b414f54fd81b20512a6ac1c50316121c0f0542d8fb6450a86bc3c12859047e0298027023e01ea80ac5f521ad3da6a6a8be293b31ba415c438987123da4805839520050e261c48f79070640521c4c38107123dc24e6c9b7139a2764a7dc3fb04820d8c7c944c38922130aa57c7a90f4a194c74e94aea9f31cb48e245058b06161c2828110a9ef005c12f48218bf61f2a320c3af05aa20841bd801d0c8153d601781d9019553ce02b82f3049153c602f828f013d53be7ac8f6f04e63d02783cf0707263dc2a76ce7b199553ae37482b4a9d305440bd54e78b5e16cc3cc48078f66201aa72c7b305761ba43ff54a78bd6079a398c731294d180e30181e0a9c706440f654e196ee07dc60348218026004416a88210571537e28684dea9bb0b5c85954db86ea0ddc00c864904c553667968f3307463c1a88bd117038e4ef2a6bc7a723a11bae37582b6a9ab07dc5a554d3833e0fcaa21ccfb101633da35fcd2f101634ca35ac6bf0d6a43a249ac7830be624d205cc61b0171449624b9124a833167ca2153d582664f520cbc1c7032d1236375941888cf0f9c1888467091a0aea890d1f322414c0e10b9302999f188c66750358f6640d2a3bd4770ad149063d39240a35f46bc40254d18d6a1f1aa67c55b0ea153361db94cb8eae1e62470c5dd11c1532653b88131501531e6ae88131ae1531635c87cc9aef35dc4098d64a9871cbc8e154c1a82a0b92819c669206552fe2da85b306f152f68de829ca9772c444058b0ca97335ac4058d66a96f2a044058a84a7ff15049ff54b5a37a0a7aa59c591027d43862f990e0a963006c00f84d102221612a57c6b90f9152b633782270e2152ae35d86b10ca547ce2d891f2a3ef1cb48fb54a994f21e3453954a7821216442a08586a94b16d42d9837ca3ef15048fb4beb8ac215642c148d391a624aa2c6c5410b1a2faa8f8c7b3092620122c7c5410b1e47c2a51c59723e15286302856ea1fb179c0c990fca93f1174943549d8326442a68acd15089234ea3c4c6f90f12526e8729092a93323cc46f8510a92f11344815495831e05c40da548981825222a11c46f2845247e3ed891ea1bf02bc07245cfa1be173c2f8907ca77f4efc4005493862e04cc172549181a604ea21ac04b0869523e2ee8584a377177c8dd548d919a21daa2ac17528a9522e09d81450b2a046a027c5f902ee013aa44c13b01d215c2a43c27125fd521633690dca907166ca2c548182121cc487d547f844e5182288c4f90a2151f60ca910aa8f7019413051158316122c88a54798cda19ac86154778cda1c3aa3ac8010ffe1cbc25154438bd2177c363944292a316444a85473972e51c61018afaa8df07dc5d1546d8c8e1c3aa35c091028951a624984c6a8cf022409d546580b6008aa31c08703652eee2ce814494ff2f1c5d984d7177529f653f8a7b09ae29f28e4d1c90ad1518604881bb053e0a5c0c99200811b0234a2fc1750365476e2ae91daa8bb020406981408f1f1ecc24e880089db1e3c27685ce8ef71dec3ae545b921e22fa93cc65b044945ae5458227151113a626b916b23a5013e274893924d249e4027545981b6051222ac455174125162e4894521bd51068c581b4a2d751042dd47b58f6a45aaa2bc7db27a6128c4005455a21206ca3c5c78b0ef2194aa29c63f0e7914062688500a8a31ecc24e80a2a89f1ecc3ff544d9216215aa25c0952893198c36554478a764f423c8c3cb0cd61e42a22c78b0ef2427a8bac49d22e9216e07a81e110b64fa2a21c0950a69510647a8900a8031cb4a00543f828a15f409d43a1a02a0e847b8438b87163dac7fd838f1e59140e13185030d26162aa1ece7b04c150ee322864b0d99504e31f9412a8730a5c4dd829ea86f003c0705435815a016c0885241892e028a33ac0932481147e290851f053e0136026867489df13c4277907d0082199c14f54338e961ffa488c909122150c633684eea85f40fc671542d809208eaa15c5290da550a610a82170875) (ReplayFast.packedGroup 6 0x535c49095bb20da3cf488a89b32b6a08dc38c872d0ee61d5c6458be717d23ffc5f24c8b9916326c6468cb3196232d407a84f90aea3ca49a388f09917322c6478c9d04820fec7cc4c8b838a062c7ff8c8b1946281c6504fff86c60fec7ff55bd901a240ca88880b25b9479e3d3951f23ce2002addc7a72a624b82aa0c7a72a8156e640693a51205431602190c4ab6f3e3477982ff1f6132ee26b8cbaab6b4caca0d8615238556ce1068ae09f133dfc7c684271f1156c634885810e7956be18f932aab5b12943508a8aab57204c48191fb03f62fbaad4c04b09e1569e10181fb163956968538f88a23f4b1c3bf86230cda447a1f0c1f707c1568e1018205154e28a49b1c59f26c546a624c9125214a18748d455a197ea2d7e0fb8b5ea20f441c1ef559f97e607dc5ae559d901e2e42acdc25d26561ec47305599939220244e3559783da07ac2f6861d244547ce00f8021039647caacacae110122b7a425cad103162a9a0d6c84b0359564e0fd8bf499bf20344098cdeab2307ec5f84b5b901e2d6aac7c811120656361038b5ca4e7188c3ed927299c3204467050ff8efe43faac5c1fb17e55626284943123d9561e33187490e1d24be029850d00f624bc3554841870e522a08cc2ff00ae046407b884110e914162828116ab0b33dc408880d1a064714682558398d62034631513b8aba44ea8d5c667235501e60d18078ab0317d486144e1806e1382a26c149289955fe860893aaafb0f341be535d82924d72abdc67b25e933360208ccc91a7234c355557990da21f2abbc3bd215941160489044aaeb0234011511d8bee1eac88e522fa45e48228d1c2210c3a468a96fc10525bd45f68be85eeaae71eac2fd914503f21f2aab8c7b307ed522627c853b2912412aab7c091027555b6056920eaad7222447c4fab89ae3eaa6eece091c0e0f446ee55698fba0dba910c95924422422934c5f7226948be47d912b23a524e608286e524d224e409d51afa45e46ba870c78721c1559601d809b002e037a948c6c92ac921e63d38878a02b17ec88b4d2f8f0e405260dc03f03652e4660d8b912a2634ba5c8c207172139f60c8907b1cfa442260dd2911835550624b85fb2a8146d68da91c4aacf17dc3e755658bee14d286bc67321ad537e32c94de800f001c00183d106d618d4125530182564c029e3c6810db20c049e34893a18241d408c863311254bd612492f50d49558e331870ca9971eac2fd91450f961994a655561812e4132aafc18f02e2422aaaecead05ca240aa5cd4b91012203c6b4505f979e4f4a821d05f0dc2410aaadc36307fa0ddc7fd554baa9a552aaacc19103cd555e53b8d67068233e2aaacd03067a2a02aa9cc0f184e0d8c60d5551939e27ac1ff89d2aa9f5534608554baa96304aaa6d54d18ae1d9c627554d8ec61d94628554b8ec2303249bc193126d51b631f946ca7c74f8c6b58d630ece346aaa4c1950322128a171c56105c543f60c790fc8dc71b8c2bb8546aa8f53ac41a87fe949f1b3c36687ab149d55162f986232a5540ae3df87bb2055550e14082751e85536634386db0fe550be2b080e292371f6ca1743a1a9b2246c1d04f6387463d8a1c6c38d07113d96aa18387073a3d92aa1cf6b07223feaa97d2e10cca4dca90dc5fb223944563a6953094e706541f94a35a10645cc01e8182943f0fec88a4a0789f2486a4b1ca1f2a5e29cc4b18a072a1a07dc51a550d893206448bb950d03d9543ea8781ecaa83201489a88010f9e1ce433290e8aa7f123c2634a078406281a9f5c1c3089a4faaa9ec7d5089e4faaa9dc7d508a2070c21b4c918bf63242a9cd1432a6f18741105535844e217e8de82988c0723cc47c890910be180aa99c06b04bd54c679e87e1238554be1038a1eaa5b45cc84181950bf61e9c3ed9171226a470c8a2849d0ee21df41dc86870ca60fd41498e62aa571fdc3e487cb0d121f7a042c193010a4132a94c4472511549e5e78e60aa4b208c44055238df6194aa90c6630f9111ce3ed8472a92f110ca4b551f8f4e2012a8ec68d21b51ed60ca85f90f69546e059826100d217ba98dd31b101a202467c531b9a0e204467d481f903e088a519ca3303fe07dc0fe8a1a94674c6c103820514654c6e98d8b26aa2b005c008809ca93b28540fe8b208133005c008809882d705240b5548b8eaa0daaa3fc65f074e00d41114ced805a33b403d54558cb6088aa26c3d12a294fa61348222a78f092400182aca4ff49fc93e852e900f067440393698c3a07ba9b1c489225d4d5647d9208971b2e345ef53478d5a05642df52cf8932064483d9245259d150e5c68bdf2a26150c63d52cfa8aa1b9294ac05b24c539f609b81c703cd150e1038b468a03064c07f81e689cb024c2fc862109ca39f42cd804f0a5e05cc28080d50a85330e0db8cc303654a4e16e9362a36f08141038a048edb08141038a608c6305242dc875502d618c43b6505b829205a26b8c351236e16a2558d2cf26d22ac26b6c01f002a03821a8c5f70b510d3e1a7834d06a233da1a7ca5b069e29626a2c151039534d6a098ce289131224049904d0366063c69a80d72756060a69acd35012612240d9904d0326063c82d85f9279604ec6b68d45052e0c742634d6d812617e4a3f948b0022060a6a2c2270452060a69ac4890126520c9ce910b031e064c0698675027605142ca93970322))))) (q (q (q (ReplayFast.packedGroup 6 0x2fd65fa87b90f763f9c7b782cd1db52fd65fa8c8b0f7e3dc41668edc99173df41668ee897eb3fe43df8fe897e71bf49fb4bf180920eec11a4beda09a17e48a44be98ce653320d6c1ad24112f9e7408be58252397a5f1cecd1d660afc7604b5f815a50dc931451189f2135c29d90d90a212d6e1de940296af05e48884a1f96ae133c963479b8f361f222ecc4f90b5a135c40e89070bb2239c46d88f5143d2d5e2f9911e924f22ec47f85be8427084c340892696ab0414916922916aa185c0e485e10bda546c323869305720caa5aac105245a0c9419681c922712d3614b9201053d2b860c890448a37189428d4adf8802100c56f4add8efe1fda56cc2691fcd2b5e3bc956895a71eac8e745cd82f21732566c4a1020a538a553c17921c125364a680ca943f14440379488940f56a48c581b293931b6ca2991b2938f4334a764237a58e133c11b49c5840a258a4e1c6c30bf64b842f487c90a5a14d43bf877d23e926e629485a892fb06541dcc3b907e9228e0ca81bb2a7e3962450c7a90d5e1f3a425c48f1cb11a863d487a50d411c5e38b8fe51f32099c7b647178e2e3d741378f448e2f09a413d8f8e8d4347843a8404b8c4616bc963877f21e61f2474484cf0cce012c3d487a529d242a432945d58fba1c5c90e441586f60fca205c8b7037908de2f9877f2231078620589032a260c0c11b840b1206544c59a81e10baa2f9a0f0c2370816240c9d295130d4207847b48a3d082919960fe8a10882b1054a89866517e62fa45f28b1d0f131d941ff92388ccb199420a93a5166a07dc5ae878916a22d343b283ff29b645e491e8fcb05fe3e72332c415166a18dc33281f70f132d74a898b3513721322332c75f2a262fcc5f48be507fe0d8c58e91270892059c45044158e7e544c9d28b350f4e4dcc970878903ee266c33241e1846e102c4818b350d42105442588a303c217560fb8b4e83c31a8411b840b1206105442588a3098e11f49d2818b03ee270c3d391c526e654bc9ba871916962d444be8771169a071480b8b5701ea281c0f091f916aa21642ea921b1152287c4d949c38d4208dc2058903082a212c45181f71599228e40784c708fa544c9d28b3517e62f8c4cd8be717d21e9c8e293732a5e4dd458e875f0ee22f940e1901706c611240b38bed040a16fc51488fb120a22dc89588a310aa44041d581db0c0a0fec0608573136603a4ab7484b8816240ca898302882b102c481951325b9102e11b88111026102c66e87a722e207fc5f8849f082a20841068adc882b204c65f8cb71022337425287810c6e329c1b183f9087e11c47fd440b881608dc20a82070f1325f484c44158f4e08dc3e488210d8a0834ad6440b9022563211bc2370f12240c66f8ce108161e9c4e487c910424454a9886c515c21cbc4d9841519320cdc7f2440b846e1e244818ce119be272442587c5222a54c436291530e5e26cc6558c99066e102c7f2484b846e1e244818ce10f4e4b84ad947898f122b8426384992b251e264e4950d2b411a864e189030d4208dc3c4884b17e9270e11b86a119b6272466f8ce10f4e17cc8a3484b939254347b347898d4208dc5af46a190961a844e187892a262b4c4e28788937310f458e8b4f16a22d341b183ff247a26e494449c5aa26188c3ed91f31cb91e26ac789028d43212c4e28aa71206204440989c719ba2d743ed86230fee457c3ff86f921264f4c35084712ad21e22553d513154e2b4e566928f101e4b6a566cb5b16b92a9e31195130fb647cc3fb846b166a4e947b48aa7163a2d3c5a88b5d169a457c91e89bf01ea2d5a553c6ff2a262a9c2fa8ccf03ee568a553d51326dd271642589c399b22044481951317de07dc5ac484b8f4e2714744882113862b6c5538cd71096569c5ac95130d412a9e3d389c51d122084ad58ada938b471438c917108fa1e9c87f87810efa1dc43bf8ca519ae270c40991b5202e240c6498cd5166a47ec65a863717de32f40c581c510b6281c0fe8cd319a2258c2fb859b0f9e3ffc88949c1a4a223ca3c4c7db1576457c3ff87290f121d241d7951693730bb47ed496b805a537a425d09923950f8624994070e5240d211bc7e5191a08dcaca8809101a562ca898902846f203448187a7191a08dc3e7922706070f849b84237901a240c4058c8d2b72212c3e28237154e25ac18186658cca1f148f3849917c62fc45f48be70d8a454c79e89b317ca1d5c64743038f4e006c00f8015138a26e44cd93e1056641b436284992596270404f89b300ea0c0a553d469120525aeadc8c8d109607ec11b41a1803600840d093e0846f19943e2875f101a240c40587a712d62b7479e91e72a62445483686c522a61dcc3ab93f908fa126438c932b0e5a26cc11b8c8b154d212e406890310163234adc91350bee489c263847d09263e4c89e896b159a2b4c553884b15ae54c40e287190e5a281c56c513dab7220344818c8d098e124c4059135244e3e4c362935f136607ec5f1899b17ce4454202913c9f27564456e4f498ece058c8d383fd1e9132ce91387ce996317cc3e74ca38f4e17dc35a87ce99431d442ce8714993b3e6c13f8f8a9937550c7374c8f879a09041fd83632b6a3e4a646d5b9191a20243f2880d12065664a86959e991b323440689032a224e844cd4c8d8f4e20843af880d120654bca8885fb274e479c24995bd08fa) (ReplayFast.packedGroup 6 0x3c324feca5b102629624e5c6d906024bfc84882ac933b054c0be497f841a46dc10789fc858f2f8c1638f5905863d32163c2cd058e3eba4afd017238917fe2ff89cb040e25fa2ffc5ff133a07dc4bf45ff92be0164083849903da25fc0c885fe92bf257c102897e9a4f55f420f4ce9832a55c2670c7b32a8d337e3d3952e991716d46454cdd85ae425a66dc39326b9335e36d958699ab04cca1a44e18cba1382669c03f29e1334618c9046990b134c64240b98c2602e2375c0bd0dd524d6310893492ef25dc02c4ccfa70a016265ec33d0666240a65bd3cb28c132c68c091f0993b17d4667451f8a3e13ba645c5e727ad3216a58805895b302549354a0983ee2fda500c26300d24332425c68d0526212c49449f38f521a3497049df8c7e19243d486b713bb32c43cc49d18076327a43dc32125cd0aae36c82ef10f60aaa4e6c20b1399266e4cd8a09040a2a7a4cdc20b133527361018a2484ef09dc4e68e6b05120a1c73949cd84ee39b47c5828b1f3509de13b89cd04e209cc74749cd84ee39fc13c8fe684ef09bc13b82751d0d09b64e6826d29de09bc13b8f5e939b273464e827b05063e424e6cf411e7e0a247a3426d84ce09b456c41eb8c4a11e20e4d507056607240f549a79d523aac1c38ea69337080c510408f8bf2023c0da48c5918a28024c7c31b21a526362d6890e92fb069c20e483983a620e24b6c7bd1909243648681f703fe4cfa486c90d164e0834543490d840e4ce2473c4a10e76043c8d743658306008c0c9892480b30164486897d06ca0164408898e839f474c47888e70a76135c91793d1039e153a1b2c36512da01644c6898faa2627524c6ccab041a25c24bec059134525b602c89a3121b07dc4c248dd8bee14ca42cc4972a3d17fe101896c86cb276c02cc0590bfe26541b281f72a2626ba2ffc3650bfe193c328864b0c8a1fcc4c9951319d11ab626784d311b917fe2ff83650d5a216246ec6212759201ea89880690b317fc46e83648bff0d944c7890d12fa17fa301c191245117fe9c6898d002a008400f801b28d24f343cf9513002a008400f801b279a25e469385ff01ea4e944bf45ff831613e4a6a860310b217fc8c8497d921a0d94a34951312fa335c0fb899f0f1226ac40489b10fb6188c8f9497d8c96191400d93ab09924e94131950519ae07dc327801f0572266c4ce89990546238a486c53f06ca007c00d890c92d312648bb490d893246a408a959691c709041978f7e87573f447da82cb1ea10d961d5881106c922762fc938687570d9402c83aa8c0f32f440889f687bb14ec27c91d312fa15c21d5c20713290d961ee805913d60d944869341075627749ce938087574ee4322864b0a121b444da89eb0d46006ca16894913a609847db89ca86cb01644c784cf0ca2192c322836512c24dfc4b989691d5e27749dc89a7113a4d0447189d31316181c03f85f50c46322c4e795510ebe0d8c224938f0755269e37f89df0fb6133c75789dd09f244ac4ac93bb0e32513c4d389492681269e327801f0c96006c4e582bb04c625f618582fb060e3dfa4b4c05913d6243640789e491c750b49dc48078fb647ca3d1c49f100d1e8624f9143033a4da202cc7a100b21e8c46ec9672a264d422e4c0150042172474c817a8f4701643d086ad8406544c35645c98f4e133c2f985c90c1e2004911849303410e3e1c78ecb070e0e4478347a180b232dc9c046ada73225a2265cff3084e3f7a02cc4cb2a22016429fd39b12ba08144bc453d892e130228ac12d25a1144e1c485131ec63d92289c38907323d92265ccb700b20f764b08365840a262a02cccb7270632f402c83650c96228c9db819119ad0d962fd93cb19b62e4202cccb72706131c65e8cb72706133c00a8021003e006c02c836519b60f742e693cf2a2207dc4d543dd87ba2604a8881f7133d0f760108651079a0df42fd9511092e0f740fb897b191e25fa1eec0210ca20f341be8999191e26721b2c0210ca20f341be864b003627cc66a93a7092e3a643648263139a274202cccb727060164a888cd280b332dc9c180590b6e005401081b303064dcc1df84c880b3263c65b9383197a024c02c898d2a2207dc4d340598b6e0d9434d847d00b2061c9db4365802a008497087c90992456c1df818280b313e41e6864b00360244130806f0b5a04742658015226e144c46d88dd11c61e7489586ad10421d7c26485bf0a2a10f45ad803709b6016430287d319a215ba02cc8b70f461e844869429087210dc29e853f0c7a0d941ea83dd122a222c7c58f4100b20bb415f835a914717ec3d59083114625f487c4cdb8bf647442f691be99af0054010801f003635ba66ac5fb0b62134400f864b0c8a006c9b993a72a224e1c8ea86cf0fb602448e384c70992125c1df811b169a11e416e813a99a707140e1897899a31c648e146078c9e1944325864511ca23ec3f989e50dfe278c4ef8607249a4822662c5ad09ae33142a6c8e50a9932fe38081e0997b193c328864b0c8a1fca65bccb703fe081c4bc4cb7841a32ac65ac20712cd32ae0c893b6994f135c91791d3034a5262652c4cf13e64b1c4fc49e1893e45c24d4c7a7214917363c385cc931f26a44f08207131d32663af85cd8bea17321c7cecb27460e141c78f7099270a54a8549a9aa2626a40fb898e991b1b8496b4c8b8c461bb486184cf0ca5)) (q (ReplayFast.packedGroup 6 0x16d41bd83d7086a37d46cc8df11bee00046e485e50bce0e041fa84211b0a00fc147941487af0f5c21a8d98894f16bc2f185db0a6614d42ae804c886b00049068dc887af16cc2da837b1be237dc0008dc907ae361401f9415051e376c6fa83d1070237dc2788db103b22dca1ebc5b30b6a0dec6f88df707ae10860378df7000237242f385db1bea10846d881b903b206a454744218b5e16d42f385db009206060dd818087af0e046fa42d1876a37c2122c5af0b6a05f2065c67b29e50296331874f0d9d014e17a9486806b1a1c10f4001800237d2001c5af07ad00060008ddb048a000c6fb8def095e0b2c13d80530d1a00d4433886311662234052835505ce032c6d082fb1c06087e2d985b10cc64772065c68d1bee37bc25789bb21b60f34149841d03563612052cdef014a3684098812f1b0a39ac6cc40a5823a048c0938d991b0a37fc01d805f05264d2201acdef04f6000c6fb82cb048a00d410e40539bde09ec12280031bee0b2c700865b043e218c44684af00a6361401a80a51cd6368409484ee814b37bc13d8245000637dc165865b043e21a441d82190b6216d46cc82e5025e075c9ad8a110196029493240358b5e00d2029ce011bde09ec0018df7059608642d7806f053e26cc02983d705c9092e6fc84a70bca179c6f883f308460f3c69242239c0a17942ed8e010f9a1ef42a1402b9b3236c49ee81d325d5000e12280011bb637bc13d84b700563664166812f25ca218c446835f00060b443a38e00800737bc6cc82cd025e09ec25b824525ca218c446835505ce21a4418883b10ce22cc01880011bb636140d58003083a01dc34683cd00a2098a015cdef096e09ec2d785e30bce176c1258d85037606ac098822309ee00ac6fd8e010a66143456342239b0a37bc13d8219053e00ae0008ddb0d1a00ac12285af09ee198c6fd86610446219c43488b31062108403e87b70a121b2c3a78dfe849737bc25b827b049609140008ddb00be39ac6d08129086a12c41498e010cb6087c431888d09df1d1c1af44b18b6216d44d9846901a6290a21ac2bd1bfe04e4a1743d78a1214346fd91db1bfd014e015824504f6087443488310002376c92b80531c0621ec6d0405380a6049c03d42d18d1a37bc6cc82cd0b6616c414989b30cc62fcc36785291bfd000e7008def1b320b3401885af1b0a04b403b807d0006142428680cf1bf61524a18424b849636c40d3824b27ba0b42178c7bf09721082168c2450002376c1788d851bde09ec55f8293004a0b42178c24b1b6209140008ddb0b6616c42d785e70bb601bc14081a903722afc57680251c0a51fc2dc88691bf620c4168868d0cce37bc17886531b3204b4166807d159e142437b84ee85e3011c89d8dfe85a338142f285db1c021f343de8aee849716bc0bf85e70bb616d40c1803d037509162d9837f07360e0c6d8941d1be108fe0219502804b1fc42894001847e00041bf8c8b1cd9000613485af004a21a441880010cc2197c32d8dfb1c0a380427b92c51b3236140188055025601ec03b8509035210d46d840078ac216a2000c00107a237c42d983cd1ce500060038d99004a2184860800104d208fc10c82d10496361402a9311048a1a0470182f11b420bcc6f742f185e237bc6c28617052e37fc887822102622902178c1351bfd092e6f782f1048a015c12542f185e6092a168c2e7048e091434080571c060c8c6d0424b9cd63682003c02505e237ec01c88691076219c4a088b3108e21844a190c1000209a410c83d704960b440038df10c520f342d784b1095a10746d881a3007a2672314c21904d2000401288612182250c434883b05e237ec01c83d710ce211c4a0824b05a2001ca528df0895b12c44be400783ae0f4411f85e50bce0d841fa84ad1b6200f400385af0b6a034459d8b8f02fa025c26b8b8889e300f4a8144ad887a16d40ac81d927922dca125cdf7049638142568df109e236c40d381d320b513c601e83bf2a05092e6fb847d0b5605bc6d884f11be20f44420875524ee052c002814d04961a14341882b117e10e43ea893c89e316cc2da83b106f505be0d381d30b7205ba256c5b30b6a0ecc1bd43d7804a0bc46fd803910d220c413483d71b090bc6434883105e236642d78dff095a3614290855b231512b6018826907af015498042f190d624641348dff008e16bc89d855d1c0219c4278867b1c0a14243de86a8804b16bc01293e9006b00e40188dfb09ee3662012c2690b5e00d2000c269047e16bc2f285e707ee39b4000886f10c6009401ac6611bf613dc6cc92e5059a37ba012c00110e622cc43788630bca179c11f83f71cda37e41eb82690b5e16d49f48025006a36c4256841d034605f2000c5e50bce08fc1fb8e6d1bf20f5c13485af05e2250c430800122f6092c700862927d200e40158dfb258a3612000c2690b5e000402a93e928aa36143308e01258a37ea736c37f070652fc6f842f19bf20f5c1348e6d05e2091a736cdf907ae09a431a8e7f1be20dac0028e6c9cff17942f3823f07ee5292739c5b506f939b612282f185e237ba735c03b0b6216d405694649cbb36ec0d48d8e9adf36e40d48d8c97c736cc0d48d868a2719aca7341118036007c08843a1a89e128a1ccc3a107324854784839d1e6d0e365e6876717890e261c68f6507110e361c6851287330e8490a83950732) (q (ReplayFast.packedGroup 6 0xc01280771c0a00ac0148dfb1c0237bc2d785e50bb637d43e682890f7a060409483bb1b6216e44b18c810122069c58b4181800219bc6e44129800237240018025007e42c203bc5b30b5e17942ed8673077a01da015c02b1b3204bc6f740778f9e1e5a015c0251bde39ac6d08077025200aa03bc0011b92009401f800305ba55dc70280291bf638042d785e50bb608fc6d88df50f9a16e41cf87bd1a4100ae0008dc9004a00fc00182dd2aee38140148dfb0b5e0eec6d885b912c604e46ff40298002372401285af20f214846ff40259bea00ac0008dc90006009416f9086804b361401580291c0200046e4800300ee36c40d485db0bce06e42f18dfb0a661434575839f004a3812015c0291c0236140008dc9000601dc6d881a90bb6179c0dc85af0bc617941de8e050f9a1ef458b85b91bf6013483c855b0a6900a66c280011b92000c03b8db10352176c2f381b91bde0a1c2d985b10b5e19a40148d9900560a443468ac90ca606041de8e050b7237ec10fc04d0dee419a0c0c0030002372416f90f680ef16bc2da85e70bb601241dd81808057376c02a80271bde04b414381a900ee20b401582171be20e14a2642178b6616d41bd402b9bde0a1c00180011b920dfc1d7944d1be100a60008dc90cd236146f78287000617942f385db008a0b74949823d02da0a441bf83af1b6206e46ed83f51be200a40d4944d00aa0f4441688ad15a201dc1a3841c800700ac001800105c23722001c6150c1600046e483d700060f043fb80011b920f5c00183c11c0a37d43dd8217043e09146fb824b089a113c5e642179bee087c122824b089e00046e483d700060f04702802b0b5e13dc6fd865d099a0ed46f88755042e0dfc2d985b10bca176c3db87cd237a1da414880350dae24ec6ed8e030d0218f2125c0011b92000c01580450b5e16d42f385db049606ec0be424b843e00046e483d700064d5c14782d0848b09140008dc907ae000c1e08e05076a37c43aa8df506fe37bc1259357052236146ed90bd113221cc01a80531c05092e1328df71bde00046e483d7000637d425783c11c0a0ed46f88755005601141bf85af0b6a380432b87bd0ed2119445a8a50848b00046e483d700060f04122416987a232b2001cdf71bde092c6fb8169099200046e483d7043e089c481844f1b62179c2ed8df5000638049ab8d85037206a457d40039bea00ac2d78def099200046e4821f09ee37ec13281690fca178c2ed869b0cb2000c735828f1b42376c33d80cb10ee246417885090a5a1a9c2b0873f28150bc610f82651bde00046e4802b1cd636841478ddb019621cc45983d7044e0dfc6ff81390ac246640d182f080071a6c6fa8db1000237242f385db1b0a06e425381a900062c12111c549009905a601580011b92317417084c907ae37dc6f785e50bce37d42578223076e37c40b49357051e38046ed83f507a234cc3c087bf1a6105a66d880011b920f5c11183b71be20524264802b05c237dc6f78df5095e240c2d784f71bf600dc62e826506fe179c2ed8d85037206a457d8b11089a1e040b48b0f10861efca268e010522376a111cdf71bde37d4257802b0b5e13dc6fd80011b92317417084c91b62179c2ed8e05044616e432e8b0b0372099401583d706fe37bc0008dc91cd64d5c1478da11c02376c3de80cb2afe1dba122ce050fd237da111c1a71be9087e0008dc918ba00ae122821f1bde37d4015822304de376c42584be844709142d7802b258a37ec6fa841f043e36641eb8df7000237242f285e7084236c40ec8b430b7238141db8df1167a108c1118df8884300046e48df71b32091420f8df50056087c1eb85e50bce0ed46f884bf03ae088e4258ddb07ea4c7a015cdf5083e00046e483d71bde3804144802b0782088a015cdef1bea3804144802b083f09146f78df71b320b3c1eb80011b9217942ed8227051e0a546fa8e0105a236c40ec841f076e38143e687bd16b9107e6ed8df50bca179c6f883f507a22d3a168ce011bb637d40008dc90bca179c2ed83c1076a38143e68df107ea1ef41e88cb8848b0f5c0008dc90bce176c168822d09de06ec12242d19b3236140138def025a087c2528df7059e0f5c0008dc9084237d414384ef07820ed47028df1044637bc14380011b9208cc1bf84350f6e00d470182d11bb61a340008dc9006a380c6f78287086a1edc3aa85b30b6216bc3298bf30dae1bdc367804d0a1237ec266865d09e220b4456807b083e01441e6933c89e3085c4a1906f0c7a01ec418889106aa1c6c1af44ef9b0a37bc6fa82871bee366416783d7000237242f385db1b6206e40ec81a922d50b466f782d12182014a168c0551bde0a1c1bf80011b9220b44568077083e06a41e882d11b6110d66f791ad086a380c6ed805305ea42da258c1a522d510d62d985b10d1a2fcc36644219bde26cc1438df4843f37bc6fb8d99059e0f5c0008dc9043e08c4481824b895e37d210fc5af0b6a087c0be821f1bde37dc6cc8db103b237d42579342843f37dc6cc824b1b6207646f782cf07ae00046e485b30b6237d42578903044e2cfc144826f1c02376c346821f17e6380c3a28baa849737bc6fb8d99059e0f5c0008dc90c2e184c2d885b5076a37d4257824b1206089c210812f03ae286c59f9109051209bc05f8e011bb60c74a8e44218bce176c0dd43d78b66) (ReplayFast.packedGroup 6 0x1c820b5c16b1b990296052800282d70b0c714807385be0782006c00d1b6e0b0c054802f00e6052401782c301520dfc1b68639055e02960158880801b0b0c054837f001a01e441980a502d300bc41c414d8b6616c4349825f0ca608bc33583c8814b0dfc16180a9001a01e443080710b6616c46dc8dad077a029444c887f055e0aa436b82e90cde36bc3498652814b37143aa837f058602a403c886100e236b444585e50bb649dc1b493131b5e0f346dd82a72b5e0c7c6ce82650522089c17690cf0f9a100c64b4079a0ea250c15782a9240e18e4174836906da0f340a48d9d054e36ba006c00d058602a41bf8dc31c7a052403c8dd700e2218483a8943055e18e41b64079805e0b0c05483bd1caa336c039c89b005720ec41c400d858602a4150837f0b5e0bbc001887d20ea219444b888b097201cc0068db900e236b41de8dc5000a49dc6de8daf258a0a440154071806209ec10e400d912e219416180a9042a0dfc017814919b60d9c1b683cd07a20f3c316863b044a0034028807104ca4cf46f18ded077a371a038d0cf00e2367c6e38dd1063a26ea039c2c305de02a40019075111612e403b887d112e219436c821506fe01cc6e08e3b1ca600bc0a483bd06da3754316827b205d01de144931c80e71d5466d836d1b82002c14487430cf2195c3de918c80e301c41488227045a378cabb8dec80e326cc99e82311bc62d6c6f64049895e179c2ed81b9009236546bf82ef12390126161812d050e2b0c15581a91b8500ce33480010bca179c012800500660a44113804902da25541da8e0d1c0e377416484271959012670485af0bca179c2ed81b900ee36cc5f183af0b7237741fa8af4806700140128001015219a410a8071057a08e402485db0bce06e432e8033099a0dfc2d78d871c1201dc6d981a9075e16e45648e070292235c0b584e1108601cc40a4071800a0094000866900e208e402485db0bce06e42d78e091b662f8c8314071806a197401984cd01520dfc33482150b6616c42d582df1c1a384c36c8077076a381c2138755055e21f444b88d5127e248c1b686770cfe19f40a5814d17e61b3436787b70a121da426f87e700e101de7048e0d0b5e179c2ed81b91b662f8c2dc81d9153900a616181e0800b000416180250cba133405485af0bce176c01a800504ca0a44113802900ee05642dc81b9034e2b6a03bc29104ca000416180a900ee0eec6e18d7f139636ba03bc29104ca000416180a900f21b64001888300ee35fc6c183b504261d546c44077858602a4096807680f3089c14880010bca179c6e18e3d1bd625541da8e25084e05a203bc9cb030212bc6f140299b1638cc4e58de0800b00d400082c3004a197401984cd01520dfc33482150b6616c42d785b5005200ac03b8d8b1b6e38a4719812d00920ed436c80030472385443e84270eaa225c417892306da19dc0028bf30d9e142403c817c80ef009400082c3006a00a401580a900ee05bc09680a5076a36e46e184af030102960128035000200a4161802b00ee05bc096865d00661334054837f03a212bc71e8e190006272c3aa887d1bc638e444b882f0d1a41bc052850900f5074633485b30b6217942f381811c7a3894213875503a21b5c329868d07ea37ac1e88c7083a3060410a82af240a4ba443e82e705d236ac4918deb0cee436a0c0c2ef25f905be00082c301520dfc6ca8d7f1b1a0bbc36c8003076a12bc902887d1b12048c44b84270eaa35f498990bd18c2363c18e8d8280ef00d4161865d006602a41bf86690b6616c42d5828704de36546bf8d831b1a1b640018049076a1a34257887d110621fc11c8d8917e61b3444b88d5127e231c21387550d9e1edc3b4846306da4c0c28487e703a2052c33f867d09be01c62a5891080570eec16f8db71afe0a1c4d9402985861d7c01984cd015216bc2f385db02b216e40dc8029075e0b7c56d89b3034e08546c58e151c6601c40a49525000500a62ed85e702b206e416180a906fe16bc1e3802903b2090c5a18a9d0056362c719812d00064204a7a402b8b5e0a1c72e826f080a360c1f38b8e8053176c2f381b90b5e38a46c68d6f050e2b22012c65d000202a41bf803f26ae0a5415e802b006a00a42dc802500ee15240948e3d1c72000c294874f2856029443e87b7282624fc3f2876e825316e40198001015216bc0ec812911b21384284818129ea20dc419884520ea000c0b78e3283032d0c08e8339013a4cec5b54129815220f441c4077806602a420d88d111b241d441e800301a2076471e40258ebe17942ed80251c1d00a601a935700560af414a865d099a000405482150052384c7068db31c1e1b641da85291c0e029421387550cee42ec1574029a6ae0af414a875f000202a410a80290db2000c43e80771b7238e41da85291c3202943aa8677124501de00080a926ae0af4001887d11620a5401f837f0b6616d403b83b51b6e36fc25785290e9e50ac05287b70d1a36bc1378d2680ef000405480c10c2e184c2d885b50bca179c03b868d00be3964494802307e60c7405f4077800621f443888830db20bbc10a80770c6a1d5470a8ddf1c4212bc1378529240a092408e8051013901de49182130cee379c29480a4805300d414a85e50bb63934012c74f0f9650aa001c2ef261500060008dc900060094014802b85be4d5a014c0011b92)))) (q (q (ReplayFast.packedGroup 6 0x32002c00b058602a4002800d9c4a02946da40058092003416180a905420dfc2d783b7043e089c1188213000a36dc7198de11c6a00bc0ec800310fa2204438883b00a603446c58549025201347164005801a0124109821f044e0dfc2d985b5095e00146e18deb04860764174826f1c8a2cdc1128b3e800b00340248213095e0edc16180a9054216bc1778003110241d441d888b00ee00946d78ded1bd200bc0ec800504460342012c2c305de02a4001887d10e216cc2da868104de0092109c3b7058602a415085af1bc638f471f8e2904de084c4e58e3b1b1a00149628e36843f01241db800d058602a410f8de31c7a38fc714826f042626cc4e58e3b052a363210fc2c300920edc00680a906fe087c6e18db71b5e0bbc36c84af04de04bc902421f858616cc2da824303b2087c7198deb1c8a12bc1748903044a2d2a10fc5af058607645ac802f01520a842d985b505de000c5a58881064e20ec0688549009a087c2578903044b123c1be421f9c6a16e47164049858602a40248dad1bae029601780a4809300341bf800b00920b0c0548e251bbe372c001826726c1012616180310092218403882450439012616180a90b6616d48609075000638cc6f5827b05d24afc3198025aafa091a006c00b058602a41bf800d004a36e46da8dc31b6e0ebc001821f1b590096005800d004a0b0c054837f009201e411e83b31caa38d41128dd8847b0b0c0548e3d1c52373c112c003043f209c0384079876e0ebc71f40498016003401282a10b6616c42d7807900920ebc71d868d052219a40028653043e38da024c00b001a01e401782c301520dfc0528048842b16cc2da940880930b0c05485b30b6238cc6eb8e5100e21a34430907500921b5c8994079805e009416180a906fe084c1d780791c6605ac6eb4049855a0bac02440798cae000c43e886510da089403c8dcc8427195c71e8e29000655e403c4025858602a4150837f1c4a3864001887d10ca21b470a80711b960ef471382131c4619e432b802484270ef47138291000a387c16f906680f319e4012c2890f7a0d2a006c4b300160b0c054800d0d1a00946e18dc105de000c83a888b00ee36da012c2c301520dfc121804905de000c01290751c46222c03b8e14809316cc2da8078801b002c006837f048616cc2da804905de01e671294091c8901260ec837f048600bc21e82c301520a8406080251c4a38740018881107653d417b812d1b46362418e8b4b04960b92012c1d906fe090c01782c301520a842d985af0b6a0df41f38e2b1c8a000c43e888120ea219441d888b00e253d406880771ba204b42a48e43076e363c0268e47004a3902006c00b0b6616d46da837d001a0f9c2128dba801b02a41618dc3000641d4445887d10ca0bbc0058db505420dfc2d78db700e201dc6d68dc1076e0a446e28049000a4b146de400b858602a41bf85b30b6217942f38361001610f421382151b6e0f0c257800d1b860bbc001887d20ea21c4445821300ee36bc6e0868d05220124125892926ae1d141f9848f17e634fa006c00b084e0b0c054837f00f2230c006422d8466477210ac43d058602a415080c106fe07645a882e5044e2cf410a8339066e53d44648462842b0b0c05482a9123a22041a69316801b12cc424400b801a002c10c8361058602a41bf8db7079201c443090c120ea000c6e182151b5e1a4c0a6421585d208f2006c00b00620b0c054821506fe0524116800d000621f44408865112e0874112826504fe099c316862f06d6208c1e680511bc24cf4718400d845a002c0068031058602a41bf827d048b099c6f0400d845a00342188e2b045a002c01882c301520dfc719824504fb00ac9724245863e1a4c132827d1cb2362a11fc65f00560892116c00b0062074616180a906fe05ae038802b805621a20b4c6930ac505362d985b123c1002e1bf816b001636b40a4814d1b8e0ba41e8823f11320dac31c8635257e42440e8414d801636b40b58361001a10c46e8814d1bae00bc16180a90149053618f803502d2017c36d814c82d337541448dad0bce176c6c081b9053e06a443d8abd05da367a005c3610b6616c40058169048a08b2125c28f1cb109161618072845b0f1c71e86730d2647720b4c16b058602a41bf816905d236bc0178839034e074c41b884520b505a60b583610bca179c1fa800b045a05a211fc87310fe08f60e88633257d08b61e8836105860dfc2d985b10cde08b411e86db0ca619dc0e8886f20e2423c95f863906d605246dc83bd1b8908f671e83bd1ca908b63af83c705be08b401a93571b864f7c6ca81a915a108b63af85e50bb61f3465c87bd2a0105a616180731bc5002e0b582c301520bbc001887d110221c441d800b042605a46d7422384463792109c26f07a21a0412341d184de0f44123400b80160b7c05482c30006220441d81691b71002e00580a90586000c440887d0db20a844d9906705120a1c0e893571b1a36441de80331b2d0746054821506fe370471d8e49005e05241de81d11ca5002e1328291044e0a3c9ef800b077a38ec1098d8c80170b0c17780a9000641d44458ce510fa1b6410a85e50bb61f3456f800b1ca6365c109c7430a29002e44b87551082002c0a48dc10cae4ff20e8c755112e133432e8823124619dc8374181844e07820b7c6d900061d0c33c8883119a) (ReplayFast.packedGroup 6 0x2e0c0678d1d093207dc60940cf8fb6033c4068207170508f61038b208467245c390422f9cf62802116c0570cf60bcc97a42258ce643a2067c80d019d088e1208f96836b44240da41d983b21fec065421f8af2141a10ec5f5128908560108015099e05ec9c5421384062bf20fac61d22ed07663f085fb032a3a6ca0e81b683a326c462b8ab9237a4b820dcc2ff060e3e9a0d4c2e502d73ab40f041498cde452a094d4770e25033e10380ce81ef0c2c18080d19dea122c7de40cf8fb6029425284750fc22e840678377172a0fe403c40cfaa6e1f6c0ff8b3281971f843f18615032a17ec8a28ca32b7646f49089572814f3a0413c8ff0814b10fc22a407d88b611145ba407986c63fea03bc3172a0d01263ea81c328b610e2002c005005718542f287fe801716cc2d8800a804b373c13f8e3a801b373c13d8e2880171b848994005800a002c6db4005800a00044c78025087a0764024802b001a00d41e5814d0d26371c13f8de880570b3c006802b00160dfc6d282f7106e21949728dcc8093002c006802b059e01dc133837f043a218c44688691076218441f80491b4901de1678d9f05ee20dc43880351baa01c613980ca8093029c09182f300ae0bdc07b81f5219d0096012800b000a000416c8e28804b00340058dcd059a0782006c00500021b9c012800b06fe16cc6db8e31001a38ac0248e2905aa19041de9069253e385471a8da51bc205241ed8273019641cca454049801600347158005000210f416784a905ae01f2006c00500021b9c012800b1c6236dc2d985b10b6a179c2ed8319001a38a416781d90052089c11982310ca61a4c6f08273166e0bcc6d280b70046016c6c581b90961003618c82d51069002e002800100160af40068029863220d2012c5b30b621a1c3348652801b18542f288008017002c00280010dce16cc2d8800d0d260c54329823310690036005800500021b9c2d985b1004a194c11782330cd200344d94025800a0004343863f001616cc2d88025044e427c41a4025801a001400082d71365003613782891bd1002e00280010b6a00a49e4800b000a0004373802907960094006814d0d2609b414c8677057a00ac1bf85b5131e4f241e6804900e2218443490c1107601dca7982f71bc607646d7407780e2219c4598da7095a3672024cdcf1b5a367c6e381d905e62cda005c5e50bce002a017c693062a097c00b90468053001400082d9001b001400086e720d200a400683c9253e0094068829904da0b340178d9f05e6371a017cdc70b6616c42f285e707661fc43358dcb07ea462439383d118bd00a60028001001a0f0a012c5b30b624792006c5b30b6a17942f3883506fa002e18a831907ed001606082a105860124006800500161a4c2d985b1045a00a2005c049005e01dc012800b000a17942ed80a5076e00a4113874b006a1f34067816b051204a45a281d900f105ae71d8de903b209bc5a24129851225b2067c5db0bca1f346e28daf1b8209cc4b640a58182012400282c305420b9401a80d0809300bc03b8025001600141bf83af076600ac0528049096e033a068c29904da26ca067c3af019e11a43a58035053209b463c40cf858616cc2da85e50bce240c1be83f7091e1d2c64a4049819e04bc25582c301520d6c447886500e200d46ea82890091033e10a82c31ba20344038827b02460d62052c00b004a001417682eb01a20ba400583af005601dc16180a906fe36bc0b58dc6805f01dc0058005005e0ebc01580cf0149034689f82151b51033e01a83af03a21d1c6ea40a5806a1d1c6e0402f80ee002c00282c30bca176c0528db9005e0edc6e280350f9a370414487bd019e089c2a140cf83ae2d72052c0c105860a840068077004a002c00285b30b6216bc1db8029044e08cc36d80350ca61a4c06781d901a2394c6f4826f168616e40528e4881a30a249ee92ea819f176c2f287cd0b5e38fc0678e3b1c6e1ef414492b0819f16bc052c55b009901f625f890280ef00940058005058601dc6db80a500fa38a46e681d903c216cc2d8822704661b6c3a580350ca62d14718869304e63782052c005006a1d1c718407d875e373203bc03100160b0c054837f00ee0ecc6db823f1c6901de10c802f85860a84060800c805700c40178dac804b002c01583af000a0b0c054837f006a36fc01780251c95012625582eb240a18cc315835f111e21b46368dd90f7a1a92015c02b1b7d00ce1f381688057002c00282c301520dfc2f285db006a38e472581d900560edc71787cd1c9e0a243de8b5d044e2d1a015c02f004b374c0159278801b0b940f0400b80163884005837f1b6a00140068e19048638740ec802f058602a4060812f29ea20dc41d889111aa3864150874b004a00cc2a4855b1c3e00d4711896b1b1204dc6d182ed096638541448354806700cc01a8e22806721c4432837f006649e46e540338db616cc2d8866f295a194c3498ddf05d209cc0658b370646368a012c6db0b6616c450882e5044e08cc01a8653141e388c34982731bbd003601782c301520a840068dcb00560dfc0388e14801b16bc2f285db077a3854713800d1c3e00cc2dc87cd1c460a243de8c81044e3362006c02f0b5e013483c85490a1200340678837105e00946c48287035201f2012c5211c4100360968e210a423622002c00b058602a40248005075e)) (q (ReplayFast.packedGroup 6 0x26bc3f187db092e1cbc164926685571214120910684ff07dc30e89690fc2268413f8809183908860e8824700ce18744b4807903b207dc4048c1083eb51a403341d98c3a25a43f0861924824e9c1568f3c80f301e430e806712d209ec12381d10fc21f8c0fb82f7135a202462993a70bf607648de954105b22e445ee8c8f17f903de9d49100819f0814516407983a2091c033880b0c3a25a40fb8c0e80cf019c03c80cf01ee07643ed86bf0f4e07644e987e1055503de110806700f217ec3d387db08ea091c0e8827b08a21f843f18615079a0d8c1bb83611956064440581f50ff61284804822f1f2a03dcadd958486c3091c0e8807900ce033c0fb87e10f4e26944058c3505573cf497041d9a7120762110c06700f217ec3ed8475048e074413d8451019e1f843f1861d0c2a53843b68191044245dc280907b15c20ddc68487fb09420aec637943d19ce09047c28fa705de3e2203cc079019e18741ac82ab15e50d66101824680f31f841e68377048e074413d84510fb611d403c83631c2e019c3d381c3019e1f4c4868203101646dc5869007214a16742cb8ae3160e2c24242853b28b6440203cc247019e0b42033c247019e019c03c82d184062ba203cc07900ce091c06787e10c3a0ddc1e682d080f3019c3ed8475048e074413d8451019e1874168836300f23fec1ff8b0e86ab059c0ae8b0a85a32434110820315e5087600888fc80cf0b4430787db0fc208740bb81730bea1e4c12381d1019e0d5430e86190c2a183c0c8917703ce23dc03382051012459453b42d18fb611d412381d104f6114406787e10c3a4f8c3ca835504420ddc805880905a10d56404931485a3346c1b18d3084f7033c13d81d105a220246a042d183a2091c067827b1a1a117c4ea82f71a7e1f6c23a87e10fc6187479e820303ee2bec61091770bf6535c8a289a903221fec63995b51a4a33ac0f3824109163e9c7c282ef1f1909ee17b82470c3a09ec0fb8c2712d2080c57f42ad89a2016466781110e5a162a13dc24703a207dc101880904f60ab4a88897105a10ab63f089a304fe2aba13dc61d160225a4614424783a209ec1238a93055a0b764058b9c855b26143f08809173e09fe79e93a6848f0ab40e887e10c3a186413f82dd06ee091c4b482f706b20d541b0880917250d8622586190fa60d8c4048b3117920714243843703fa22fc511885d29aa03a4a008bbf01ea2dbc24b872f201a386c2b6890e86b3134402c899312f2528c9cd43558bf64e9c3f087e32a8246f479e8b6d168a323c5c8434d83fa285a123c1d104f60d2c156827b04fe074416e8a9110122a841b189670fc2112c3e98f3d24822a3424282472a3e126454381c5086e22dc4a9879a848f091c15642dda8d20ab213fc1d104fe09ec54781d113021f849d38f3d05b90d2e4058a9e855b033c0e882ad019e09ec54a898b0fc217ec17b8bab05ff3cf48e042d98f4e1f843ed8377299609e4065427b85b20744067827b172e112c3ed847503461f8430e890d0442556c5c3407987fa01e213dc27b03f6544c592427ba8d20bdc16c81d1274a09ec0d187e106ee0bfc24c834b07fa0d8c7a4834d06aa0b445b64355890a3ff21a6c5c913210d2e13d8b9113060b4217fc2ff1e9207ec59142ff8f4e068c3f082eb0b9217cc0fd8b2f1e7a1f3a17bc80b03a10bc60fd8b2e85d707ec59642d983a20b6416ec80b16fd0b6613d80cf16ee07ec590898105a31f8424c951f21261f6c164c4c50dfa11e2157c163175109ee0e880cf04f60ab64048bac85570884486427b83a2202413d87e10fb607ec598849924e2068c0f4c61d0c1e07a492285e124d909ee0d181d10fc21f6c0bf879504f60ddc15582ad17264a641c683fd20050ab63b18413047e400c5c7836317350aae0e8827f90122e0213dc1d1101218740fd8221166108fe20981630eca3cca0e8c1d10fb608fc067827a847f1f6c0e8823f1546033c5d78499265908fe3ed81d1132e2e840678baf047e1f843f1861d0fa625a4599827f08fa124c3fd849706ee2e545b882ab179a4e9c2fd91bd191e2d22155c363038a48f490c922b114e10f445c843b060e0bb4265427f819e1f6c0e8827b898e2eba121c36307fe3ff20e8c61d04f607444b4823f019e1f6c6a1844908ea09ec0e8819104861f843f187d30c2a468c1bb8d3306c6402413f847d0ff212840de8cfb01ee22ec7ca88a9045e0f7c2fd83ff1ad509fe0e881f504f5074613d8243047e033c3f087db03ee30e413f84930ff2125c1bb8c1f055631543ed8c2b1802068c3f087e3101e315c0e885fb191e2f82155c7db18561f4c23e8493183e440445d88a906c6125c60089b12b76315c1ff83df20020bd47ed40d1a0123f7417782fb01a10aa61028a3a84ff08fc3ed81f7185626c40678c3904f6090c3f1860f2a3e315c8f88c1f0f1231442fa947924cd09ee1018243047e033c3ed861d16062c440fb8ab90932547c58c827f15f209ec453820503d2282c0c3922d07c61214573427b8fb62c0c0fb8ab90c3a1f4c45c827b220109fe3ed81f72a6e2ae213ec1f7157109ee2428ae7245a081450542798c3a183c2f98e890f9e1a1c49842478ff6131a122c1f71855090e3fd84c704061fec06787db0c3a2c440fb9177187108fe3ed861d170608fc1218c1322ee080c57842438fb607dc5c1423f8fb6) (q (ReplayFast.packedGroup 6 0xb2c1628f7e89e71344279805889eb483427a90b28a2b007400980e48a2700ec07245078fe21322277c2f31f0910960af8816883f0b1c15e838f083e085c21284ee883f0e7420f43738f5e0dcc01142eb85d62a72280c20303ee2aca1b9c3730eb913d601f813a89e7165c2c244f18b3e44ba258d47d05f212c427887ab22b913c6645947d032a20841fa86d10c9250741bd9463003a03941638425083e13be2228f6089630fb41f3875d26490eb637c87ed0fe211b404883ad29fe1acc8dd83e70eba3842257c5fb2796228a1e9c5fb11423a74a578820854b131c24782f8845f11b426f82a508d64e941e98b6105462cd4a898b21000212bc3e8846b045e5272257cb6116e6138459c422f898e4e9459a87db08da11ac8e38091075a46ec8578e61045e0a9c0b485f5218a55ba1e9d51308d60f4c0af83d98fe24dca1e9c1f708d6544c4cf84b1181e294c23581f72a26080c55584b1181e11b49d28bf7095e137c15282a3166a300c39684f3181213bc2788fc907b20f4c7c394db1f7d13ce33a9131010a4c1a278c46b03ee544c2588c0f0e5a302c38c846d274a2fdc26f82a505462cd493d84c708fa13e42778dfd103a242445c88f329424faa277c46b03ee544c2588c0f098e1ff43ed943289d70064007818289c3566c47144dfa74a0be2265c203155d066e085819a896f4b7c5aa810528cd12ce10d83451eb112c60fb951308d6057c152846d0fb62cd49d28c0314120a8c19a880f18224e9c2fd91c30f4e0e3434388351f5a00047d783d114023dfa11ac23517e2518a257c1f7019d12b626b8552895707dc60641a5895606940d38e76895739940d58f1689530acca8384a78176079a152c46b054a544c60242a588d60a92243c03f26ae42b43e4446585863c7479183871e3d118e2318f171f960e4c7dd446388c63c6c1c28fc088c70e7c1c38f1488b71bcc81d90ed0eb9115637f80e2888b3ae41618f54887710dc1c7421d871e087483b4435886a373221cce7b242209b206ec01d0026037221bc0111e9510d66ec821708630e1c6e544278d5e3a72212c39d073e3c0c752904308470b0c7804421874e3c7c15f8f16883f0e6c79182cd057e3aac6548f1a883b0a8c19a8f12883717ec87c441586ee0dd4326801d0571104e95683c88807124c67443ef8f4e559a0dbc1b7031e4f221e0c3ef0d260f021fbc4eb0a6106763d9819d07ee0f6e8d1887b03d90f5e643869d18fd0f0612e825f0f66534a1dac3c1076a289a1e7c1fd17c106660cc8e70879703dc97943c98f4e019c40043c183ee07f450743b78322543c8bb40f7876e266458d8203154a2024405854317ba17ec89a93a712421d7c79e8bd301ee1dcc45d8bdb11fe059c2df40f7876e2c6c1038bd917ae1f545ea80f717a50ede0ee83b710122e321dbc3c1076d0f1e234853c878307dc1e043c5aa7a22dc4a987ea87830f0459e84c9078a202c5a243c5887a4bb41e2897b12410f1624381c50faa2ce41b181fb086e2a2445f885d29aa25ec3d380672a8226fc5a043c183ee07fc59f43b79ae62cea1dac1fd040a2c6a1d7c5950e790eb604881492a090e361bb86370eb220821b6d09906c10dae4e383f485ff2ac410582fe86d305fc4ce83c486cf0d9c1b48fe107063d821b4c39d070e3d5a1b3cfe91eb20e447ed43618bee1e9c8b34359a37a1f2217fcab1041a4be217bc0b702290b665d2820d15310b2631f935284ff51bc616427b8ee21d7213cc6670a2e17bc36585f309e9091e34387fd0ff6199c12381e500c64f9c05a861f0aae3d4c96442478cce145c2f786cb0be613d4a1893e703c6155a10ac5ef00c7018c74141f583ea33dc4088d0283eb203c4098cf883e318942b441e98bee14ba0e8d443101a204c682419f80b2497c39e416d8cde0b7c0b64079a4da05fa033c079274a019a0aec7e10fc6427c933407982ba01e413d824703a21f4c0cf81e903ea080c0f8880b162907c6101876702ce16fc40588fb15ca2e4445b827e83d30d640f4815d00f2091c0e881f710162ad20f4c07900ce1f843ed860f0932085493881e8833f019ca8981f083331f843d9819923e21a4c12f8019033e105210ac7a72a3e085413c415d80ce544c0ae427f890a4402110c7e10fc6424c933415d80ce132403c824703a2057410181f710122ada0f8c079048e0d640fb8aaa82bb05743f080790c1e08542f982fe82bb019c3ed847903ea01e412381d104f618640bf815d24820ab40f887e10fb61f2437e879883e31f8479e41d987f60d8c155415f83ee07620aec7db0f2a05740fb8c03181a2aac60884090ec2057c799415d88a21f841bb87db0f2a0e3c10c815d03e208843b1923f12de2bd40b383ad15821efc9f28f3a84432bdc58b836302ce1d9c795415d8f2a55340ae8ab715661e24556415d82ba3cac7998413248507661018aaa80f307d403c4177840a28e203cc24704f6070c3e981d108a20884033807904fe0d8c3f0837703ee0764404861d12d20b245ff8485086e22dc4a987e30fb6183c16c87fb01a211e43f586fd0e060b7c3af954f071e17d40bb90c309e608149b18a3885b3091c13d81d108a20884033807904fe0d8c3f0837703ee0764404861d12d20b245ff8485135e1f8c3ed900508f20b6437e909285b31bf493342c9848e0744033861d12d201e40fb880903b2) (ReplayFast.packedGroup 6 0x12c42e3863b05d617ec45084af0a2d18ee2588bc5096220245e345c789622f1c4058bc28963544c25845518f4a2fca1dbd389076d12c62a884b12546171c4e2462f8b2e4fea2e3c62f05d615449d28ccf28d207dc60c8bfb0c7617eca6b89212b6a03dc606838d29f51546a898550810f021ca2f4551a546171c35f93a504260fb40fb8bfb166a3064169939717dd0b4e064844d05460cd41698885110e22dc47685510d5119f63d391ea8ce31e9c32fd2c30b8914069f685a485d7544c28082ea8c57183430c87f68c03019ca0642138a92084a2adc499076d139619a82a31f590f163ea83c48957024c5f6422184424efa221d4eb2385084e1f68213088612ac5e184e510262ea2272c55b09ca2e3c2558bc31322203c4058bc5178e55043859375238a2dac5ac8b7d071a20d4338455b953a0baca89862a89cb13945d495390cfd13962558bc3166a202c5e344ab89562ea440686ff178d12ae37f8bc70956156c37384e48ab71bfc5e384e50956145e5c789912a824dcc9d394d712422dac31b935f168653ec5be44ab8dfe2f1c17584ab09cb20245e244ab9322126422b444387da1854255844309c913ee9c4901489cb081c4f185170e56141a221c4430c2a19f425583ed040e278c24f86831389042e922810b03d9110e33e84ab0c2a084c1f6844309f6081ca4b869d1206145c28386250fb647148bf9375106a1ac4272847105460d8c3fb86371f7913ee22184ab0ab60fb20c6c6010fb224540c684fb120d156e38585168887084c255867d0c2a0fb439a81c30d3a1bfc221847703c2156c4fa85fb1352535c32f95b5101a320c68095bb04820a8c41a8f848e6b1c0c1f6465f8ab6535c4fa8d6519ea31dc49087d503b2197a33ec4ab0cf91cae2fd91c5238244d4343877120751c9e30786190ad11c6e00882ba8cfb081c0fb8c328c7b12141518fb289570fb410986150c7a12aca8981f7189a203c62744ab8c7a544433e84ab0d7f07dc35f46f781264eba255d51126e64e949ba870b238a18dc0f08835274a07dc2558bfb189a3064338c2a3066a0d8c7d6463d8c7a064487585e90b1e0164a86463d8ce212c431e4671aa221bdc0fb86708cfb17ec9c9867c8def1bfc264870308f11b9e8a286c50bf6228445146d18076026a35fcc4d10163142333c49f0442450a221c45108863592283c6670a0d1ac667a881319fd185628086148d5312149f5469d840e34b2280d5130a01084e1098b9a8cff07fc596458780ce470a109c2130cfe161a342c1911d0a55d2341c59d0dca021ca7e467f83ee30944eb950c8cfb124c2fd91e9079119ce37795228ce326ac49046679022204c6ba465f9a2e203469146418b16016231ec1f70c7731444048c4e8c5f07dc62845c783ee313206ac0d50b8d0d663d3951f10021ce439a87e106b118b6120832f1f1d18ae1068ba88c2b080c54e82071615161e1038d3c8ab7156c40688091ac5156e6bc88111ac9145e6bb880d10163582109c2131735141e6b0880f1ac5139668f88131a2d12c603b89c4891f07f44b143ed87da30fc0fb8bb487db544c1f68d5286b342741ac4457a2da0f2221bc09123710fb61038bb487af0f5c64443eb87d60fb44e3441f80fa107a1aacead05ca26ca052c457014901f603e8b830886343a157c355055e2a5220fcd0d1a3a11445bb441584062c121d6c14300760502059d32b016643ea1d5c72d020e165c2c390fb0c36529a165c51525190b1628b826704d61852160c2c1058a0b2c1668ee6858b3b4c7fa42c19ef23d841678eb8854b3c0c1d28f6081b30eac06c82c50ab503661608f7480ef132437f846d03c20a942368077147a1bb462d80d9193a10dc6c982b9284a08bc163863b00ee28f4152846d284a1bb462d80d90fda327421b8d93045e1fd431784c70df20eb4248848f1a8a12c420a85db0b6a44245a94415a242165c0a091970ea10a962368077147a471c37f86ed18b61fd43f690bf082a0a949ee946321be078420f822e882b1bfc376846d18b601dc51e84150c5a139423691c7147a42fc1c7822e882b1bb437f846d18b601dc8e38a3d217e13941178415071d108e75284231e051056272822f0fea1fb42368077238e28f485f86ed0dfe316c20a841e89cb11b40f040d980ee024c0d980770cea141c51e80d909ca060c0c7910a8a0f01dc2cf89c326c601de9cb81e10c5613242358077166a08bc28386ff0dda316c3fa87ed058e107c31dd0a7070e18e67588ebe8a0f1324117862b08d62cd4283862d0dfe439c1c74635858e0e1e1c383668c674c9c991813a870f0e0c1c384448c5f0164279810723e518b61ba801d00264e52315c4c908d642fc31584c70c5a003c008803f028a04ec2cb874f053a0c7424c811a8c5b132423590b28c571324235920c8c53003c00b80e48c2b3a041628e748bcb195c3dc822c8b573bac7ad82ed1e9d160e7ea82fb1de100b6016892e89e7134c2794579912a0d722b6ce791faa158e0298f848abb395c77280531d750b061d582c11eb9156e7e882bf1fdd087626884d30b06016203bc507099211ac9cb8b35082a131c03b84f508d6087411781e08aaf1cac35887508a2702c42894543840607ec58d45358a6a3dac7e182bf1fc514d629a8faf05963d3229ac2c505823d62299c6230fba1ddc3fb45178a2e3e1415f8f8c8a2f)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3a22004c9ab001125464a888111301230e04b82fe891f123c61a469f8d0e1a3c3e743398d3e230c1a7833914e91a7e523869f18f1231e01f88c70f924274a0148c7807e5424463852b213a44d21a0c1d113ae204c19d83411485275e4cc833913a1274e7e882e91f4527463fc8a74938f204ca5c49c593be1f224e1c7a720d92706583880d162526f676f81231df1247e44d91451349247648f931a9233247448c49bb99c226f24dccee304e63aea277c4ef1de20ba477644ef85da13ba4d9ce5f05da39e24d5c12d1dc1049e0938e92934b0a64349951693433d0c7758f770bca3de24cfc75b06f9226e44d829e923f267c19b891e933f246419c897e933b00fc9b2499998f22034643499193ca20344fc4983a97220444068d7a930320345e6497f923e31f44048c7a84931a04124497d81ee2d224bdcb7110122dba4bcc811168d09563f190e924ce095412884a280f729744048a5e804f009c03d49719dca0bd475d496f893a501a4b6c5dd0bbe259e34c91e2800b00146cd4955975620445e442fb85f63e9c1798efe92a32eb44048bae928b02dc18b806292873ea47d085b91e2125060968e96927f340c4048d04927b1f248e187a70fc2277249bc09d014217ec49b493b9ad635946a78d5f24a63562145c28b04e23e92497c26f1d150a1e1438f9692472a0c4048a80923f20444068c8886af39e474b8e6f05d20d5c447888b10e241d49e3491d901a2044542491994f2202453b4917a0263f0c4968ef6922b245474a82872021245614582891d15243e0988be48b072f440fe8a3e85df160c17782ed1dfd241e09c8fee85f70bd417d8eec91fb1ffc47bc69504c519062688640824f049c77d48ed8bf633543d393769193016c46448d58a52235246cc31f033d029628a80a491af013455d908691ab1d3446348d18e9e26e2449c03b02724d22430c89310c20842464c1370139000e0548002918f1a1c14a8cae9187129419b834e91772a341518a8a8eab2d9c45d8b968dd32e945d18ba7194e212a241c4a10e5e1d52240c03b281d11fe241848116ca11fc5b14483972e2d9c2428b86890312042418b8489171ba424548bb8546240a3b7cc430ede313a45ac6e1091a295c15d48b385da4a22458c5fb0ce1197e3d383510cbd22b6264890c91530ef41dd85ce91474cdc617489b807646c244cc2bd045e11e2428c133052d18c6318885082a7054c94648979a26135c68843a99a96135c6aa40c3840e030c0648a6e843308641d443b789220eda44aced91fc60b347b548919cb204fa446c22705350da6113846f06d108ae1158352907715042c8924b10751c8636c80550d020c04124c249291a1c82443c85b015a419414b48858e9a1ffa441c6a309ae493a440c4d109a601649f081070b161ff40f6487f999e20da274c4e91382474a43ec24107bd21ce06d8bba87ef022c1fb469f867a319a1b4c36928451976a2e81428c6323ac2a9433f867e555a309c6130cb9151634f954e806f00dc31840a5843a151203ec0a500f9067624f819c90d712944bf486980ee247a433c3b1214d09ee3d2827a90b704cc4e8484b84262ea2424c7290e4a1cb402c8652908f4714392872929f2016474e48458a9256223bfc77f2a891b8e33194d88cbb183437146318cba18c208cc0ab02311a7e3db954a87af1a7c1eb484383222d5a420c4a102b920fe18393ba907b0b9437882ba9077035409f41b5832241ec0da4839979e50ca41bc19115a920ce26884d30c8105760ae9058905b44d440ec7a7103a1e1c3b990930b0d209e3a78144904701642cb821c903b17cc3c194c48b9b1e1c89185cc902b42748e545cd8f0e05e42e68aa7149a4af43e447f99026203454147e7a1ca1ac23ecc58500b11f462f9877f22691f36854870e8f7b184487747a981224dea2a8c7a90aa11ebe33795168f373824a0d8f8a86d706442fd93bd06d6071c90547978f5629ca3b4c01704c5064e0c98081037516d631290d489f717bc73d953286d706442fd87ab09f6420c51a914f0b6a054c1b5449b893642220fcc7cb03f21f3a1edc19120f6079c0e39109027501b60ca849f0ed207b41ed810700b201b23bbc1f718a51dbe26b8c3a8d7b18943ed87050fee1bcca229526867f0cfcaaa43538c7e1af4a8b433f867e0d4c52e476d856e004411c42f780b60bda3b4c7b3093e4df20cdc4a111ce491402c819a8ec7398437a8bce8ec33bcc8718fb0865b12841964755900a200c2f6936886571284195422d8cb208b2253d047131e129a257c1e3095d1d0e00c818f19951cd69c489208e571cac4908ccf0a7d1cae6558920855b134c15646b98f921abc35c8f3d21d20dba22bc49f2346115c39680588dcf27c480b46bf8c92145a358c73b00b2427a34ed0e923851a0e12095a51e1d042e250810a8c2f185c0f3457381ee2f82077c0ef0ae519fe083912303cd18ee2fb87c68b8f177489a45178c9a1cf2283c00f045202245a644b1820e2542257c627232d123e409880d18a9094e1038d6280db4f2c2ee91c70122065483d808d02e21b94129802307ce03fc03643ed8426141a175c2671ee9084e25882132a262cb2109c4af042601dc247421389622f0c17584af1322084c1f68b9b038a203c5e28b35098e4e948e2937319be2e3c23e8b6b0ee2405c0c5885b177912be24784b11736) (ReplayFast.packedGroup 6 0xa6c2b0803b0a4601848ce925d2529018630c87a7005620cc2f580610bee0fc2030c09b0b4601842c546df94b2203452f452380760ca44d4933b015a467492e8112899b133429186ff0e064c6c48c8cbd0601148e26681a902d6148c98d84ef24fa0a6c3a78ad0899b13340b54661979e25c2291c7011cc235b48af44cd83520ca414b927d0e06221a01cd2bd11a200e20a3c21d10bd02ae2c681a88073148c7d18f751fa2409c77d901f201e1a0436c930500ae02ac26680390cc221bc40f891310320dfc1c18753028e0dec8034501aa3e2d3a073c5010dbe183430c80e695031dc42ea46df8e221b7c280491d94ea20445404699a076038a2f5c7a70bc217ac961869921d10afe2b0865e8003373c70682bf0001160e24c858282d713240b548938cd654823e1cc6715be203c8e28c68866f3a74a95416b82d60cdc3b491c513310cde0d4816b159e0cf419b435589de0ca45b2433d80b64cec2778b64866f0a0c5678893058909a61348f8c82d705ac19b8355067a208c3e1958312fe13bc8e181350fc23cf43a847c382d60cdc1aa833d10461bb437c891c867b2e24ac184ef06022b442c983090f860cf45c6c80d14952e2637f86ed0e021be46b6891da38a0f3e5e78a48866f05ac56782830e9e08741e7891d171213bc1808133066e557248ec2830e9e087452943cf85061d3c10e816b079e2e24180953112390c067c68fb106023fca5c4d53126350f3e141874f043a2b3c37f86ed0e020784756803b26d60274a5587ad1cc105ae194816b06aa0f3c41181350ea22e14a98897e970b1c045bec0d903c10f3e0b5832716fa128497d880d079e292a5bec16b06aa163637f82eb8e02038a135c6af084e464a0b5c32706522b3c1359493026605aa162cfef05d63e8a135c26b05ca2b3c194870324f909ae194832703c23ab413580ad00b64f5401d80e10b1a1284089426b84d60b147a147638e0e1d8a5b5ce9d23252d960fa91c503a12d8e4058a7885670acc4014b618d1a338a5adc1f718691d8601791f121a10bbe1778760922b1a3434a89f326f2226a146c9151fe23f8c1468e8089f74c8c140400d89f60034706402d9d023bcc7f18fed1fe21efc01649b393663a02093c1271fdd2d660928918949f1a34990935f00d601a43318a4e96af45145724a558d2653dc52a47b5807e017c4ce87b501392d5696c87ce96a31eccacd4287850e106a5a7d15113052d2e8a289f304c52d0ea9889189683081453b4a2b893228aa59cc0670ffd25c69f287fe92d7187c05d9046824b04945f344e389de2c4a029c97109c6395c0298ee4845b3b8c75192a5045909261038203140904ae0958e8080ab0154124490f8e5e4c6a179c2f31df5049648781251de5234e28688d312d52c660fb8a3692ab25541038d66962f0c2cabd4b1594b2081c5094b1396da081c67b4b039442081c53a407185e6428c03844ef89de56da580c03f28052bfe29e897e95fb12641e5412b82563b3a56ac4992a3d2926730897e936f29244048a4a8f8704c4521451d98da3dd2143c7c30f8a0a1a134c2691eb50a1e28e893684eb09d414340a7814e09cc1388e94927f24fc79042879f1a0a1c737493f83a63b3a497ced91c5248440d881d31e5909d64978e8104ea3f8a497c271125d09a613482671fc5009e02a80268243048475181251cad235656a893e8cd31fcc4db41b98cd2421436983050372163424c8116919300fc46a85290b4e027446493fe95f317cc2fb9078891f07dc2474af783ce243257ac207153d278e40989e295e32cfc4098b4495df35644048d56938700fc4e1893695db081c1028a5893eb31e41038b44938f1284519499993ea081c63c880f18f51da63b489989307271c4c14aeb840a07dc5154ae9890628ca3b4c813101631f2159c6950ed20aca573c9f315cb1f3c2fb80a095bf202c6354adb901e52da56ac80f1016341a52ec80f14b92b467d18fd10602409a567c26b19363e5a135cacf04d6550c7b54acf9cd209a47454ac98a824b52563c8e125212a968158d0a861339e45528e9685070c24141901104d23dda561d029125a3bf2555caab1d2d2b067518eed1dfa2af4775428587060e6c7934283a55e0c22140c2811eee39a41468f6a85030a1414082831d290a1680882851d150486090812b1cbd097612e825b0c7e003c11c48a19dca3aec1808ec2849700fc125805f25b2228255fcc69101231aa112c7a723861f24470869904492af633d865b0d4a49549694ab38916470a0c2c18511c2162c2d1499f84b6097400b908c900753ac3ff4307860e200c00e899e9563228413145038a06098c30c86950ffd2aae73c892d1cbd2a961808e6e860b2a941828fa705fa3f52552cfcd203a0c047cf49d98bf20bfa402c02b280e20142ef941a8b274f542c9929486133e947a182831f2d0c1618483051f0923762c588dd0b450c1e4ec8802837306e47d38f85060e3bb20dccaa503720c0477f4aa59faa0c2c7784a9d8632057251ac2e7062a3e349578a3494e72d245b882411729295e1068aa294a32cfc4068b48949b1ccc80b8a418fe6264251ac0572af5289e957957a923f247c88e89a4941f3b3c505c1211de5282609c829a9403203c5d649f5968e204459f49e390162eba4efc73b00b20c648f349dd979620345d549d7802e004404f49818ee6)) (q (ReplayFast.packedGroup 6 0xcf401587a72386171430786190c3a1f341708301052a324c13a8137043a15a435a92c51a5e027a180c7a705160bd6113893c851700fc5aa4275a38600fc14a809d1192087465142338072043c0018233104654c41124233a38618643d3802b007e270c14a94d7044a0fbc8ce864083730b84056919a82d700fc337823925b215443e7412d8d8a1b0c04e410f80720394087866f0006470c307802b0c3a1f3436e812d014e1da41138066825b1f8409686b7148246f2096c2750ed1043e07280030072043c053829d14a2081c4da8224821f000c01c866f0e9e1abc10e869c81cb471400140a98cde1c0411c91d92165029e05380a91f19014e3809141217d009e8a0920c8007132407280530072009c01f80030cde0d544c18101026604dc3ed8e6103c208e4859821d289e1eb43d8816b04ca025455d903b021e031425e8d551a9621146b040e5899200e4013803f00060d544c191511cc21eb43d880e5020207840b589c716c9043e7c68fb11fe63fc47f186d90e82043c5c88ff507a2426c7ee4101930639843d887ad0cde1bd43b180fb8fe6181c4f240e585c202b40708561043a40ea030cff30e823fc2029c027000600e414a8c5d19c61b4ca158525123640fc3938d34800b001470640278072009c07d80a9018a039408e8101094a04b40308052825b0a7462e4101804e03ec0548003053a2662072c027053a0394193802701f602a4001803918ba131c3e1916f093206e2072c02701f60314054800300720d540a3891d020208cc09683091cf2039474a4147808a0b8464f40fb9f1a3ec47f98e811fe2029c3a08720818b1d143a3902880a702a406280528153029c0a34027899200e400180fb0152009c08e8355130626643ed903f1cb60a2c09a859500b212f43b181e100c301843a28fd505863b92054c26519c61b4c48d86472826520c864402781f6047400180390cde3e347d88ff306023a0417a8ecf01520d5c13289cb25fe0af443a8831004e1424a2486470d1239848644357a876246c9418983092e235217ac0fb00063fbc09a84c906a909be56d892281f7132407d41b989de05ac088876303c103ee137803903720994001866f13061f6c730903f0f5a03ec17a87450fe63e9c7ea8ee5202608cc36b82e901520b0c25c920485eb2474080812d1cf23a2c16184b906ad0a2e73087ad0bd2177c3ed821d0a5e1d8c81d88d681f73e347d88ff306023a0407d868125fe1b643f988771fde1bcc46685a50ad61c8a137c4c900720b840228003193e0d52119c9411dc906e600180390cde50ec48d9283130634d424b81b911a905be7728ec3125a3a8a0a3c28b1cdd039605482c302dd03161af8357111e21c40628fa71faa40a417488ce818b4b442b1406182d60d7444788710aba0b0c2b6400980123fba001c4c900050156170845480071cfc01c866f0006099403080c51046039452981470ea204dc2ce8055044e1bc45e78b3880ab040407d81e10e2a05ac16186d700a9051e132873f0cde0a5433080fb0dae1bc40f0816b02020b0c02acf851faa015473c41019dca3aec76187211cad039601c866f018a208c0308003008a0b8409a80ad0ea2198437780e481f70fc47c640c580c2000c01c866f018a03ec9dc891902021d440a381e102d64c6c4208a32828f19bc38186f1179e13343ff857b21d213fc2d1410f9f1a3fcc7f886810466399a080c2650e7e0a543a7800907e23e8a07dc0390006018406287011cc207848af816b00b217fc087853e818b19bc02282e1028e02b49dc80e10dde1584330875080c320cc030400380720bd49dc8061018a000c98d80fb026e2b4207dc03905ea000c98d830112fe031418485050515000e01c82f50cde31744bf93b900c203142f586f1179e1ffc4a8820700ce08c487482bd023a1cfc173810101f61d4c09b87510aae027c0c78171127e0d6c497888b04de41d47d38f8500063aea3a9c0c505ea25fc28282768bd700e417a80c512fe317433781e1047200fc4a882070a0a1d448ab859d01922bba282cc5d104d031617a897f18ba2464282870312a2081c57780c51d9e26e43a78ee08a0b19bc0f08239068600fc7c680a7060b1d3c7f742f58dda1c049538e6082d70c0445082c305e9014e76780531d7504c60988e56828f0114ab6403982d606a401c81470a0a132418245058d8a28243a8432982721d420a3c4c9028d0bd67c282f51fa9051e01c81a902d6051c182c85106a9051e01c81a902d6208c03081350266052406fc75116fa208c378866080c313bc1948a53263500e6264803923861f8436e91c500c206a40b5835501be15840a340df8f4e19c445885c50bee487c0a4403980c206a406f8327007215642b085eb09de0c1405684990a0917ae0d48561043a235473086f30e0a2f3a01cc0df064e01840d4803911aa13bc18280ad0932209201cc0df064e06a4a898039015a4f9c088876301c100e606f832700c205ac2778113024a0a6413280388227297452d40df80c200ac0d48355130602b48a887db1cc217a406f86f30e0a206c5f592a903c6044a06fc06103520d540b580df24fa0a6a06fc66300c2260c73081a906aa02b407186f52516037a291d4490bd2177c93f44cd979e259a030c4c900c10fc67d88ff30e423a02193c497064d01860d4816b099a1b148e194d70ea2) (ReplayFast.packedGroup 6 0x1419684c902924aec0a6c56d1625002600186db0992052404180050cde4aec09791710f4e52b43f286c9052a00d4123841900121dfc74e8963104227f40bf82e8825f0b3427789fc800b020c0a487db0992000c36d80050352121c2d292370b521cdc2bb82b709ea0484468812f0fee053445a412f89ea1fbc0978ecf250a0cfa15bd1710d9215443f7814d0ac5001604181490fb6132400186db0cde0adc8d986250aaa149402c873d0b4e2f3c3438801000a0fbc0fa84f509de32f408b8e0d03c6187a292c00309921b6c2be82b509de07d42ff8a8112bd0ade04181490992000c36d870b05ae169491b85a90e6e13bc0fa85ff0d923a742a8408380060adc041857a856f0adc0a484c9010607d43ed80030a4a1624834856c8b130b5c2b64525827e13bc044809525760b5ca6e86250dd62aec8e44373899a133c3c542b78292000c36d83730e7a1a1c15b848727660a6a15bc7db00061b6c0a483730e7a1a3c40086870992020c0fa800509de04dc14e40058fb61b6c95d82d70c4a155415b87f70ac600442c4800521590dce0a484c9010607d400187370b2215f42ca84ef28924aec14c42c98e0e03ec81c410f8ca203ea041c11d0292099400186db0f6e043c04181a906e61cf4343832d090e263c164448783521c2c15a42c98cee0b2415e8fef158242847d14373810606a408780030db61cdc4c7804102ab3a7431581038b8e1612041c10f02921f6c00186db02061cf434381410106189438587f70f0249d485940838db61cf434391710fb6051404191c10f92176c3f7919720aa078c08d41038cde043c0a484c900061b6c39b815501fa18942da84cf16d503f607e8107020645a439b866f22e21f6c3f286db236641f411484191d3a257c1b984a2883319443f989f1194a47b44f74155808204fc74e82950f91043e0a487db00061b6c0aa81a908321cf4343829b012a1684312870b0aaa25ac08781e0883305540a484c900061cdc2bb857d027602440d48003053245c400585630c221fbc8918af682ab05243ed80030db6055402c873d0c921a1c2ae86250e161fdc3c0848682ab19bc3d384c900061b6c39b859122d215f4a5692bb236641f42778229258e17fc74e835d1626204c6778ce719e233d45b384d702ce106479a41498992000c39d873902aa052427a85990b4a149416683230a25166639c873b0db61c140cf870b0e7601641918319024206a401f86bd216513d648e880f29910526001873b00b21ce43ed86db029213d440085130f5a06a418d819f2072198c33581e1065a02c227ac3230281052600187390e761b6c27a81a90632067c38293b3029113d6001873b00b21ce43378513064616648d986bd09e9166638593b482ab000c39d80590e721f6c26486db22fe1e9c8b88323063212740d4866f0d622dac74e85b3150209ec312822706ea05542cc8141146516662d085190679162e36d8687019a1cf42c081e881bb03740e5457b85320a5c343944a85e70bcc7d1456d93a63fba243c487297915a6277912d02810ba69d8894305d23f3c78c85b91fad158e3fd896a8abb0fbc2d0455791261c322a8c7a70c7514960d4831b0599144e36d866f033d14160aa837489ff009c14c44d390d6082c46544cda10e07c48d944558f1617521f8d0251d26143480f435d8fbe1d7481c433d80b21684876863a865b3fbc3a39024861318345b5403980721f1c3b886691d390c167bb821120410bee75a82111dbd0b3677083091fdd0ac6170829884770cf4767422d8506029c01f823a81633adc756828301620b0416687b90cae28d4779422580ee038a095cfd305863b8a05bc749053102c6141822d1d6d015e2f987730f8d010626884d30fb1000e264802b0006010416b80572576337431287db2085015e001804105ae19bc370873f06ae0c5c83b8715106600440588239060a1d44a67859d044a099448c812f0255010600180b70a02509c05b80030dc220cc02080571306470c3f0885e80af099441986e11cc21d8c3d687b1179e078481d81490cc619ac28980571d6d010641980b70056000c370835d0ed2260c1419563159e1e9c8e1866321921ad4307861921d20b6c345858b0082019c1588b6505f609a2158c83305620cb4486955f2211010649b80410b4e15a21aec0b7238a0b1648d8283133102de00182c5016e0c5c37e9076858b0b1400186e110660d7202bc0570f720b021aec299060b198c33042c5860a1bf4001831710660d5c162953112da470218bc35706864ee455983172a3d0d0ea139282858b25fc141874f05890c1600183570dc2078483b801f016202dc182834312fe1edca98805719410d0e141874f02810c1641981e100060d5c37082b919520c143db953105061d4402b87150b3254540908b8d14850c164bf891905060d0c182435794a61c048a8801f09a6190418b90c6864f024448640579d6e018432a866b05820c9c1668f8d1fe63bcc02b8b16859b0b344d0422d864e0b02098c8930e1d04ae7678ebb045a3b7a062c12b018a04c21aac01723f90cf61418f8d1eb62af47f8412f825e282a193cecf1d761794751430982463bea13ac4bd21e908ce0589102821f373c70682cd1b3503967f789ab1d250316097812a80c3031403040398f4a19a487640038992000c01c866f01ca043c01f823306aa))) (q (q (ReplayFast.packedGroup 6 0x1cf42fb858122b2091c0f4894503ca06a464288c68073000c00080b122e21e9c01480390c7e19bc33592c3035218ac2ee83510632413a01cc003000202c401484c9011600e4166812f865a2c0a01cc7a70002000c36d85a506a21cdc01c87c70f0208b2045c00300021e9c01484c90db61a1c066808b00823a743158a33278a465439e408b8006000405891b3005213242d288d10e7604844fe84ef05ae2b3c5788207148500a600084c9000600a4045891b13320a0c053866f007e08e416b8131029204ba045c001000602c4098808b03e341a48d9866f0351022e01480030992000405881310292022c19687a70f6e0af40f8805b05160a0c11d84bd18f107c60148144811745c436d8687019a330439e85f7020e051404581f1131e53020f8c8ef094504c60a080298002132400180291236266414180a70cde00fc09b82390e160b5c27781f50e760c9425085a101262432014c00100061b6c0588029029215f439e82150b4102c63ed86db0c4a1c1438587f70f0242fc0d481f1090d00a60019171016246cc3378029035102c6001800101621574001800101621b6c38381310e6e165409d82330e0e45c400080030db60b5c14180390bf6275c66842338002000c36d81a909de17fc46341318e761ac43b8833c81634ca40664001800213244c180b10466000c36d82b1026108ce00084c9130602c411982bf00061b6c331868719ae0b6c14a829b0ada074215bc9e313b90a6e39d8323033d0a5633184c91306010427791e7138e0742119c0b1099200044c180030db608cc06d81308467155c4c142298db6558c06d8cd6829b27443fc8b62816302c4001814d02ab263c0d4414d8006000426480b1029207440a68cdd0ad9052639d8148829b02c426480011306000c36d857d00b2052439e863f0c921a1c38795351389052639c83230636144c0d440b1899200044c187a700061b6c0a4814d03c2335c3879189065a18fc33792c3035202c42ee86eb209d05360a484c9000205340e882f31fdd0536001800102921324166815513a20cb4020866313061b2401a86870dc61e9c39d814d13be21040d494170452260417f85fb03661d0c0c14155829205020a6c663052a277c0d44149899200044c180030db604c40a480010992260c32f85550abe1e9c00186db0e1205340e884ef02aa078c2d3873d042b17dc34f41e38e6e29320aac5b30fc2158c400414d8292000426489830f4e000c39d81f1064a169c250921b05fd052626480011306000c36d8131099200044c180030db604ec04881490e12157c2c8855500b205340e8873d09de1924a9a890d0792158c2f384a6829b0244420890c829304ec04a84c90002260c00186db0e1a501433885a10c8a19bca9a85db0be61cec2bb81a900ce189c4b541199f46409477d8fd10cf60462081c70b0b5235c42a884cf0ee240e2041c62b291d001630687ef020500062648003000a000434387370e7244b404184ef053a03760999294810713fc0fa4001810600143ed84c900061b6c0a481550e1603748968001065a0a6c42d82328003055431280050fb61c2c0f080030db613240a480dd225a0004057881b01061cf43fb814d0b02214410a944903ea13d465e8f8d1f620bf47f587fd00c6078c4ec9158842b1e9c8b887c50429053600186db0e7a1894382804120922daca2440dd82aa1c2c00186db09921f6c002814901ba0a6c42d800500061b6c26487db0292037414d81550e0a07c419284a1064e271a06ec00502aa1f6c38580030db613240a480dd064645c42bd888681bb055431280050fb61c2c0f080030db613240a4870503e20004057881b064a128406e84c90106053492c944883e31cec02c8a9c829b45fc0a6415580061b6c26487db000a052404181f1225a0554196829b24fa08ce26484e282ab000c36d81f10e7a00140aa84c90fb6052404182330b020adc0fa912d0ad90ade36482970076467471c88ec846700140f8912d02aa000c36d84c90fb60524041804109de07d43d386c9052e559474e882083e3055400186db09921f6c002814903e20a6c93e8005053608cc26489c7064908ce16d823283e3000c0aa86db09921f6c00281490106330415e82db03e20c8c8b88523100107c61328325094207c436484f51186049a0f8d1ab1f46407c7ba8efb10c23f420aac0030db613243ed80050292020c0aa81f1065a0a6c0998569162507c600186db02aa1cf4002912d09921f6c0a480831982035c0f8885109dd07c60fa8b1322d2467c963881319e233bc8f68cf482ab000c36d84c90fb600140a4857b0006020c264917f22e20c8c0a6c32702850526337920d001218943fb878b0f021de407d4083800a000c36d85610012020c3438737261a0a6a041c0050ac2132400186db0106169491b85a90e7644b427781f50bfe1e9c1a886c9258643c2041c0030db600142b0800902720a5a004d4ad2419001626480030106001400481a902921a1c196898f03e1052600481a90006263c00186db02921cf4002808309920104166815509e9002600280830292132400186db00121cf4343832d03e2263c0a641f1859a2c0a004c66f000a1f6c00186db0e6e0024312870b0a821fdc1b981f0801300140a484c925760024097c56d03e9002695d80030e6e00140418149099204bc2c0857f0012) (ReplayFast.packedGroup 6 0xa3c0a14009808e00244198001013a1324280898303a2470c449807105de1b7434689f319ba119c15d87c9127a0f0c008801d0f0e05f204ec25100e214f44c1407191261a72023c009106600048e287db1cc21d8ca2786950992011c02dc1f504c60bbc00b90c6808f132400080091cc24544188832b121a02448dd40098002002434986db008e260c44992c90e1e036c02a873d0b22150409f85850526238202ac6930e762362023c6930db6130418f84930e7a05a400c801b00be20ec38695630f5d002636d80010d26132403887db00aa00a400489bb0e0e0b5c1648bcf0b66200404e87ef116900a6322810e80131f6c36d80290e0e0024918402980aa1b6c0008693099201c439e87db03c200a40d48535008e18942ac856120921fdc96a903d04c61e841934047a3663304335829f205604e4196895480531a4c36d866f051e011ca59871080131324038805503ea1b6c0008693023a0af438582c90a6600a400484f72722027402887a1121a0244901903c80a316ac349826502d22694028805f2892142402d409d8db61a4c39e862b21ca4f0c1f39449134900a601481a88117255440883a91ac10156264807100021a4c36d91711126022c4dd846700aa007c15d408b91261b6c0008693099201c439e91690fca022c32884cf008217fc3f9859127221b9c65284d713dd022e44986db00021a4c26487a70fb642bc74e8b6b10420272038c0010d261b6c126873b062a0c7c0cf851322e2190c383866b0e0a06a40f0851506fa198c95591cd154a14d202dcced136501568768e9d06b9011e337920d08aa194a01cc5dd0bd24b0a014c28f0275000e74e87c88003000c000872f0e5a00e40148055008e1bf437d8b5e808f000c000872d0e5e00a402a80dd0e961d2401c9263015a003c90780b9022e011c141912d12ee1ca436d90e9179e488c08c4055800600043a4804705061cbc014912d00721cb43a5873f09de015451f8c651fde3bec8128f7501b23e8c075865b00e2204451340558002000c05b8047800600043978029225a00e43a589770e521cb436d8c5d241a015405c881501ba13bc264890e805300e400180010e5a1cbc023805b03520bdc001800100b606a43a582cd0051016e00080030e9625dc337822100b61cbc01c872d022e12644c782750ada018e5768b6680b7000c000874b059a00e439786db0992016c58a82b509dd011e00080030e96039402381a9131e00a600180010e5e1d2c3a480291069011e00180010e96039401c89770e5a1cbc3378221008e263c08b84990ada2c52023c66f000600043a480a70e96039401c872f0db6011c51f84ef05ae1db202dc70105ae13bc36f4047800602e4000403980060004397874900c6011c01c8c5d225a04cc14184ef120e132425e8c628073000c01c8155099200043378063008e00fc11c870100061d2c4bb87490072016c0b582d70115011e031800300021cbc3a58749014e011c62e912d01f22e1408cc56d2b0503e6001800100c61d240538077098a4fd457e40298e7e0af40144063800600043978063225a02e409984ef01221324132811d0e961d2413a8ae303f6046205cc7490539018e001803902aa00e4264800100061d2c4bb87290db619bc5e790e9109216cc02380950122022485580632166205448680f924ca45f41b8877b0bf9018e00180010e961c0416b8063011715b44874063800600043a4866f0e061c0442485b30e9625dc110872921d21b6c5e791c12396015c2f08be907ea12bca3a40478002000c3a5814480730004001874b028100a67f78efb204a4b347d14001808e000c0148cd70db61a1c3318039000213243b4898300c6317415f82db04d20a5414d834080c7000c00080cd0db600a4ab186870cc6132401c814d1306018c0a4873d0afa29342a086510116479a031c2cd0a52048201cc039008f132401489830f4e00043b480030db60a0c0538cdd0516006c02d84ef03a21ce446340398006000406686db0052558c2cd84c904521a1c4c180390e7a13f4258866303ca166c0a240398d0e198c36d873b0292277c02c813f118e06a2014c001099200a462e82c5000200a462e84c9000600e403182830262011c987832d06723fba031c0390992000401491710f4e000c36d8687019a17dc05c873d03d202b4031803522b107a68968c5d008e13bc1a782688173132401c917f146500e626480010052317401c82830262011c09a80b882631324000802918ba0a0c3ed80030db61cec39c80591d3a1fdc2a885670b4202e619689f4808f44b42778c671026318a01cc4c9000200a48b887db0006198c01c80b902660c8c2c584f7008e04c205cc0030992000401480390082033434386630db602e439e8309278502e601480030d0e198c0008c5d099245fc05c8acf03cb1bdc486403998ba04e401c8acf22fe02e2098cf5315b902e657880b1840e4bda041c0410e7a43c474e8082813b184457b40398db61a1c1d780cc80531f6c00084c900061b6c01480391236266414180a70cde00fc116823915761c2c16b804d0162052491b805b281e02742fc95b10a5902c627a82cd09de169439d81f4807300a400084c9000645c40588039017248dc0f881490f4e1edc15e808b065a0ce411d813100b60a2a098c0e5014e291a045c1490f4e1b6c34380cd006a)) (q (ReplayFast.packedGroup 6 0x2401780a10ea204642b0883329861a7430c866d0072237208cc0a12a3e000412880a110660c440d4866f0d3903663a888330df21bfc3768237019a43c42ee85f728622372050c72f005f1324034802f238901a6004814d024e0afc090402f80020c7c8b8400d8012000400687490e9e20cc264802f0232049c4b78928805f00343a48833005e198c000868d00121b0c034805f014224a4096841b007e00ec0d486e10622194c3ab879680d30024006874f024e1d2441984c91686132400687491066198c00486ed084e09ac30880690836126c17f4069801a00043a488330cc61bb413586110e0200bc09884c900124cf403480d907a60c440f782fe801b00bc000868d19c6198c00688330d3900be00480010526132401787490e9e1b1441981270233294c48c402f899200041498009005e20cc04f84f513060484068c1270ec61584073409f90660004331868d0d3900be000800d8cc60342004c009005e317400684f3013e04fc89682ef02321d4409c828114a61324ac14119801204fc000800d0e9e1a3408c413f813e00342798009005e31740a4813f0ea204e41408a5315fd04fe00680010e9e514409f4149813e00342798009005e3174529848328a24904a98875102720a0407b8a51040e31f209fc929028504c6331868d0dfe1c043768e9d1c221f7c876875d0c524cf41f3936c813f003400480010d261d2c04f81199cb2050a066ce9d0c55027e397800c808f4514486400d801200bc62e8001019a44b402382ef023e2d943e188d523e2003427d4047819a00240178c5d00021b6c349873d1cb2097c00c801b1076027c14081191332011c26341198db6155c3498002813f1b6c331809f04510036346866326424d7c36780690f5617dc00640cd801200bc62e80b9019a20cc08c8983092e4db208cc001019a317405c885923861e9c3b4810f0502017c01d8b54821f1a3433186b50d9d033662e80b900020c7c06684c51305033600080cb8db6224c02a40b980024e943ed90af017200ac4b791c51cc2266448d85df0502017ca1e40b98fb64e9400086db063e01548b888010cc626643d9934d0501029e01c8584813f1a4c8d680b9019900be065802f1066002400080a7021e1d442ce8a53013e04640d48ce1133d0466337825d0e2a1b74a27409f814e00bc0048001100a00ac41980cb14a6043c3a885970b3e132437e86f1179e1ffc87481190352434415d83eb04b2004409883cf0502027c2fa81b10f22019a098c0cb005e000400480a7021e1d442cf86f110661bf45e7811903520aec00887ff21d2434412c88050b2e00ac1f592d90275046600080cb005e20cc053800914a6132416b82ef2636092c09d40a7819600bc41980090002294ca2880a70232088418881a90472003c01f826123fe191c38a41198c7e19bc13081a9002e41da053c0cb005e000437e88330de22f3c3ff90e90d1a1d442cf82570c320884188861d017e06a415e8a5305ce132439f8009023a04641e7828d19a600fc13a9109282a029c4a88171127d04ae3768002821f1a343a78890819700bc00480010992043c5b282ef023e032c4c1411f96a23982065c0010056293c402846701f220cc8e291c3112601c41f790d10ed224f4065825905024ad41e14119860204ea087c001005e13242808311035219bc4b788330012047406c876302021da403887a704ae1a34145828c81f31b8416b866f0ed903660d481e10472419c007803f267a018414680b6814f0d6c4459075014e0a2448b402f80120004349802f0e9604fc3978e58805f0004004802f0db606a433780d900aa1a4c39e8e592965036601781a90cde1b6c96491b301b21a4c995825f26322b5c00794c081b319bc068c6db00a902e62ca93c30bee01043068336808f124cad74009808e002400080d101720a4c19440b981a202e4023800909e603643a8829f0b3a19bc07c86e1225a417c38a40f98002002427980470172034406c829f0ea2167402284c901f219bc1778a5326360cac12a87ff2376243207cc66f015203ae38a864700e10366004874f0285034605c81e1008e002400084c901a20a3c1498ead0ea21b842ce827501b21c54321866b11262fd40758ce106a503ae1268311060e4acc1c48d1a81b307841ab8eac81a3002402380b903c21cfc132811d027e47fc3a7859f053e41f433780b70dc20d5c38a40b7805a0bbc09580b701b21efc25c85790cb21aac352850d0cf23a5a05bc0b71dbd02e6023800909e61cfc132811d00020af438086fd0de21c0c05c828f052602540488ccd0ea204e40d484c904ea03ac1108bcf08ce1ffc3e990e904aa0aec33b907b00ce17840c3837f22a64c6c4a88aef01a2105401884d901f2223c1af8e0b1d9e3fc47ad8fe30a96142c0e688af07aa244207cc86510da0bec18292d30d4a1efc7b540eb8dfa0c4494140319dbe3dcc81080311fd902e600486f10dfa011c279800101720b84330829e81731c0c15e873f04ca047409f874f0b3e0a7c83e82d7005a02e425c80d9a0263b649688fc281731cfc132811d035204fc148859f20fa00b41af888f111621b4417907502de2aac05380b70cb21434984811f1dfd02de81192d11f9d029e5618fd2808f00243a48047053e024439789a50f4222b204ecefd05da3f4a018c0312475011e00480010e96) (q (ReplayFast.packedGroup 6 0xa8c614402f8db600a4385870705920d742d987ef015e48d200dc293051e269436d8b3509ea121c16688c30b51000e000800500be0034004801b1cb2398c990864b0005006e0008005001200348e2800780be0a4c5a587c9051e1b6c34989a51d3a447400a809a800b00bc00d8007000a003402980510242049c8968c5d0e9e0bbc1408abe80a300240068005003600bc00380011232014403d4053805e006c0038005001a000446a898300a31d84177402f803620cc0038005001a0024000802f100a54c40288121025a44b417785832b05014600d802f000220cc004800d000a001ca9880510dbe0bbc07c90d1050245144624051906654c440293a70ec20bbc51581fb140500be00d8833000e00140068009000201a43b091c305de043c3e18061025a296a00dc007000a003400480010d264cac12f801b005e46b4028874b024e26dc48c82810cde0f82028d469130500be000800d000e4cac004802f0e9245149fa87a105fd00be006800700021a4c12f801b26561b6c002873d00d2224c658402d94da203453d4007800a00340048007225a00b4177802f024a01ea017c00d000e44b401682ef1066001400491c30dba1f848de8061005e1d442b0813f053d00be08c8a5a805b001c00280090db600b4017874b024e132448c402f84de049c2b0813f2ac60a7a016c0010d261b6c0038005099201a43a4874b008220549ec4007800a00340048001024200b4028891900f647c41778007005e0aca028c02d10660484002800d0012470c36e87e1237a132436f82ef088600be16b829e805b0484002800d0012000436d86930992053448c86df0e7e1d243a58041102a00bc0f089bb1d5a19bc84387150a9200b2017c005024200242648919029a1e9c3a580410e92000434986db17e6015c14f8005001205343818041001a1b7c48c82d7009a00e40129391231e29f44068a6c805b26cc01282650a624e448c788d3101229ea002c02d005e1bb438086ff0df2001400680090002014c0288c5d1ada4dac990825f05021a4c1e74053805a00bc38086ff001a0024000805126d62cd412d4051805a00bc38081e10dda1be40068001023e1a4c9958a5526322b5c85f8eac805b00bc004858d005e04e4090800909921f6c132802f0e02078437f873f001a00043a4874b13763ab458a88d7004a14c401693910662463c536402f80120034002802f00022d84028812100a604b49958b351331014627a8b352b3500be01780050012014c028812509e9014e006912d000a002441982ef01a2044a028c00d005e44b4002800900021b6c349873d166a131c3ed90af02d20144029936b0ac22b22029c2e1053d01460b4806b001e1b6c34987fd0e7a198ca248291006a412428c82790e22049c15e811300a24e42017c0050012048426484f4804b02747f840078d1a0a4413181a9002e4142002c009000a1bfc38080e3000e001437f800d00120004012932104be096c349875100a6061424681a8804b1c0400780170152431c0d44007800a1c0437f800901c600143628001000e01043a886930255001e00286c50e02000450f86ff0e7e0034004874b01b21a5c090826503c2147c46e86eb016d00160068001000a45c408f959b0fb61b6c349873d07ce097c449827b0036257a002c007099200940028009024e04ba003c025000a00242b08d71099e19b43bf84f6800b003400480010d1a198c364809f000e1b6c002873c804b00340008025005e01048e286db0d261cf404180cd014d00be012800d0012000409091c50db61a4c39e8103150226ec0d4866f12be1fcc4b24025801a0024000868d0cc60a44364809f03521b6c39e8025000b00140208b6a804b16a438582f8801b00340048001005e025c26480b918ba02fc140802500be00ec8b193ef0bf201544c1848328a250f4857805d031e4f240334055801a025c05c8c5d005e132405f82810012163402a40bf92fe04c44cc40b98002002401784c902aa025c173812100be02e49dc8983121e514401582610c7e1a5411087ff0622186430e81a9017e267401f802327de063c2fc943c8173002401784c902aa048404b813100ab000405c866f266a1bd402a810082ab13d409889188247048c77540a19dc6048c77e4025804a383204bc02f001a0b9c0048001014213249dc8983121e1d442418155051e025c654814903c23b4429a87bf206d052637e86f10291025e000800d005e093405084c905ce260c4878155051e1d449dc800903521b841889267235e190c33586fd0df6168c95981e1012e2a9444a415580122d620a4c255107104fe33782e10e29039e2ef9478814304c400080e7051e09440178009099204fc0d48149106639843d680a082931b6c02a80290c86028209fc31506224542073c0e702631cbc09c40e7805e00249d284f5024e04842b085a50e7620cc3b180e68073224c876906c805f0004004800d007200bc098805f2a3e1e9c188828b03524b848b140039126000c8768ae68263017c18a934b228a458c4ce81a8805f00bc098800915d104e64198a5282634904017412d824231741404119857e049a065d1d120da226a01cc0010012003401c80cb023220cc128807082331f24147824f0e960c5402086a10352474483686d08197000412880cb106601c2050d0390d3100e60008251001a) (ReplayFast.packedGroup 6 0x81c50e401b83823082004c79f22c1001e1d883f2800b255c88240038c2a212a000c00100060194002887b0036001c86d93211cc618fc32584c9004e00240128751026e164c01881a8804b21ec4c1870f004a0d0c1724027a1b61a540329321264e21ec145811f130600ac3a881370f69009609984811cd600ec0128195050e4512012c133090227cca3d401b8002000c002887b00ca001c99090db0d2a192c31f93270992006c333828d008e292200dc009000a00040018065000e4c84264828d0ed1002600080050006001c43d811e800f0004001800510f625bc002800100060c74a3d863f0c960572002c001000600140038025051e132400d80310352002406e80ab2772498493e401b851e132403289830fb6414c0d48cd522860a9c00d4025800a00040018065004e00a40168025006206a4a1092630e5a468c5a64025805a009c0028001000601940128033284100b60148027000a000c00084c9006206a40568135005a1d4433180de805b01940164031991a1bf44c783168053001c0028001000601940128029284201144c187db228600c2022c0250002000c0328005005250840138033898650e2014c007099200a44c14031854e23f2014c001000e13243ed90af00060014013829f28721a3433186cb2a72442c4864025804e00140128002804f0014000800300ca0a440138045005200c40dc925b24c500c60568065026a1d44016c2a72a721cb408d4029804e000c05682e100020a440039065000604d419684c904ea359c81287bf201d009e0038029004e13240628918804f00a40138001052219bc00380050006019426493b900621d442ce802d0e2a191c36e944f04c500b633786f1044e2f3c03394328053009c002800100060194014802d0fb6294ca27864b04c500b6153872d285a045a014c0270062208c5294027800e01440028001000601943ed80271cc2513c47b4027800e132400082910cde001400186db0d2644fc39e82a70afe00a4329832d0a662b5c266870b009a14c4045901e803723dc7304007800a00040018065000e1b1400d828f169600b42fb80270266226a013c0010006006c002828f004b414c0d4401b800e1b14001829f0066009c3a8801b0049009e01980070d8a0a7c0018147004d00ce00386c5053e472c4498003006604d490687510eea2122016cad31561009600386c5006600040018065000a2d2c2648024804f00cc01380070d8a0a7c2648003000244fc15380e5158e2b4c0168af907e100ce00386c5053e009c01887511046167444980eb11261b1417a40318002000c89f8144804f001c42391ca804b031413a800d8492286a003c0050002000c032800d05260a3c5a58027000e00941f791c31136122c0d44007800200341498027000a001c030800300ca2d2c4cd40278002003444982930f920a3c1328003023a002409b8133012a02243708c8d09920cb413a82bd13ca352c87687cf0be6475c6b0803109ba136c28e8fee801b0014000800300ca224c01984c9001a50e401390530352498ca1091a322861f840f14027a2e20014001800d287200cc00083e7238a1f6c24f86db04f60444a5a400d8002000c00280330992019414887c9004e053400687a704c61f3c2f98be92822127ca1080c4804f000414880330992009c0018001018a09d453a91c5227e0cb2019c00500061324019943922e600e6a9c890c80671324002800105221e9c3e78af9006600e4006c8930c8e00344e240398f4e224c2e28001000600e4030899100e100e636d913f28b21c3a019c0010522000c01391c50db61a4c89f873d0b6a03f2006c2270e1d0016001800106260c8418e800d000a0a4c14781a9098200ec056951f169e1d4490785612772038437e815c800b000c0008321063a00140198b4f00720a7c331874f043a057201ccb4f0cde45449dc822080670004001831d0642547a00dc045037100160008005000500360008003062600240848059063a0574337941e801304cc14781a8800b0c7426240038006001400680090002006c72c93230d261a5c019803926360bbc01594e501322274a8a403980020014006801b1cb21a5402f9321264600245ab403380020014006801b1cb21a4c8f89322805f396434a805f26422d2c572401b80060014006800900020a4c019801b10661d4401784c912324c6c177803919c21e8c0a44039a25a0a4c3a8873f051e099402f95170a0619dc34a8803057a1c0c2d185090a42283c05089bd0cb21a9c495886305f60844091402f803620cc019800500020034004828f0526017c01781a9122a253c065402f80be0a4c5a586e1007200ba00dc03300060034004874b0036132448c931b059a44b47f78fd105da3bea00dc001000a0a4c006828f0db6002400d4033800600cc028c4c9130500ce0008009001a001400180250526017c5a584c903a2470c1f782ef0dba00be1aa82ba804b0a3c14986db134a006c9fa8982803726948a2911d123e0d5415d81a880070004002800d00063964349811e8007000c09c80030e021bfc0028001051e003400489bb05d606a2001c003001a000400d883309921f6c3b18e61289e1a5402d401b800a000414782930006017c00680090d2626943d98b350fb620043d084f503ea00cc00d912d004a00bc0f08cbd0a6a3bcc7d887bf01da))))) (q (q (q (ReplayFast.packedGroup 6 0x251ca3681f88067001402480330e6a01145d69315000a01240198735008a2eb40368b408067012400280330bf6535c3d38053904241b41df80531986333c4904053802a2482019c045175a4c54029809b120601146b58049000a00cc05c81c30faa2d040bc8d630b5a05641d5914f0e0635746a68d5723be4d5205cc0b9168234c467c8c7b048227ac8a78843036635346b187031cfa4c8c6ab8a071f5502e68e38b40806700140228032809301249998049056e202c24740b383ee00ea035c1f71841014e0228d4080930014a5c81910f4e422c1df882080672b345a04005800a00cc02980bf2482544c15680490d72124c1d9806a809300cca8980b9006602fca898469000a0c0c02984692482012406880b301ee2b2a059c0d903ee491c45d8a91151a238c197932701663bbc07a8a9a81b32aa45568a8705460cbc10288e313fe096c3198fb50b3a18a2068c05308d249040248543040607ec5918b1f080a0a8c1978fae817f02fca898033921a00cc002819c816f18442f08938809320d4221403381a21e9c05b8af329763a64836890d161616b45828b1129762a5421e89a915f62b8c3ea81c3090a00cc4e08205140a0eac58481cf0a76511c02488f1107d02de06887a7000a036474c906d121a26a423b82bd04062e8c4c38989170e2cfc4258b6700ea0624202820b14360eac5d38033174a14440d68cbb01e603c40b0815b1299022e3c385f30f8d001605b9469000900c6018808b00b103163ba836e816f00142348053016e1b148e592410eea1e141de8849018a545c3a886470e2a1674065d24726ce082c1018a0c818b1e9c65940b9818a07ec05c40b7816e02fe05f80cb10162ad40fb8a9e817f02fc40581fb04062cba05bc0530f4e32cc02984992a3e1e9c91187e30fc2187435b86c1016e1cf49f880dd0fe625d48f340dd9336202c4e64005a8e611dc0688e990f4e10f406e8b111616202c3ea8b0d239641b43af8b050e061fac00289c081bb3a643d3843d01ba1d7c1018baf10960adc3ea906d17461c0c3f58005174903768e580d984060ada068c045161e080c4a840cd817e032e13e8aa2818b2a4c0fb8aae817f080c99640b984062c9205bc7a723d6125c02c8358815f081c4a840958be2025456c86c70a6e2232022c8110f6e026c40481e1000e2ebc0fb8203040a30e45888a79108635948a78d4f29720eac381804512762bbc27c81d31106453463e869b0f5100a65cb820500510036269800c815b0af423b40a983ee30e2051c835095217b4401409b857a001c23b409782f2026a003c469000e0782044c6651639001e0298097000e2f344fd808918ae08149678a848113025c9508007812e014c234800717420224a348b95015a28949d28b7101460a8c5398b49080e0cbc05440ad932e54340fe8b328113025c42b8007812e014c00394690112544c9d280a3048a11a40fb8c1f18020a8c2b98407065e0904054cfaf133e3e2a051c469238e02441dd9439169a050c09d80170b3a364a044d51300cb07dc154400780a6001c043809703ee203c4fc928118a9001e04b8007040a29aa003c053012e001c0fb82a9032211a403284a9011212641028a5f0c7a2992032c09700ca02261028a8280cb025c00381f70552014c4738059093206440f6810d248a0814532819b0d0a05d40478a4b0da60f5c0444007812e014c23484930f66100c0ca800703ee0aa44b48e85234644340f6861b036644a40328321022a41042be8128812f014c2348809012e26545cf880b1792543459881c5014e021ca3484c7274a2e4c23e8b6f2a7a22fc42e94d501d203d40518bbe814f07f451140979012014c04b89db2a1a4d1204bc0971012014c0e187d5014e544ca3493a503ee30745ff86a9117a22fc45b88eb12a6214ca8993a517fe51a460e843d015216740578179015a084c29c898c815f471c0d980f7264618b2056cccf010a1674a349513010e10f40ac83b1077e0eec0ed90e501822eeca3591c9036206bc07b860b087219ca042c5f90cea024c042949501a902a662193630192154c3f584d519321dba053d513014b07dc0bb40a38b2e1cb48fb80a50281025e4048053012e021c40589f725021dda04bc80900a6202c04b89f72a19025e137880b012d027e1028a2e813b4494050860f0f2502261a292e280a711a40f080a7015202b455180531666022424c8ba108d246a4a9c8b710392027c5ca408989322e844cb8469139a4a040518b7103920a8c04e8b95234a06741d880890349028e4cb80a3250102b605480a71012544c59840ab90162f22051c469020a028c17183ac8153029c0fd8aa110122a8a053c203014e07dca898ab8814f080c0fb88092a262ada051c497096e066a050d125092e028c0ae860f01cd027e151809d881212147e2409b8c4213b204cc18b0bb1025e0f98c5280b7068c2db805a81171cec4b74083854654a203dc4d709f213a202bc4d700ad01c61a48347144101ae1e091f080d303248d0928680bf017c54783f9152101860ac90f3055d017e200840d16e501768ef88e52095016e0bf8795047d015e27c893280ab14ec662405388d62f32028c1c5172d011e5e682071ad501165e082071abd00ee61c8207166500ce3818476806312740ae402d9866081c596402994ce081c50c4027985a081c594402594da) (ReplayFast.packedGroup 6 0x1c107820700060014237846b004606449ba88e7159a016450880711606288c0858175011a023c3698a450b4e3fda011c007041a081c54f8813000f00140018949000a11ac0038bab000a11ac003800322fe2802003c00500062524102800508d6001c27a800522fe000a003c007159a000a003c203000a11ac001917f12920382001c0050006001c10381ff0046009e9ba88111661008e003820f040e000c0138003000e083c002820726ea008c4088a228047001c40880050006001c0118191229e4dd423784a9040e1e345e28b6f17622d7437f82a31772135c25d8a071f8d009e50c8985202a20445cf4023800a4dd4408800508d6204c4aa4007800a000c3c6846f08d6001c5198023004e212c9ba8869175a2e9c37f8ba500521c6403d84f1174500a63ed83a122a1009e011800508d6001c519846f1206000c3c681f7005a4dd44348c3718621bfc6179359004e024c2fc910b16a617b4a2b4023800a11ac00193750072000c002846b000e4dd40fb8c350013203c61b4007800a11ac237890300060644254800900c600a415180070046286c37f833301c62e940638ebc8047001423580090052001c23780030f1a018c48182a3032212a43f2820529521bfc07180c31d8e008cab08a43065e3af2011ca6f14da168c26b8e9f1d8a177cad49440800f0024002846b000e00e410284f4801300240038003000a11ac3c6914f0046017401b898b10962e8c43486ff174e2e9403d87191cc2177c88b4037800a000c3c680070012453c011805d08d611bc48180371a6e34f443486ff1a764d6469c403780060644011907b006e079c0e380eb199e4424002846f036646ec6c98e610e9604f201bc003001200143c68007229e008c072805d000a11bc0c884a908d6240c15180eb01ce453c076878d008a03249ac80371a590116002846f08d6240c15180eb09f2333c695848501d20014235846f1206445c2ef8e610e3201141978c7501220362075c6ff0009039e002846f032212a48a7846b12060a8c0768d2901ce1bfc0648037890a03a40028ccf0386453c3c681a30fca10f41bf9117140e177c0758e610e321ca439292330f1623c447c884f117222240ed8433061e00dc1e88fca81db0014434846b08de240c3c68d5b1a921bfc6a880c909ae50c4075cec5026a3f62073c00508d61bfc6a3405d81ca0014235846f120610f45d68d4113ce27a46b18d311a9a0a8c0e185ad090a1f6c43486ff1aba355c27c853b0192135c2a7805d198e239447487d7116e44ac46f88ff244210cc2b785710a1e16f42eb814b0e3e03c432b816503190396002846b08de240c5b38cf919ea33bc43486ff19e64d646784023800e00142358039004634fc04dc80f1a8100e65008baa8047000c003800900720014235846f12060a8c3c68191095241ec8a783ed01ca203c4f28b9101ce471c0468171004603fc04d8d550752281c6c980c91d89039e270899881cb00e4002846b08de240c151914f12aa34c46a68335090a0b4c6ab80e501d2041ca6384f90e3a0112072c00508d627ac04dc19120f6079c0e39109000a445c2ee85df1cc206cc0ba83bf0762008c87293db0d2640ea022c30d2ad615d201cc00508d607d2004d42d0009001e002937500070014235890d0006081c106800710222a82003c005040e2a4c23788bb151a2a2c0038a910012476454480a309c10026002846b1026026a003c9e10009000e002846b121a11bc0068039000e000c1018b670eaa2eb45c3847f0146011443486ff174e2e94204879f031237cc7e4859f174613e4484882b11e622ac8e9915506160022022c00508d6001c486800d0072000c1018bad101e0112001c00508de028c072800508d611bc4818a950dfe2c1c064886916122bec57182a3161e25cc0739187160a494c00186231152294c66089a481cf2bcc5718ac52b36090420b8f8281cb001423580e1961e203c04d400780720014235800d121a0384101898b238a1c6400388690dfe0db474c86e8800f0014235890d001a00e407082030f4e11bc05187db0eaa2d9c4c587811206011419a80e510f2001c74687c91746212c35b80050f021f2434d846b1f5e069c0d590611e260b641d8845a81cb2e1c5b389032b36238c59f40e1800a11ac237890315c62bec57980a3054603948ec80e081cb00142358afb08de240c57182a3238a2bcc54a89730f02026c07282d3226a1f2458385dd0d6e12c428b903a81cb2bcc571890301c3566c4718ac4807300142358038810b021427840b980ca02e206fcb2503f62a4a06ec9d5202903660d983bb2871027e04f8b2281a32bac58f81fd142502fe0fb8a38815f081c5974045841a011204dcaf5161902260fb84ca80a7014c9978b2e80a707dc95c404584062eaa003c78523dd001600387a7008a17ec00294d700a500160028207094a0ada024c207041a2a7a022c005040e295c4068004806708345494007800a129405740058066001c0029511008a49041568920808b00cc00380052a22011494d8005006611a40039373274a01143af9511087a0124263847d0112026c05ccb3303fa289204dc06d038a07f41e28a1280db202c5974049808a0014019800726e64e943af9511098e070c234843d08fa2bac10281f714520f1451d4045800a00cc234800726e60efc3d385fb238e)) (q (ReplayFast.packedGroup 6 0x4494a06810f1012304c3c48c1e821f00146088c1d18ae2ffc9218167090a045a04dc1f70112084c013809b01ff161c3a493a68137001404d83c908fa019ca0687d5000a080c0af8aad02ce1d9c49391008137043c03b809a81a7435c58081b281130014069808903ee309c4078c28811307dc01380d3000a3014083808926e603fc9cb810988ba0782069c02700ce5034109800502122e4406981f7181e1e2462940d383ee044c9b9875f004e0f2423e810900ce50341098005181e554c0698167022f249ca9d4109804e084c08481f7101e202c033940d000a3044921810502ce11249d2800117fe11b40f084df05460cd478990a71f59042640581f701a7044c9b980270792019c8e193a719be17ec0698109089203fa089c0050226021a08ac005256d044e013817f04260014029880b021e07dc1e4849700ce470c002820302be2aa40b38449000211b40f088350839043e00280cc820f309c4058c2a820b546462b408780a6203c94b40858006021c9d591c704720212081c0eb099103fe3f8800081a7125c033903f000a1e6432686510e7a28ec60986f70892064c00081bb01b2063c069943e81c300149a740dd83ee309a044c0050111026e10189fe808f4ae4002c20501c2011c04d80052a26081c43f8a66808f081406e809b000a544c1038d0d008e041206ec0030002026c06e80052a2603841038d411a7a299c404914f0756350c37f8d371a7634e40eb925281370014a8982071a7e03740029513040e026a06ec205000a544c07080ff040e299c06e87d1020503fe07f80e1000a544c1038a670fb6009408840ff81c20014a8985fb0322081c4ea8d4314ce024c1b580dd15c22b340878d251a1a31cc675845f07f6088a060c2bd01c5001610295130182040c00387012a26030408180050fa203842fa819109ea41ec440892481830014a8980e10f1a173408a85cd0f1a4ee42fa9116808f1c040814005840a0012012c5fb108e44d2002d513000e001408187012a2603840128047229e13d2023c00500ce450c0129513020603843d3917f2436566c8a7820712c629d45308a6314b2290c19d816706c61a0a012c0052a26081c0339143004a1edc40783ed01fe1e2468c4025800a019c8a195130206001c0708191040e0094566804700021c2ca1884491a2e346c4e788971a12339c2fd8ae10f4e4714acd876b022609046f285ee804b001403391432a26040c070820714ee258c530802514c60f243d3847d1042471438c8167040e25843af877d0ee216fc4af88fb14e222dc895856f0c0a4402023c43d000a544c08181c301c2081c02389eb1ac6346c6a68167022e355c2939209298e2414083885503b603041ed41178e16001a023c0670221001e04c9497000100161028047000e544c0018001292e1c0440787b700060004a8980e1040e045c1f6870b1a9600141d481d503ae33249044047800e1edca8980030002525c2288047022b081448c4047aa26260c10380030002038438183ab229e075c49d4007840a544c0018001292e03841038047022a045c003914f14ed045e8a7937509e9045638580032a26038410393751ac6355c6a6800103aa075c904890111d612b2023c451040e011c53c4113832241ec34890ab03ce071c88481b5251a13ac10f813c8223064482287a70bf6453c3e7903f03f103f601084cf258e060a023c207008e114422485fb1a3a27b488b408d86fe4eac07e4019801e0064046410fa64e185ca0d410d81b21322085c639058e1fc41c34109a72e03f60f0802381d6008a070c203040e544c07e806722862bcc0848103020a2bec224836301c20abc5858789161e1c2c1e4810b160e11f4582920911f622dc0de86052305038608482072a2603f408281030fa21c04070410b95e649a43af921707f60fbc3648ac48213544c10380fd05a104161038903013211740004103840e024c000841f08be04062248d4281fb081c013800d040603f2023c2071a82114402340ffab3a34c207ec0fd004e081c07f8b0f01c220243808b1081ff03f401382070006000457d845116223a6458586f50e0e1e043de8701161a1c2c58391c522fe075407f86490cfe1cf207fd1c512e6257c3718b090aa2149c58240fd840e009c481800300021134a3840f98fb647143fb90b90f9103de1038461089a350a05bc495245202dc91640f5800211840f040f3800611ea078c0032791017e103805e81db0e5414240eb80062262016c213005903a63d2898081cf000c0f540e5800611ca06cc00308f1026600184708127000c23a408f8fba09ea046c36502f5021675081b680e3000c11a4063873a108202ec493033101161bf8434806f3b242224029880e21f2013c0030991008e2268000801317b4aa48800800f1b0c8a040059aae203c6aa4003800a11ac003890d0006081c0ff8026800700142358007121a1e34519800308de4d040048b27109600dc5d5802900462e9c5d193d322ea1bfc3ce8b8701322e9201bc009000a11ac003890d101e4dd45d64009800e0014235934108de240c486878d1466000c0fb802d001230d40118c2d005230c401b8c3726b21bfc617403799220012014c7312902165c31781090bc6183430c8141075a437a011c00508de0212004c00508d6001c0fb8009000a11ac00393751219001e00180051292) (q (ReplayFast.packedGroup 6 0x256a055c4b50001029e107898a8137193c328864b0c8a03ea033c7db15b9011e04487d1008d0196001878101f1016e0ff8b7680ab2eac5bf843f173900be22e844708a62e5a014c00500c9009e0868023804e008c033809b0046019c54795132491008e017802900ee008c03395130199008e02d802f0052029c8e580770046019ca898ccf28d220741098055150e02ac5924055805e00a402d80a70d8a161c3818ccf23962074109872d07de01dc011806703f62a4c54d8a9700aa2a62053c02f005201dc01180672a2651a406b40678052016c01780912376474443991c700ee544c9d282ad28d2019c26487ff0456141c433950329361e542e185c102e6064ca4892c1232d029626b8f2e80b7016c08980a7005e00a402d80772a26161c1e4805d004656bc1e581050e9a02945ca8a73154610147cc40a5805e00a4a8980770046029c40b8029005e016c2c3951300ee01741e583c92b5e008c3d380a701be02dc0528637016a034c58f40b7881e0fec54840b5805200bc03b8023014a18dc0fd8a8d152653ec54840a780b603fc014405b80b600bc01480770045016e02d80f5005102967ce8fe904ce09c41398f711d22324c80d405b80b600bc01480772a26017407084c9087a02944bd80b51012033202dc4c9087a00bc01480772a2651a4070805b014e084c2fa80a512f602d440480b7170502d602d80b4816f20245ca8a73166648f4459879a814f00bc014843d091201dc02d80a512f6029c05acbcd16624a645c987d5038a0aaa053c5b7101202d45ca405b80b62dcc2088b9280b70fec2038b8080534e5c26480030c02029c2648003005212641e48023005e49141ba8997172a2e845c18bcd048612145b88603016e2a8c02d82128053029c01180cd0992029c001802902262dc403391c307922e0c5ca80e9020e0e3407095af29f5041e0018113022e00ba06fc75f0ece041a053c4c90006045403387a724460464011880b05e2029a06bc0df01ae4a5c543923f15210466264800300ce00bc08a8113238617ec66f93a70d3e1bdc08b9095290619c208bc5fb05be32da08ac0230051043e31095808083010432e40ed871603b41cb83811e09042693e943881a72c8ca7d8b24805f4e5c0179513017102861bb86370eb21f2a036c389214e0e62017c0232756544c0369469005e0284a6b80ca814302840fe8809166102860508a1680db01b424c8413005101b603681fd01a5041e7448212820b1f2413b8b0104d903d61e38067224903a616e8ba081a728944058a20814f0d2c551402faa26032c053802f01a60edc1da40d3805e029ca8883ca805f029c2fd80d3032a420c8b987ab21f254fc01783b881a7008c05380d3132e156c05c40d3814e17ec89a84132a22125c9d395b50992000c1c6806701a64a748e180e90e9a1c5a074c0e910162e44a7d8b7e81d3202c5b640a78046029ca898b3110122cca070c02312f9029e05381dd101202e2053c1f7014d036e37a903921da534206bd29710124cb205fc003002208c406b883c816b2dec4048703170629fc5d987650b76252c3e040ab9e922c8a052cb79173d02865128a0d1446286491f8a14812f029404b409d81122d1a04bca2303fa2cc2046c08d25e22c6a046c54325dd02160fb834c80532dec0558bcc804702242d78005010a011c0118097016a07dc6228c57011a304c22480a10bea02fc60f83ff06c60274600848500ca4d8c61e8029114e22ac44f88b9105210cc15080db238e32dc0ac821881b7300460f8be1283609041ee8c4b0b2e3e62014c48506c60f8c0148187237e2f8205fc601011b023404b40b58046011c00280da8143001401180cc812f008c00282448047202410280b5012e1f5422881c303ee011c0428089000a310c4d79297182228e42fa880b00460004033946918a6122460e9243014230ec5ff848503b206f45ef88bd012232dc8df91bb11ea0b5485789bf07ba312205ac09708a2000c0004097800a07dc0878047810a022400285f3008e07dc4d880e1020a19c2023c0891d320f2423e8067281a470c08985f3010a001404b880b226a03a43c181f7008e02d43ea81c30e320014aa98c41135a54ec80b88bd1182311c47a853b12b21744304404783ee02242f991351016172440e8046816b0ab40824097811217cc00281f7134620b40834085840a001404b8065016a025c04280f501121884002880900ce47cc05f8105903a4dca05ac097000a0194002880b1631025e0428023000a1c0c05a809701b707dc082409781ea02140118703012d02d64058809000a1ddc042802301ea025e04480050bea064c49a80db0c424e940339373274e47cc8e1903f0dee04eca1f811b016a24c2042c08901ea17d40018aa7012e05e4000808502120234535410990121144534402381b2042401140f583ee03840448621000a202440580f5147228dc4ae89351d32045a07ac80b1012022407a800301b2036c02386ad0232045207ac00501ea00042288703020d046649a8621022f161c2f9881d24de526a084c1090001044e24b83c881130814044402381b2078407a80231a1d026e002815e8113022404d81f7000a28c403b8c2b004e080c55780ff021f2024614409b83ee009c04d8089042600140878077145a28e43c48b35145d043e013809b0112084c002854500ce) (ReplayFast.packedGroup 6 0x34a02dc0e50f1d009604491348043029c01281dd0041004609083110022046414c4025819e00140128003014e2dda012c4a50126204400182071702204c040802500b500860018020819f000c09b8b21026a033a09bc003047a301a09ac003002e1092098cb75040e343202fc05f152a2ddc1fe8b8681ef03dc0988b97089e2eba099c171238d04c622c8441174102a600280a8810f0af4043401f857a007a027c2bd009d019615e8064802b00540f040bf817e0782097d22503c1001e15e80068047008c0f0412d8dfa0782051c2bd0145025604a81e08207040c0f0412b857a3302094c2bd0ea9049e1b481e0808301040f040fb81f60782092d42303c1048e15e904282430af483b40e7857a039a06ac0d503c1047e15e89c8823b0af48d940f3857a03ca08dc2bd210d039615e80e482330af48594117857a509208ac2bd05f1044e15e8834821b0af48c3410b857a41fa022c04503c1041e37a81e0820b1bc40f040db8e06078206cc2bd0e29034615e82b8816f1c1c0f0409f857a036204cc2bd0131023638581e0802b1c1c00a40858c3e42a42a340538046000c85f808500ee005ca34951300460784117808d013e12cc029409f816e0fec20781f715590216a3495130046078411783b5043603447ac83fb010a027a068c02303c2131ca8983b5065e125c068402b804608940154015802a036a081c01506b903fe00a8a5281fb005442040fb802a1d8a07cc01507a503d600a836c81d7005411040d5802a2fca064c01524e502d600a952c814300549f9409d802a4f92047c0150dc9022600a91b48107005480b4071802a4272036c0151d39017600a8bce808b005481c40278056132200bc0170033008c08181e0802f009ca348019238e0dfc26380170046024400f91bb02d2398200cc06d003202240228b45004e132440783d90139006600a8027008a01b441b80190fa207dc5ee880f17bd006600a8837004e0064022802303c22c6ca348b3b274a1f4459e8b3701062d1a022c4c904ca000c022953f00b901160368265004601c404d87f1005618943f681e1045e086c02290430e0a000c00b80b50c92098413686cd0bf6028404740b5802a008c0f080b506ee035440d8151071d01e61528f5a80db0324264400980da17b42f0837f01d61fb43fa8e610a0a0e3c3ae814f01ea1c1c358800900f103d604c806c81d70384036c37f00d903a6617820716550036435800c81c7083454440e18136024a06ec0dd1b9a38d41c88e1481bb03742188dd881bb0e0c1ce8e26808f118c02380de816b0b1c01b804b073e0e7481880dd016a3c0a023c39f0726011a06fc465134d037681883791e2e3c6c009839d21663c0206bce89104205fa069c89313050326011807701b1018e16387f1006e018c1cf8422816b0b0c7524087802a51b438786db0d3901a600183c8809f000c0b68c1b2165011e76a8fda8057008c3898003008e19bc85987112366004400995130fea072c01590a8808f011c0018023243a51a41bb871303c208bc3f8804f087641da027c04f0006008c90e946906ee0784389810b045d013e023800300464874a3483770e26078411787f105960e3a023c01500461c4c3f887f50fda011c64e804f00d2038c87e910a80d3008c38987f50fe2011c64e84e70dc202d4001921d28d20ddc01181e1045e012e31a8638808f011c0ee80230e26000c0258086808f011c0349513165d01a60118713008e203ca8987d11661011ea34804700460784389822f0fe21fd40648089000a01a40fb8c150386080c55685cb2b02056426a8631293d01a601187130fe2011c001921d28d20ddc3fa8089016a034c263800500460784117843d08fa0d9c1c7833502b207dc06b81c306c6527c034884d0c0a102a06bd3a517f1034e002802303c208bc21e84c708fa0e3c0ac80dd000a008c0f081c306c6527c42688b703ee10cc15193a517f902d60b685ce808f02d40239469000a07dc60b4047816a008c389921d00060f341bb8047000a07dc620404780460784117804706c6034a023c04701a700140fb8c22808f008c0f087f50fda02242d793a5008e410c40784e519f902d601181e10e2608bc90e8003176e2e64a34837717160d8c9d28b990046078417c84e516d100de01b8fb91ec1029e01180eb03c1026e01180d881032dfc0028c0f03ee2dfa02dc20d151d0166103800529c10086010820729c1008602d8b20802f020400b81b28033008c0f0822f0991005e00a80170031007e14e9033052d005602c8021002a193c328864b0c8a1fcc00f809b13f2188c40340599012005432786510c96191402c87f313ed01663f280b50046016432784d10c8a029a05ac015132a081c4f540a78b1e1c52010c021003f029c05a8207003d02d600a89951022262a053d513274a0ab2010c0150c9e194432586450fe6026c0448992802b008401180a7002a193c3228710814f00840538625100d029e0138021802a19440108207273d00864c5801f800a4d0200acccf003e00540108cb512e5008600f802112b6081c4b040218402007c104898a803f016432886450cfa007c4248ad50559007e02c867d0f4e00542d88021003e029ca8987db166a072c642851b06a20682053c0230c9e19143874015814e02d429f801520ae28f407e40b5804e029e29f8005014e)))) (q (q (ReplayFast.packedGroup 6 0x3c02286bf001a047c00a4011803600145ad8005009e007400d80b30ad60044251401d809e00f400780450d7e00743c086e30aa1007600d801d0001004600d800f0bee011400088ef00960042027c01b003e029a01ec01b003e01143ed91c3014d007e00d80c3101e007a007c01b0012003c01c8005013e006c0078009014d008e00d80a6801f01148e280230db61e049ba804f0fa202cc3ed80650f92224c371903f0d9e0314a568127024a003c01e8169052d008e00d8055001201143e8943101661f6c0008059012602dc01f914301fa006c0bf84a3000a02e4011805f1746212c0b180a480b3011400d87a7001a208202ac01b0012014e0698ba4809f006c00480bc809701b4022c01b0015010e00d80bc807f006c4864003800601e201dc003025d00de00182c0806b000c064403180061fda015c0051745001e081880f0072001c69f4027800606a2011c00500b10086002847e803f081c022401b80061322000c0030001005e20f807d002d0036001800100d21e0400e80551026003400f8035164e07ec05a8a94801b000c3c087db23861dc43be8083000201a4358801d00aa204c5cb81bf003610a4216849f0c6e000c034849f0002024c04680670fb6470c010800d0b4a06440668fbe804300840c8955915c2033443d80511f0100860108058803f000c3c0800100d2019c00e805900aa204c5cb849f01120d8c31b801f004305fc030805f1e49007e001800100ce01a43c087db23861dc43be80830d62024c046801d019e016402a8813172e2d9c5d3849f0c6e02241b1853b109616b40c880cd022202042d280ef1f7e23c4217890a803b081c00281f7184211246034011840e3452005c2b703ee0adc0028207186a202c01d40098156000e0058009004603940188021000618040088117003d0046001920d00150026015800b001219bc00e80030016002408d8117005603cc08c803f002619bc9068031004200449e08e61021604741bd805b0d7e16d4013402b801200ac063809880570024056804f0015007e0858010803b021c4c1400b801203843f8809901c2002c0158021003a1584042401d81320384005802b01ce000c02187ed0aca032c06a815101b1002e04c80e1098e014c018802100060b1c031800b0e0a1fc437f804b006e429ca0e801d07ce1eec248864901ae0a6400f92970dee025a06cc0310042012c06e881a81ab05ec0878182819b263c0f68319094d026e0028baa8063002404c8003019a026c01890b5219500c63fa87f10062048a066c7ed01c1005e00b8101175d01a603480cd01b245c46b48d3f01c2035400040d9a2e2081c15b40d588a20ada066d17100d2204c40580cd187203460028bae819b204c405933080d3008c03480cc8167446c3f0951f22e2038406680e10002008c06882b7040e02cc228880b1a7d02ce01180d1056e001405940d18e520352066c00122e212fc07b40cb8006054cac086d4818f1bfc005405380a6038205cc0051529014607480050171006e02881c3003501460288b268187203c5d540bb902202ea035c00500d502f60228baa8063008400180308177094c5e240b1967e03a405840b9970e09045b3409f901e2d6a03bc0c31436031c5d240478bbe17a4297915c804f06cc00640178896117c5cb4011808e118c06f801105863f841c28fe88023011c76e8047134e0e1476b400b8022002c04d401180ee1b84011800b01b219ac3378121098a0b0400880010fd202e400b80cc8017002c01340118046125408a400b80ee1b8406880bb017a008c264800300a6045426380110d66002c8c240778992032c013812100460b1c0988077013e005c01187f10dda03e401b87bb012d04c6065802100060484011809b0fe2018c263804b0922429a03bc0770045032e013804f8046013ca898077819601dc04f412182421322076c01920ba03b2090c02b01c102060398a3280b302045bb40198102006402c8b76820f167c8354081902602040108207094a20340008b83012632fa036d1c5226a1a7c399806c8207129409a404f809e0022076c43d01d903ce079800880cf188c03340d181a2008a07dc4d70a9903a60028b3e81cb1fc404f40a7975a017498a4093805e04c4226844116ed02260028b8680e7001450d405d800a2eb2022c00516b500d604484a2801303940044031842e037200ec759283900260708107011a1fc405380730006008407d805d008a002406b9135071e176c1ba8093003a461430981208013038401087f100e6008c02280090006029c083805d01f61fb401880e9134a00d481f86cb02061cf48ac94db0a560a5a074d59b235a09b44cc404581c21fb4053810700ba200407d87f1006201cc011914301d201144cc91ad04da0f9c3498102808b041c02e880101f604dc022903f0d260a6209bc6490b661d7435f83e707d20a6414b86cb0a56456200ac5f7002904d6409881112a9033e5d28813176d00c60678030824300840018f290c6e0212049c00302ae0dd2018c0e5006102160428f0b1ef60e7c7b64085810a3ce41ce8f30810b0e6c1d390188063038401887f1016e1f9c07d40318006085c018837506ee00740ab94050eb61fd404240318046024c05b803081d3106c486408581f61cec04240e5804632fc04940d3800a07dc07440cf811a0382053c023016e) (ReplayFast.packedGroup 5 0x740198207197e010c00a80548087081c08380548067081c01984410001007600e801e801f003c0864033a29e00ca016c8110019008600f80eb003e167c35d83f7011d007e021802d003e012402180210059010e0ff8042805b02bc016401b8036014202dc01b00ed016600d807280af006c044405580362542029c01b0251013e00d8ba68097006c5c3404580362eb2020c01b175d00de00d8b26805b006c61a400f80361bfc007402380362c9c011801b164e28cc486802d000e00dc361800d0082011a016c01b164e28cc4868027004a012c0068045005e02448e3807f237605640168809000e005c2938e9f1861012e00d890d006300c4003404580362c9c486800d008a1e34023c809002d011600d8025001a1a8c1328027164e00b44418c310036228c016800d004e00945938a33000e0004404859703aa005c83094310df23a7c03780472059010600d890d1466001c01dc037197e04ac07f40378b3e12aa013c01b00a5008e00d8019000211240354021a29e002200bc01b0151004665f8006801b008c0ff8023040e013c59840098012006c008800512a2006c0028011002e012c0448027005e001c01b80250f4e00c44d480b900420144202818900ea082c03983ab008a000400680db05b214ec01d88db01f644dc425869b011500ee45283e507be174c21540178036004400b40278036004400b801b0022012c02a84a1000e000407b8027008202fc0c080db000a015c084803a80af006c0258011032e03c40be8e9912a101060c084370122177c14f94390266010404e888480ab004402a40278022009c02ac005003602cc4a8402780360044000800501ee060400384a112a200c4362889b2362041438d80268097001c008804a809f006c004805c8097006c22b800512a10046003801b285a25243ed80370022002402e802b0112470c65f801d02260a8c8ec84e1005d004601a801b000a1edc0128011009602ec42540118dfe2044008404b902203fc38c872d00ae011600d8005174d00f600d80d08073006c05c4037803600140048b96804b002400d802504fd00be003802f040e038c017820712f200c6395801c805f006c058402b803600145b34025803600aa00fc01b0135000e01b83a3074a000c1678ea4803b006c00c801d197e00bc000401d8036005e00b8000802b0d84394872500e1004600d80051749003600d800e8017006c51940078036002c4c1800d011a040c0038022801f03dc000400b8036002c006808d0036003431280010fb600c43c08092801b002400d801f014e0114006800f0bee0092006c01b001e004401c85f70096006c0088039007a)) (q (ReplayFast.packedGroup 3 0x140fb80230dfe011a001c7b30f6e007c001802500aa1bfc01a8e611d3e009c425871900f6013a001d53928fa00fa000c01f000200fc00186ff0046009c0fb804b0f3e062c00780250dfe00ea007c035109616b426b801311f644143dc81df001d004e01a884b0b5a3164007c0a1009d000e40480170081000600480210942007c00a8001003600bc02b859f229e00e4202800326be3e62001c01b1f324cac3a84001800a005400f86c728320004ab380448003007c7578015004212840008019001e02fc096809501b64372000ceaf06fe202401e86ff006a19b49099485009a32fc27b8013000203b40014015803e) (q (ReplayFast.packedGroup 2 0x16c060800303fa00dc4a4802b00a60ccc0518ebc8003001c39f800d10220002005c0110013002c00680550012202401440098016001c39f8055040e0022005c007000b00c43d3906d00090026000800c800b002401f40038016001c02c8009000603d4016400380b2081c512880d00b1000600f80010006) (ReplayFast.packedGroup 0 0x380050002000c005800d040a001c00488110dfe)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok33306 : (runProg 6 (evenMask 217) (s33306,get4 s33306 0) p33306).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H4_R1.H2 := by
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
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z20 := (m.upC 0 1 [1, 4] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z24 := (m.upC 0 1 [2, 4] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z28 := (m.upC 0 1 [4, 8] (by decide))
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
  have Z149 := (m.upC 3 0 [2, 11, 19] (by decide))
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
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
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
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
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z307 := (m.upC 6 0 [7, 2, 38] (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
  have Z319 := (m.upC 6 0 [2, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z474 := (m.upC 9 0 [11, 1, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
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
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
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
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z923 := (m.upC 17 1 [19, 25, 1] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z956 := (m.upC 18 0 [26, 2, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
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
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1062 := (m.upC 20 0 [28, 4, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1089 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1090 := (m.lowC 20 1 [21, 22, 16, 28, 52] (by decide))
  have Z1091 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1094 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1096 := (m.upC 21 0 [20, 23, 17] (by decide))
  have Z1097 := (m.upC 21 0 [20, 23, 29] (by decide))
  have Z1098 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1106 := (m.upC 21 0 [23, 17, 29] (by decide))
  have Z1107 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1109 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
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
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1209 := (m.upC 23 0 [22, 31, 7] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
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
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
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
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1420 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1423 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1429 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1431 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1432 := (m.upC 27 0 [31, 11, 59] (by decide))
  have Z1433 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1522 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1531 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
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
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1615 := (m.upC 30 1 [26, 22, 14] (by decide))
  have Z1616 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1627 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1630 := (m.upC 31 0 [30, 27, 23] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1636 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1639 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1642 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1645 := (m.upC 31 0 [23, 15, 63] (by decide))
  have Z1672 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1673 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1674 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1676 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1678 := (m.sepC 32 (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1743 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1904 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1905 := (m.upC 36 0 [38, 44, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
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
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2200 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
  have Z2499 := (m.upC 48 0 [52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [56, 32] (by decide))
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
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
  have Z2524 := (m.upC 49 0 [48, 51, 57] (by decide))
  have Z2525 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2526 := (m.upC 49 0 [48, 51, 17] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2661 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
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
  have Z2734 := (m.sepC 53 (by decide))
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
  have Z2794 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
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
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3065 := (m.upC 59 0 [57, 63, 27] (by decide))
  have Z3067 := (m.upC 59 0 [57, 51, 27] (by decide))
  have Z3070 := (m.upC 59 0 [63, 51, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3283 := (m.upC 63 0 [59, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3349 := (m.bitC 2 5 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3583 := (m.bitC 27 2 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3587 := (m.bitC 27 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3767 := (m.bitC 48 1 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4128 := (m.poolC true [13, 19] [32] 0 1 (by decide))
  have Z4132 := (m.poolC true [13, 21] [32] 0 1 (by decide))
  have Z4136 := (m.poolC true [13, 22] [32] 0 1 (by decide))
  have Z4140 := (m.poolC true [13, 25] [32] 0 1 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4319 := (m.poolC true [21, 25] [32] 0 0 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5099 := (m.poolC true [13, 21, 59] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5123 := (m.poolC true [13, 25, 55] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5129 := (m.poolC true [13, 26, 35] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5144 := (m.poolC true [13, 28, 55] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5163 := (m.poolC true [13, 35, 61] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5179 := (m.poolC true [13, 41, 55] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5187 := (m.poolC true [13, 55, 59] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5250 := (m.poolC true [14, 26, 37] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5429 := (m.poolC true [21, 22, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5509 := (m.poolC true [22, 25, 26] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5582 := (m.poolC true [22, 55, 61] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5747 := (m.poolC true [28, 55, 59] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5832 := (m.poolC true [37, 55, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5847 := (m.poolC true [38, 55, 59] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 23] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6130 := (m.poolC false [6, 27] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6362 := (m.poolC false [18, 27] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6409 := (m.poolC false [20, 27] [40] 0 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6457 := (m.poolC false [23, 29] [40] 0 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6558 := (m.poolC false [27, 54] [40] 1 0 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6602 := (m.poolC false [30, 33] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6735 := (m.poolC false [3, 6, 20] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [20, 27, 30] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7761 := (m.poolC false [27, 51, 57] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  intro h16 h48 h64 h78 h81 h88 h92 h93 h112 h118 h127
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u46 := (R u64 (R u48 (R u16 Z2451 16) 48) 64)
  have u44 := (R u64 (R u48 (R u16 Z2454 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 Z2455 16) 48) 64)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s33306 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R (R u127 (R Z3260 u111 111) 127) u128 128),(R Z7694 u92 92),(R u1 Z3 1)⟩,⟨(R u16 Z788 16),Z4735,(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1419,Z5233,Z1419,Z1419⟩,⟨(R u45 Z2307 45),Z6430,(R u45 Z2307 45),(R u45 Z2307 45)⟩⟩,⟨⟨Z172,Z3524,Z172,Z172⟩,⟨Z1003,Z4898,Z1003,Z1003⟩,⟨Z1574,Z5405,Z1574,Z1574⟩,⟨(R u49 Z2588 49),(R Z6820 u88 88),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z332,Z3712,Z332,Z332⟩,⟨Z1161,(R Z5009 u93 93),Z1161,Z1161⟩,⟨(R u107 Z1819 107),Z5575,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u118 Z2775 118),Z7189,(R u118 Z2775 118),(R u118 Z2775 118)⟩⟩,⟨⟨Z509,(R Z4140 u78 78),Z509,Z509⟩,⟨Z1308,(R Z5124 u78 78),Z1308,Z1308⟩,⟨Z2041,Z5970,Z2041,Z2041⟩,⟨Z2985,Z7490,Z2985,Z2985⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3324,Z7777,(R u65 Z32 65)⟩,⟨Z906,(R Z4764 u78 78),Z906,Z906⟩,⟨Z1439,(R Z5258 u93 93),Z1439,Z1439⟩,⟨(R u109 Z2360 109),(R Z6510 u40 40),(R u109 Z2360 109),(R u109 Z2360 109)⟩⟩,⟨⟨Z192,Z3569,Z192,Z192⟩,⟨Z1042,(R Z4918 u78 78),Z1042,Z1042⟩,⟨(R u127 Z1618 127),Z5434,(R u127 Z1618 127),(R u127 Z1618 127)⟩,⟨Z2647,(R Z6872 u40 40),Z2647,Z2647⟩⟩,⟨⟨(R u16 Z355 16),Z3767,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1193,(R Z5060 u78 78),Z1193,Z1193⟩,⟨Z1876,Z5640,Z1876,Z1876⟩,⟨(R Z2809 u63 63),(R Z7229 u88 88),(R Z2809 u63 63),(R Z2809 u63 63)⟩⟩,⟨⟨Z559,Z4208,Z559,Z559⟩,⟨Z1324,(R (R Z5146 u78 78) u93 93),Z1324,Z1324⟩,⟨(R Z2096 u112 112),Z6118,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u43 Z3015 43),Z7532,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3388,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z941,Z4787,Z941,Z941⟩,⟨Z1521,Z5288,Z1521,Z1521⟩,⟨(R u113 Z2507 113),Z6602,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z247,Z3596,Z247,Z247⟩,⟨Z1097,Z4940,Z1097,Z1097⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5461 u93 93),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨Z2669,(R Z6961 u92 92),Z2669,Z2669⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),Z3847,(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1211,(R Z5081 u78 78),Z1211,Z1211⟩,⟨(R u109 Z1918 109),(R Z5714 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u64 Z2845 64),(R Z7401 u92 92),(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u45 Z622 45),Z4336,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1353,(R Z5176 u78 78),Z1353,Z1353⟩,⟨Z2197,Z6214,Z2197,Z2197⟩,⟨(R Z3076 u44 44),Z7586,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3488,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R Z986 u81 81),Z4828,(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1539,(R Z5329 u93 93),Z1539,Z1539⟩,⟨(R u49 Z2532 49),Z6740,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z296,Z3656,Z296,Z296⟩,⟨(R u118 Z1140 118),Z4964,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z1755,Z5506,Z1755,Z1755⟩,⟨(R u118 (R u113 Z2714 113) 118),(R Z7003 u40 40),(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z474,Z4012,Z474,Z474⟩,⟨Z1254,(R Z5102 u78 78),Z1254,Z1254⟩,⟨(R u118 Z1985 118),Z5775,(R u118 Z1985 118),(R u118 Z1985 118)⟩,⟨Z2958,(R Z7432 u88 88),Z2958,Z2958⟩⟩,⟨⟨(R Z750 u47 47),Z4564,(R Z750 u47 47),(R Z750 u47 47)⟩,⟨Z1382,Z5206,Z1382,Z1382⟩,⟨(R u107 Z2230 107),(R Z6362 u92 92),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u127 (R u109 Z3143 109) 127),(R Z7641 u88 88),(R u127 (R u109 Z3143 109) 127),(R u127 (R u109 Z3143 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),(R u64 (R u48 Z3276 48) 64),Z7702,(R u1 Z14 1)⟩,⟨(R u16 Z794 16),Z4747,(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1423,Z5238,Z1423,Z1423⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R Z6454 u88 88) u92 92),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩⟩,⟨⟨Z179,Z3543,Z179,Z179⟩,⟨Z1007,(R Z4905 u78 78),Z1007,Z1007⟩,⟨Z1586,Z5415,Z1586,Z1586⟩,⟨(R u113 Z2603 113),(R Z6833 u40 40),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z336,Z3718,Z336,Z336⟩,⟨Z1166,Z5014,Z1166,Z1166⟩,⟨Z1837,Z5588,Z1837,Z1837⟩,⟨(R u118 Z2779 118),Z7193,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4151 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1312,(R Z5129 u78 78),Z1312,Z1312⟩,⟨(R Z2047 u111 111),Z5986,(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2989,(R Z7501 u88 88),Z2989,Z2989⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3337,Z7788,(R u1 Z37 1)⟩,⟨Z921,Z4769,Z921,Z921⟩,⟨Z1472,(R Z5265 u93 93),Z1472,Z1472⟩,⟨(R u49 Z2490 49),(R Z6534 u92 92),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨(R u1 Z200 1),Z3575,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1063,Z4923,Z1063,Z1063⟩,⟨Z1627,Z5440,Z1627,Z1627⟩,⟨Z2652,(R Z6907 u92 92),Z2652,Z2652⟩⟩,⟨⟨(R u16 Z361 16),Z3793,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1197 u88 88),(R Z5064 u78 78),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z1882,Z5663,Z1882,Z1882⟩,⟨(R u127 Z2818 127),(R Z7242 u40 40),(R u127 Z2818 127),(R u127 Z2818 127)⟩⟩,⟨⟨Z579,Z4228,Z579,Z579⟩,⟨Z1328,(R Z5151 u78 78),Z1328,Z1328⟩,⟨(R Z2101 u112 112),Z6138,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u107 Z3033 107),Z7537,(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3418,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z959,Z4796,Z959,Z959⟩,⟨Z1525,Z5295,Z1525,Z1525⟩,⟨(R u113 Z2512 113),Z6634,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨Z267,Z3603,Z267,Z267⟩,⟨Z1103,Z4946,Z1103,Z1103⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),Z5467,(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128)⟩,⟨Z2674,Z6969,Z2674,Z2674⟩⟩,⟨⟨(R u1 Z414 1),Z3858,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1216,(R Z5086 u78 78),Z1216,Z1216⟩,⟨Z1943,Z5754,Z1943,Z1943⟩,⟨(R u118 Z2867 118),(R Z7411 u88 88),(R u118 Z2867 118),(R u118 Z2867 118)⟩⟩,⟨⟨(R u109 Z659 109),Z4364,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨(R Z1357 u92 92),(R Z5187 u78 78),(R Z1357 u92 92),(R Z1357 u92 92)⟩,⟨Z2203,Z6298,Z2203,Z2203⟩,⟨(R (R Z3100 u92 92) u128 128),(R (R Z7591 u40 40) u92 92),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3495,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z991,(R Z4856 u93 93),Z991,Z991⟩,⟨Z1556,Z5337,Z1556,Z1556⟩,⟨(R u113 Z2552 113),Z6784,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z300,Z3674,Z300,Z300⟩,⟨Z1149,Z4981,Z1149,Z1149⟩,⟨Z1772,Z5529,Z1772,Z1772⟩,⟨(R u113 Z2725 113),Z7029,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z480,Z4056,Z480,Z480⟩,⟨Z1276,(R Z5107 u78 78),Z1276,Z1276⟩,⟨Z1991,Z5784,Z1991,Z1991⟩,⟨Z2968,Z7442,Z2968,Z2968⟩⟩,⟨⟨(R (R Z773 u80 80) u111 111),Z4579,(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1398,(R Z5211 u93 93),Z1398,Z1398⟩,⟨(R u107 Z2238 107),Z6382,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u64 Z3171 64),(R (R Z7650 u88 88) u92 92),(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R u64 (R u48 Z3283 48) 64),(R Z7736 u92 92),(R u65 Z20 65)⟩,⟨(R u49 (R u1 Z840 1) 49),(R Z4753 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1428,Z5244,Z1428,Z1428⟩,⟨(R u109 Z2317 109),(R Z6474 u88 88),(R u109 Z2317 109),(R u109 Z2317 109)⟩⟩,⟨⟨Z184,Z3550,Z184,Z184⟩,⟨Z1019,(R Z4909 u78 78),Z1019,Z1019⟩,⟨Z1604,Z5421,Z1604,Z1604⟩,⟨(R u113 Z2613 113),(R Z6846 u92 92),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z347,Z3733,Z347,Z347⟩,⟨Z1185,Z5019,Z1185,Z1185⟩,⟨(R (R Z1859 u40 40) u44 44),Z5608,(R (R Z1859 u40 40) u44 44),(R (R Z1859 u40 40) u44 44)⟩,⟨(R u118 Z2783 118),Z7206,(R u118 Z2783 118),(R u118 Z2783 118)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4168 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1316,(R Z5134 u78 78),Z1316,Z1316⟩,⟨Z2079,Z6002,Z2079,Z2079⟩,⟨Z2993,(R Z7507 u88 88),Z2993,Z2993⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3357,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z926,(R Z4773 u93 93),Z926,Z926⟩,⟨Z1477,Z5270,Z1477,Z1477⟩,⟨(R u49 Z2494 49),(R Z6550 u92 92),(R u49 Z2494 49),(R u49 Z2494 49)⟩⟩,⟨⟨(R u65 Z226 65),Z3583,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1071,Z4927,Z1071,Z1071⟩,⟨(R u16 Z1637 16),Z5445,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2660,Z6935,Z2660,Z2660⟩⟩,⟨⟨(R u16 Z370 16),Z3800,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1203,(R Z5070 u78 78),Z1203,Z1203⟩,⟨Z1886,Z5669,Z1886,Z1886⟩,⟨Z2823,(R (R Z7251 u40 40) u92 92),Z2823,Z2823⟩⟩,⟨⟨Z606,Z4248,Z606,Z606⟩,⟨Z1339,(R Z5162 u78 78),Z1339,Z1339⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6182,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u127 (R u107 Z3042 107) 127),(R Z7569 u88 88),(R u127 (R u107 Z3042 107) 127),(R u127 (R u107 Z3042 107) 127)⟩⟩⟩,⟨⟨⟨Z88,Z3455,Z88,Z88⟩,⟨Z969,Z4801,Z969,Z969⟩,⟨Z1529,Z5301,Z1529,Z1529⟩,⟨(R u113 Z2518 113),Z6678,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨Z272,Z3632,Z272,Z272⟩,⟨Z1112,Z4954,Z1112,Z1112⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5475,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2678,(R Z6977 u88 88),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1220,(R (R Z5091 u78 78) u93 93),Z1220,Z1220⟩,⟨(R (R (R Z1967 u40 40) u46 46) u54 54),Z5761,(R (R (R Z1967 u40 40) u46 46) u54 54),(R (R (R Z1967 u40 40) u46 46) u54 54)⟩,⟨(R (R Z2891 u88 88) u128 128),(R Z7417 u40 40),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨Z679,Z4456,Z679,Z679⟩,⟨Z1362,Z5194,Z1362,Z1362⟩,⟨(R u43 Z2216 43),Z6318,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R (R Z3104 u92 92) u128 128),(R Z7599 u40 40),(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z149,Z3501,Z149,Z149⟩,⟨Z995,Z4861,Z995,Z995⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5352 u93 93),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u113 Z2556 113),(R Z6800 u40 40),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z316,Z3682,Z316,Z316⟩,⟨Z1153,Z4989,Z1153,Z1153⟩,⟨Z1779,Z5543,Z1779,Z1779⟩,⟨(R u118 Z2764 118),Z7098,(R u118 Z2764 118),(R u118 Z2764 118)⟩⟩,⟨⟨Z488,(R Z4080 u93 93),Z488,Z488⟩,⟨Z1290,(R Z5113 u78 78),Z1290,Z1290⟩,⟨(R (R Z2018 u40 40) u47 47),Z5847,(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨Z2973,(R Z7451 u92 92),Z2973,Z2973⟩⟩,⟨⟨(R u16 Z778 16),Z4636,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R Z1408 u92 92),Z5218,(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R u107 Z2270 107),Z6406,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u118 Z3202 118),(R Z7655 u88 88),(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R (R Z7757 u40 40) u92 92),(R u65 Z25 65)⟩,⟨Z883,(R (R Z4757 u78 78) u93 93),Z883,Z883⟩,⟨Z1432,Z5252,Z1432,Z1432⟩,⟨(R u109 Z2325 109),Z6498,(R u109 Z2325 109),(R u109 Z2325 109)⟩⟩,⟨⟨Z188,Z3559,Z188,Z188⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4913 u78 78),(R (R Z1037 u88 88) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨(R u127 Z1608 127),Z5429,(R u127 Z1608 127),(R u127 Z1608 127)⟩,⟨Z2626,(R Z6857 u40 40),Z2626,Z2626⟩⟩,⟨⟨Z351,Z3741,Z351,Z351⟩,⟨Z1189,Z5054,Z1189,Z1189⟩,⟨Z1869,Z5613,Z1869,Z1869⟩,⟨Z2787,Z7218,Z2787,Z2787⟩⟩,⟨⟨(R u107 Z554 107),Z4192,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1320,(R (R Z5140 u78 78) u93 93),Z1320,Z1320⟩,⟨Z2087,Z6050,Z2087,Z2087⟩,⟨Z2997,(R (R Z7525 u40 40) u92 92),Z2997,Z2997⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3376,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z932 u81 81),Z4781,(R Z932 u81 81),(R Z932 u81 81)⟩,⟨Z1490,Z5275,Z1490,Z1490⟩,⟨(R u49 Z2499 49),(R Z6578 u40 40),(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3591,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R (R Z1093 u81 81) u93 93),Z4935,(R (R Z1093 u81 81) u93 93),(R (R Z1093 u81 81) u93 93)⟩,⟨(R u64 Z1643 64),Z5451,(R u64 Z1643 64),(R u64 Z1643 64)⟩,⟨Z2665,Z6944,Z2665,Z2665⟩⟩,⟨⟨Z392,Z3830,Z392,Z392⟩,⟨Z1207,(R Z5075 u78 78),Z1207,Z1207⟩,⟨Z1890,(R Z5709 u93 93),Z1890,Z1890⟩,⟨(R u127 Z2831 127),(R Z7281 u40 40),(R u127 Z2831 127),(R u127 Z2831 127)⟩⟩,⟨⟨(R Z615 u92 92),Z4316,(R Z615 u92 92),(R Z615 u92 92)⟩,⟨Z1343,(R Z5169 u78 78),Z1343,Z1343⟩,⟨Z2175,Z6198,Z2175,Z2175⟩,⟨(R u64 Z3063 64),(R Z7576 u88 88),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩⟩,⟨⟨⟨Z113,Z3463,Z113,Z113⟩,⟨Z982,Z4816,Z982,Z982⟩,⟨Z1534,Z5317,Z1534,Z1534⟩,⟨(R u49 Z2525 49),(R Z6725 u40 40),(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z286,Z3641,Z286,Z286⟩,⟨(R u118 Z1130 118),Z4959,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1743,Z5496,Z1743,Z1743⟩,⟨(R u49 Z2694 49),(R Z6992 u92 92),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z459,Z3881,Z459,Z459⟩,⟨Z1224,(R Z5096 u78 78),Z1224,Z1224⟩,⟨(R u118 Z1979 118),Z5766,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R u113 Z2934 113),(R (R Z7424 u88 88) u92 92),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z688,(R Z4540 u93 93),Z688,Z688⟩,⟨Z1368,Z5198,Z1368,Z1368⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),Z6342,(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,⟨(R u45 Z3125 45),(R Z7612 u40 40),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩⟩,⟨⟨⟨Z163,Z3517,Z163,Z163⟩,⟨Z999,Z4866,Z999,Z999⟩,⟨(R (R Z1570 u78 78) u93 93),Z5378,(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u49 Z2576 49),Z6809,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z328,Z3688,Z328,Z328⟩,⟨Z1157,Z5000,Z1157,Z1157⟩,⟨(R u43 Z1789 43),Z5548,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u118 Z2771 118),Z7138,(R u118 Z2771 118),(R u118 Z2771 118)⟩⟩,⟨⟨Z501,(R Z4124 u78 78),Z501,Z501⟩,⟨(R Z1304 u81 81),(R Z5119 u78 78),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨Z2028,Z5860,Z2028,Z2028⟩,⟨Z2979,Z7459,Z2979,Z2979⟩⟩,⟨⟨(R u16 Z782 16),Z4716,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1414,(R Z5224 u93 93),Z1414,Z1414⟩,⟨(R u107 Z2277 107),Z6418,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u127 Z3250 127),(R Z7680 u88 88),(R u127 Z3250 127),(R u127 Z3250 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),(R (R u127 (R Z3261 u111 111) 127) u128 128),(R Z7695 u92 92),(R u1 Z8 1)⟩,⟨(R u48 (R u16 Z790 16) 48),Z4737,(R u48 (R u16 Z790 16) 48),(R u48 (R u16 Z790 16) 48)⟩,⟨Z1420,Z5235,Z1420,Z1420⟩,⟨(R u45 Z2308 45),Z6438,(R u45 Z2308 45),(R u45 Z2308 45)⟩⟩,⟨⟨Z173,Z3525,Z173,Z173⟩,⟨Z1004,Z4899,Z1004,Z1004⟩,⟨Z1577,Z5406,Z1577,Z1577⟩,⟨(R u49 Z2590 49),(R Z6821 u88 88),(R u49 Z2590 49),(R u49 Z2590 49)⟩⟩,⟨⟨Z333,Z3713,Z333,Z333⟩,⟨Z1162,(R Z5010 u93 93),Z1162,Z1162⟩,⟨(R u107 Z1827 107),Z5581,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u118 Z2776 118),(R Z7190 u88 88),(R u118 Z2776 118),(R u118 Z2776 118)⟩⟩,⟨⟨(R Z510 u78 78),(R Z4144 u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1309,(R Z5125 u78 78),Z1309,Z1309⟩,⟨(R Z2043 u111 111),Z5974,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨Z2986,(R Z7491 u92 92),Z2986,Z2986⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3325,Z7779,(R (R u65 Z34 65) u81 81)⟩,⟨Z907,(R Z4765 u78 78),Z907,Z907⟩,⟨Z1467,(R Z5260 u93 93),Z1467,Z1467⟩,⟨(R u109 Z2361 109),Z6514,(R u109 Z2361 109),(R u109 Z2361 109)⟩⟩,⟨⟨Z193,Z3570,Z193,Z193⟩,⟨Z1044,(R Z4919 u78 78),Z1044,Z1044⟩,⟨(R Z1619 u93 93),Z5436,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨Z2648,Z6892,Z2648,Z2648⟩⟩,⟨⟨Z356,Z3769,Z356,Z356⟩,⟨Z1194,(R Z5061 u78 78),Z1194,Z1194⟩,⟨Z1877,Z5641,Z1877,Z1877⟩,⟨(R Z2813 u63 63),(R Z7236 u88 88),(R Z2813 u63 63),(R Z2813 u63 63)⟩⟩,⟨⟨Z565,(R Z4212 u93 93),Z565,Z565⟩,⟨Z1325,(R Z5148 u78 78),Z1325,Z1325⟩,⟨(R Z2097 u112 112),Z6126,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u43 Z3019 43),(R Z7533 u40 40),(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3412,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z956,Z4789,Z956,Z956⟩,⟨Z1522,Z5289,Z1522,Z1522⟩,⟨(R u113 Z2508 113),Z6610,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z261,Z3598,Z261,Z261⟩,⟨Z1098,(R Z4941 u93 93),Z1098,Z1098⟩,⟨(R (R (R Z1674 u80 80) u92 92) u128 128),Z5464,(R (R (R Z1674 u80 80) u92 92) u128 128),(R (R (R Z1674 u80 80) u92 92) u128 128)⟩,⟨Z2671,Z6962,Z2671,Z2671⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),Z3848,(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1213,(R Z5082 u78 78),Z1213,Z1213⟩,⟨(R u109 Z1925 109),(R Z5715 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2847,Z7402,Z2847,Z2847⟩⟩,⟨⟨(R u45 Z628 45),Z4348,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨(R Z1354 u92 92),(R Z5179 u78 78),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨Z2200,Z6222,Z2200,Z2200⟩,⟨Z3080,(R Z7588 u92 92),Z3080,Z3080⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3489,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R Z988 u81 81),Z4839,(R Z988 u81 81),(R Z988 u81 81)⟩,⟨Z1540,Z5330,Z1540,Z1540⟩,⟨(R u118 (R u113 Z2549 113) 118),(R Z6742 u40 40),(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨(R Z297 u78 78),Z3660,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u118 Z1141 118),Z4969,(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨Z1756,Z5509,Z1756,Z1756⟩,⟨(R u113 Z2718 113),Z7004,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z475,Z4028,Z475,Z475⟩,⟨Z1255,(R Z5103 u78 78),Z1255,Z1255⟩,⟨(R u118 Z1986 118),Z5776,(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨Z2959,(R Z7434 u92 92),Z2959,Z2959⟩⟩,⟨⟨Z764,Z4568,Z764,Z764⟩,⟨Z1383,Z5208,Z1383,Z1383⟩,⟨(R u107 Z2232 107),Z6366,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u127 (R u109 Z3145 109) 127),(R (R Z7643 u88 88) u92 92),(R u127 (R u109 Z3145 109) 127),(R u127 (R u109 Z3145 109) 127)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u64 (R u48 Z3278 48) 64),Z7703,(R u1 Z16 1)⟩,⟨(R u48 (R u16 Z795 16) 48),Z4749,(R u48 (R u16 Z795 16) 48),(R u48 (R u16 Z795 16) 48)⟩,⟨Z1424,Z5240,Z1424,Z1424⟩,⟨(R u109 Z2314 109),(R Z6457 u88 88),(R u109 Z2314 109),(R u109 Z2314 109)⟩⟩,⟨⟨Z180,Z3545,Z180,Z180⟩,⟨Z1008,(R Z4906 u78 78),Z1008,Z1008⟩,⟨Z1589,Z5418,Z1589,Z1589⟩,⟨(R u113 Z2604 113),(R Z6839 u92 92),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z340,Z3719,Z340,Z340⟩,⟨Z1167,Z5015,Z1167,Z1167⟩,⟨Z1840,Z5595,Z1840,Z1840⟩,⟨(R u118 Z2780 118),(R Z7196 u40 40),(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4152 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1313,(R Z5130 u78 78),Z1313,Z1313⟩,⟨(R Z2048 u111 111),(R Z5990 u92 92),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2990,(R (R Z7502 u88 88) u92 92),Z2990,Z2990⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3349,Z7789,(R u1 Z38 1)⟩,⟨Z922,Z4770,Z922,Z922⟩,⟨Z1473,(R Z5266 u93 93),Z1473,Z1473⟩,⟨(R u49 Z2491 49),(R Z6538 u92 92),(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨(R u1 Z206 1),Z3578,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1064,Z4924,Z1064,Z1064⟩,⟨Z1630,Z5441,Z1630,Z1630⟩,⟨Z2653,Z6915,Z2653,Z2653⟩⟩,⟨⟨(R u16 Z364 16),Z3794,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R Z1198 u88 88),(R Z5065 u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z1883,Z5664,Z1883,Z1883⟩,⟨Z2820,Z7246,Z2820,Z2820⟩⟩,⟨⟨(R u16 Z582 16),Z4232,(R u16 Z582 16),(R u16 Z582 16)⟩,⟨Z1330,(R Z5153 u78 78),Z1330,Z1330⟩,⟨Z2102,Z6158,Z2102,Z2102⟩,⟨(R u107 Z3035 107),(R Z7546 u40 40),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3433,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z960,Z4797,Z960,Z960⟩,⟨Z1526,Z5296,Z1526,Z1526⟩,⟨(R u113 Z2513 113),(R Z6654 u40 40),(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨Z268,Z3608,Z268,Z268⟩,⟨Z1106,Z4950,Z1106,Z1106⟩,⟨Z1678,Z5469,Z1678,Z1678⟩,⟨Z2675,(R Z6971 u88 88),Z2675,Z2675⟩⟩,⟨⟨(R u1 Z420 1),Z3859,(R u1 Z420 1),(R u1 Z420 1)⟩,⟨Z1217,(R Z5088 u78 78),Z1217,Z1217⟩,⟨Z1950,Z5757,Z1950,Z1950⟩,⟨(R u118 Z2869 118),Z7412,(R u118 Z2869 118),(R u118 Z2869 118)⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),Z4384,(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1359 u92 92),(R Z5188 u78 78),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨Z2204,Z6306,Z2204,Z2204⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z7595 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3496,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z992,(R Z4857 u93 93),Z992,Z992⟩,⟨Z1558,Z5338,Z1558,Z1558⟩,⟨(R u118 (R u113 Z2553 113) 118),(R Z6794 u88 88),(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z307,Z3675,Z307,Z307⟩,⟨Z1150,Z4982,Z1150,Z1150⟩,⟨Z1773,(R Z5532 u93 93),Z1773,Z1773⟩,⟨(R u113 Z2726 113),Z7073,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z483,Z4064,Z483,Z483⟩,⟨Z1278,(R Z5109 u78 78),Z1278,Z1278⟩,⟨Z1996,Z5786,Z1996,Z1996⟩,⟨Z2970,(R Z7444 u92 92),Z2970,Z2970⟩⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z4580,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1403,Z5212,Z1403,Z1403⟩,⟨(R u107 Z2239 107),Z6390,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R (R Z3183 u46 46) u54 54),(R Z7652 u88 88),(R (R Z3183 u46 46) u54 54),(R (R Z3183 u46 46) u54 54)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R u64 (R u48 Z3284 48) 64),(R Z7738 u92 92),(R u65 Z21 65)⟩,⟨(R u49 (R u1 Z846 1) 49),(R Z4754 u78 78),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1429,Z5245,Z1429,Z1429⟩,⟨(R u109 Z2322 109),(R Z6482 u88 88),(R u109 Z2322 109),(R u109 Z2322 109)⟩⟩,⟨⟨Z185,Z3553,Z185,Z185⟩,⟨Z1025,(R (R Z4910 u78 78) u93 93),Z1025,Z1025⟩,⟨(R u127 Z1605 127),Z5425,(R u127 Z1605 127),(R u127 Z1605 127)⟩,⟨(R u113 Z2614 113),(R Z6850 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z348,Z3735,Z348,Z348⟩,⟨Z1186,Z5034,Z1186,Z1186⟩,⟨(R (R Z1862 u40 40) u44 44),Z5609,(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,⟨(R u118 Z2784 118),(R Z7215 u88 88),(R u118 Z2784 118),(R u118 Z2784 118)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4176 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1317,(R Z5135 u78 78),Z1317,Z1317⟩,⟨Z2081,(R Z6006 u40 40),Z2081,Z2081⟩,⟨Z2994,(R Z7512 u92 92),Z2994,Z2994⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z927,Z4774,Z927,Z927⟩,⟨Z1487,Z5271,Z1487,Z1487⟩,⟨(R u49 Z2495 49),(R Z6558 u92 92),(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3585,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R (R Z1089 u81 81) u93 93),Z4931,(R (R Z1089 u81 81) u93 93),(R (R Z1089 u81 81) u93 93)⟩,⟨(R u16 Z1639 16),Z5447,(R u16 Z1639 16),(R u16 Z1639 16)⟩,⟨Z2661,(R Z6936 u92 92),Z2661,Z2661⟩⟩,⟨⟨Z380,Z3818,Z380,Z380⟩,⟨Z1204,(R Z5071 u78 78),Z1204,Z1204⟩,⟨Z1887,Z5670,Z1887,Z1887⟩,⟨(R u127 Z2827 127),(R Z7255 u92 92),(R u127 Z2827 127),(R u127 Z2827 127)⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4256,(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨Z1340,(R Z5163 u78 78),Z1340,Z1340⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z6186 u88 88),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u127 (R u107 Z3044 107) 127),(R Z7570 u88 88),(R u127 (R u107 Z3044 107) 127),(R u127 (R u107 Z3044 107) 127)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3456,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z970,Z4803,Z970,Z970⟩,⟨Z1530,Z5307,Z1530,Z1530⟩,⟨(R u113 (R Z2521 u81 81) 113),Z6682,(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩⟩,⟨⟨Z276,Z3633,Z276,Z276⟩,⟨(R Z1119 u54 54),(R Z4955 u93 93),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5482,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2679,(R Z6980 u88 88),Z2679,Z2679⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1221,(R Z5092 u78 78),Z1221,Z1221⟩,⟨(R (R (R Z1969 u40 40) u46 46) u54 54),Z5762,(R (R (R Z1969 u40 40) u46 46) u54 54),(R (R (R Z1969 u40 40) u46 46) u54 54)⟩,⟨Z2893,Z7418,Z2893,Z2893⟩⟩,⟨⟨(R u16 Z682 16),Z4476,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1363,Z5195,Z1363,Z1363⟩,⟨(R u43 Z2217 43),(R Z6326 u40 40),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨Z3105,Z7600,Z3105,Z3105⟩⟩⟩,⟨⟨⟨Z151,Z3503,Z151,Z151⟩,⟨Z996,Z4862,Z996,Z996⟩,⟨(R Z1567 u93 93),(R Z5363 u93 93),(R Z1567 u93 93),(R Z1567 u93 93)⟩,⟨(R u113 Z2557 113),Z6801,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z319,Z3683,Z319,Z319⟩,⟨Z1154,Z4992,Z1154,Z1154⟩,⟨Z1780,Z5544,Z1780,Z1780⟩,⟨(R u118 Z2768 118),(R Z7109 u88 88),(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z489,Z4084,Z489,Z489⟩,⟨Z1296,(R Z5115 u78 78),Z1296,Z1296⟩,⟨(R (R Z2020 u40 40) u47 47),Z5850,(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨Z2975,Z7454,Z2975,Z2975⟩⟩,⟨⟨(R u16 Z779 16),Z4680,(R u16 Z779 16),(R u16 Z779 16)⟩,⟨(R Z1409 u92 92),Z5219,(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u107 Z2271 107),(R Z6409 u92 92),(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨Z3203,(R Z7657 u88 88),Z3203,Z3203⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3320,(R Z7761 u92 92),(R u65 Z27 65)⟩,⟨Z894,(R Z4758 u78 78),Z894,Z894⟩,⟨Z1433,Z5254,Z1433,Z1433⟩,⟨(R u109 Z2326 109),Z6501,(R u109 Z2326 109),(R u109 Z2326 109)⟩⟩,⟨⟨Z189,Z3560,Z189,Z189⟩,⟨(R Z1038 u88 88),(R Z4914 u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1615,Z5431,Z1615,Z1615⟩,⟨Z2628,(R Z6863 u40 40),Z2628,Z2628⟩⟩,⟨⟨Z352,Z3756,Z352,Z352⟩,⟨Z1190,(R Z5057 u78 78),Z1190,Z1190⟩,⟨Z1870,Z5614,Z1870,Z1870⟩,⟨Z2794,Z7225,Z2794,Z2794⟩⟩,⟨⟨(R u107 Z556 107),Z4196,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1321,(R (R Z5142 u78 78) u93 93),Z1321,Z1321⟩,⟨Z2088,Z6066,Z2088,Z2088⟩,⟨Z2998,(R Z7526 u92 92),Z2998,Z2998⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3378,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z933 u81 81),Z4782,(R Z933 u81 81),(R Z933 u81 81)⟩,⟨Z1492,Z5282,Z1492,Z1492⟩,⟨(R u49 Z2502 49),Z6582,(R u49 Z2502 49),(R u49 Z2502 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3593,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R (R Z1094 u81 81) u93 93),Z4937,(R (R Z1094 u81 81) u93 93),(R (R Z1094 u81 81) u93 93)⟩,⟨(R u64 (R u16 Z1644 16) 64),(R Z5454 u93 93),(R u64 (R u16 Z1644 16) 64),(R u64 (R u16 Z1644 16) 64)⟩,⟨Z2666,Z6950,Z2666,Z2666⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),Z3842,(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1208,(R Z5076 u78 78),Z1208,Z1208⟩,⟨(R u45 Z1892 45),(R Z5710 u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u127 Z2833 127),Z7285,(R u127 Z2833 127),(R u127 Z2833 127)⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),Z4319,(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨Z1350,(R Z5170 u78 78),Z1350,Z1350⟩,⟨(R (R Z2176 u44 44) u46 46),Z6202,(R (R Z2176 u44 44) u46 46),(R (R Z2176 u44 44) u46 46)⟩,⟨(R u64 Z3065 64),(R Z7578 u92 92),(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3464,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z983 u81 81),Z4822,(R Z983 u81 81),(R Z983 u81 81)⟩,⟨Z1535,Z5321,Z1535,Z1535⟩,⟨(R u49 Z2526 49),Z6735,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z289,Z3652,Z289,Z289⟩,⟨(R u118 Z1131 118),Z4960,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z1745,Z5497,Z1745,Z1745⟩,⟨(R u118 (R u113 Z2708 113) 118),(R Z6996 u92 92),(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨Z463,(R Z3980 u78 78),Z463,Z463⟩,⟨Z1225,(R Z5098 u78 78),Z1225,Z1225⟩,⟨(R u118 Z1981 118),Z5768,(R u118 Z1981 118),(R u118 Z1981 118)⟩,⟨(R u113 Z2937 113),(R Z7425 u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R Z696 u46 46),(R Z4544 u93 93),(R Z696 u46 46),(R Z696 u46 46)⟩,⟨Z1371,Z5202,Z1371,Z1371⟩,⟨(R u107 Z2226 107),Z6350,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u127 (R u109 Z3134 109) 127),(R (R Z7633 u88 88) u92 92),(R u127 (R u109 Z3134 109) 127),(R u127 (R u109 Z3134 109) 127)⟩⟩⟩,⟨⟨⟨Z164,Z3519,Z164,Z164⟩,⟨Z1000,Z4874,Z1000,Z1000⟩,⟨(R Z1571 u78 78),Z5379,(R Z1571 u78 78),(R Z1571 u78 78)⟩,⟨(R u49 Z2579 49),Z6810,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z329,Z3707,Z329,Z329⟩,⟨Z1158,(R Z5002 u93 93),Z1158,Z1158⟩,⟨(R u43 Z1802 43),Z5549,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R u118 Z2772 118),(R Z7139 u40 40),(R u118 Z2772 118),(R u118 Z2772 118)⟩⟩,⟨⟨(R Z506 u78 78),(R Z4128 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨(R (R Z1305 u81 81) u93 93),(R Z5120 u78 78),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨Z2029,Z5869,Z2029,Z2029⟩,⟨Z2982,(R Z7477 u40 40),Z2982,Z2982⟩⟩,⟨⟨(R u48 (R u16 Z784 16) 48),Z4724,(R u48 (R u16 Z784 16) 48),(R u48 (R u16 Z784 16) 48)⟩,⟨Z1415,Z5229,Z1415,Z1415⟩,⟨(R u107 Z2278 107),Z6422,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u127 Z3252 127),(R Z7688 u92 92),(R u127 Z3252 127),(R u127 Z3252 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),(R (R u127 (R Z3262 u111 111) 127) u128 128),Z7697,(R u1 Z9 1)⟩,⟨(R u48 (R u16 Z792 16) 48),Z4741,(R u48 (R u16 Z792 16) 48),(R u48 (R u16 Z792 16) 48)⟩,⟨Z1421,(R Z5236 u93 93),Z1421,Z1421⟩,⟨(R u45 Z2309 45),Z6442,(R u45 Z2309 45),(R u45 Z2309 45)⟩⟩,⟨⟨Z176,Z3527,Z176,Z176⟩,⟨Z1005,Z4901,Z1005,Z1005⟩,⟨Z1583,Z5412,Z1583,Z1583⟩,⟨(R u49 Z2591 49),(R (R Z6823 u40 40) u88 88),(R u49 Z2591 49),(R u49 Z2591 49)⟩⟩,⟨⟨Z334,Z3715,Z334,Z334⟩,⟨Z1163,Z5012,Z1163,Z1163⟩,⟨(R u107 Z1828 107),Z5582,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u118 Z2777 118),Z7191,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4148 u78 78) u93 93),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1310,(R (R Z5127 u78 78) u93 93),Z1310,Z1310⟩,⟨(R Z2044 u111 111),Z5978,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2987,Z7492,Z2987,Z2987⟩⟩⟩,⟨⟨⟨Z35,Z3326,(R Z7782 u40 40),Z35⟩,⟨Z908,(R Z4766 u78 78),Z908,Z908⟩,⟨Z1468,(R Z5262 u93 93),Z1468,Z1468⟩,⟨(R u109 Z2363 109),Z6522,(R u109 Z2363 109),(R u109 Z2363 109)⟩⟩,⟨⟨Z194,Z3572,Z194,Z194⟩,⟨Z1057,Z4921,Z1057,Z1057⟩,⟨Z1625,Z5437,Z1625,Z1625⟩,⟨Z2650,Z6902,Z2650,Z2650⟩⟩,⟨⟨(R u16 Z358 16),Z3773,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R Z1195 u88 88),(R (R Z5062 u78 78) u93 93),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z1879,(R Z5653 u93 93),Z1879,Z1879⟩,⟨(R u127 Z2815 127),(R Z7238 u92 92),(R u127 Z2815 127),(R u127 Z2815 127)⟩⟩,⟨⟨(R u16 Z576 16),Z4216,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1326,(R Z5149 u78 78),Z1326,Z1326⟩,⟨(R Z2099 u112 112),(R Z6130 u92 92),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨(R u107 Z3028 107),Z7534,(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3415,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z957,Z4790,Z957,Z957⟩,⟨Z1523,Z5290,Z1523,Z1523⟩,⟨(R u113 Z2509 113),Z6618,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨Z262,Z3601,Z262,Z262⟩,⟨Z1100,Z4942,Z1100,Z1100⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),Z5465,(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨Z2672,Z6964,Z2672,Z2672⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),Z3849,(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1214,(R Z5084 u78 78),Z1214,Z1214⟩,⟨(R u109 Z1931 109),(R Z5747 u93 93),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R u64 Z2849 64),(R Z7405 u40 40),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u45 Z634 45),Z4356,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R Z1355 u92 92),(R Z5180 u78 78),(R Z1355 u92 92),(R Z1355 u92 92)⟩,⟨Z2201,Z6226,Z2201,Z2201⟩,⟨Z3092,(R Z7589 u92 92),Z3092,Z3092⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3491,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z989,Z4847,Z989,Z989⟩,⟨Z1541,Z5333,Z1541,Z1541⟩,⟨(R u113 Z2550 113),Z6751,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3671,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R Z1142 u88 88),Z4975,(R Z1142 u88 88),(R Z1142 u88 88)⟩,⟨Z1768,(R Z5510 u93 93),Z1768,Z1768⟩,⟨(R u113 Z2719 113),Z7006,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z477,Z4036,Z477,Z477⟩,⟨Z1266,(R (R Z5104 u78 78) u93 93),Z1266,Z1266⟩,⟨(R u118 Z1988 118),Z5777,(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨Z2962,Z7435,Z2962,Z2962⟩⟩,⟨⟨Z767,Z4576,Z767,Z767⟩,⟨Z1385,Z5209,Z1385,Z1385⟩,⟨(R u107 Z2233 107),Z6374,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z3158,(R (R (R Z7646 u40 40) u88 88) u92 92),Z3158,Z3158⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R u64 (R u48 Z3280 48) 64),Z7709,(R u1 Z18 1)⟩,⟨(R u48 (R u16 Z796 16) 48),(R Z4751 u78 78),(R u48 (R u16 Z796 16) 48),(R u48 (R u16 Z796 16) 48)⟩,⟨Z1425,Z5241,Z1425,Z1425⟩,⟨(R u109 Z2315 109),(R Z6458 u88 88),(R u109 Z2315 109),(R u109 Z2315 109)⟩⟩,⟨⟨Z181,Z3546,Z181,Z181⟩,⟨Z1009,(R Z4907 u78 78),Z1009,Z1009⟩,⟨(R Z1594 u63 63),Z5419,(R Z1594 u63 63),(R Z1594 u63 63)⟩,⟨(R u113 Z2605 113),(R (R Z6842 u40 40) u92 92),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z343,Z3721,Z343,Z343⟩,⟨Z1172,Z5017,Z1172,Z1172⟩,⟨Z1853,(R Z5598 u93 93),Z1853,Z1853⟩,⟨(R u118 Z2781 118),Z7200,(R u118 Z2781 118),(R u118 Z2781 118)⟩⟩,⟨⟨(R u43 Z532 43),(R Z4156 u78 78),(R u43 Z532 43),(R u43 Z532 43)⟩,⟨Z1314,(R Z5131 u78 78),Z1314,Z1314⟩,⟨Z2076,Z5994,Z2076,Z2076⟩,⟨Z2991,(R Z7503 u88 88),Z2991,Z2991⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3351,(R Z7818 u40 40),(R u1 Z39 1)⟩,⟨Z923,Z4771,Z923,Z923⟩,⟨Z1474,Z5268,Z1474,Z1474⟩,⟨(R u49 Z2492 49),(R Z6542 u92 92),(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨(R u65 Z221 65),Z3581,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1065,Z4925,Z1065,Z1065⟩,⟨(R u16 Z1631 16),(R Z5443 u93 93),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨Z2654,Z6933,Z2654,Z2654⟩⟩,⟨⟨Z365,Z3795,Z365,Z365⟩,⟨(R Z1199 u88 88),(R Z5067 u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z1884,Z5666,Z1884,Z1884⟩,⟨(R u127 Z2821 127),(R Z7248 u92 92),(R u127 Z2821 127),(R u127 Z2821 127)⟩⟩,⟨⟨(R Z589 u44 44),Z4240,(R Z589 u44 44),(R Z589 u44 44)⟩,⟨Z1333,(R Z5154 u78 78),Z1333,Z1333⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6174,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u127 (R u107 Z3037 107) 127),(R Z7567 u88 88),(R u127 (R u107 Z3037 107) 127),(R u127 (R u107 Z3037 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3451,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z967,Z4799,Z967,Z967⟩,⟨Z1527,Z5299,Z1527,Z1527⟩,⟨(R u113 Z2515 113),(R Z6662 u40 40),(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨Z269,Z3613,Z269,Z269⟩,⟨Z1107,Z4952,Z1107,Z1107⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5470,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2676,(R (R Z6972 u88 88) u92 92),Z2676,Z2676⟩⟩,⟨⟨(R u1 Z423 1),Z3861,(R u1 Z423 1),(R u1 Z423 1)⟩,⟨Z1218,(R Z5089 u78 78),Z1218,Z1218⟩,⟨(R (R (R Z1964 u40 40) u46 46) u54 54),Z5758,(R (R (R Z1964 u40 40) u46 46) u54 54),(R (R (R Z1964 u40 40) u46 46) u54 54)⟩,⟨Z2872,(R Z7413 u92 92),Z2872,Z2872⟩⟩,⟨⟨(R u16 Z673 16),Z4408,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1360,(R Z5190 u78 78),Z1360,Z1360⟩,⟨Z2205,(R Z6310 u92 92),Z2205,Z2205⟩,⟨(R Z3102 u92 92),Z7597,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩⟩,⟨⟨⟨Z139,Z3498,Z139,Z139⟩,⟨Z993,Z4859,Z993,Z993⟩,⟨Z1560,(R Z5341 u93 93),Z1560,Z1560⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z6796 u92 92),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z308,Z3677,Z308,Z308⟩,⟨Z1151,Z4985,Z1151,Z1151⟩,⟨Z1774,(R Z5539 u93 93),Z1774,Z1774⟩,⟨(R u118 Z2762 118),Z7086,(R u118 Z2762 118),(R u118 Z2762 118)⟩⟩,⟨⟨Z484,Z4068,Z484,Z484⟩,⟨Z1279,(R Z5111 u78 78),Z1279,Z1279⟩,⟨Z2012,Z5832,Z2012,Z2012⟩,⟨Z2971,(R (R Z7447 u40 40) u92 92),Z2971,Z2971⟩⟩,⟨⟨(R (R Z775 u80 80) u111 111),Z4584,(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1404,Z5215,Z1404,Z1404⟩,⟨(R u107 Z2240 107),Z6394,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u118 Z3193 118),(R Z7653 u88 88),(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R Z7739 u92 92),(R u65 Z23 65)⟩,⟨(R u49 (R u1 Z849 1) 49),(R Z4755 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1430,(R Z5247 u93 93),Z1430,Z1430⟩,⟨(R u109 Z2323 109),(R Z6494 u92 92),(R u109 Z2323 109),(R u109 Z2323 109)⟩⟩,⟨⟨Z186,Z3555,Z186,Z186⟩,⟨Z1031,(R Z4911 u78 78),Z1031,Z1031⟩,⟨Z1606,Z5427,Z1606,Z1606⟩,⟨(R u113 Z2616 113),Z6851,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z349,Z3737,Z349,Z349⟩,⟨Z1187,Z5043,Z1187,Z1187⟩,⟨(R (R Z1863 u40 40) u44 44),Z5610,(R (R Z1863 u40 40) u44 44),(R (R Z1863 u40 40) u44 44)⟩,⟨(R u118 Z2785 118),Z7216,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4180 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1318,(R Z5136 u78 78),Z1318,Z1318⟩,⟨Z2082,Z6018,Z2082,Z2082⟩,⟨Z2995,Z7513,Z2995,Z2995⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z930 u81 81),Z4778,(R Z930 u81 81),(R Z930 u81 81)⟩,⟨Z1488,Z5273,Z1488,Z1488⟩,⟨(R u49 Z2496 49),(R Z6562 u92 92),(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3587,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R (R Z1090 u81 81) u93 93),Z4933,(R (R Z1090 u81 81) u93 93),(R (R Z1090 u81 81) u93 93)⟩,⟨(R u64 (R u16 Z1641 16) 64),Z5448,(R u64 (R u16 Z1641 16) 64),(R u64 (R u16 Z1641 16) 64)⟩,⟨Z2662,Z6937,Z2662,Z2662⟩⟩,⟨⟨Z383,Z3823,Z383,Z383⟩,⟨Z1205,(R Z5073 u78 78),Z1205,Z1205⟩,⟨Z1888,Z5702,Z1888,Z1888⟩,⟨(R u127 Z2828 127),Z7258,(R u127 Z2828 127),(R u127 Z2828 127)⟩⟩,⟨⟨(R Z613 u80 80),Z4276,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1341,(R Z5166 u78 78),Z1341,Z1341⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6190,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u107 Z3045 107),(R (R Z7572 u40 40) u88 88),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3458,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z971,Z4809,Z971,Z971⟩,⟨Z1531,Z5308,Z1531,Z1531⟩,⟨Z2522,Z6702,Z2522,Z2522⟩⟩,⟨⟨Z277,Z3635,Z277,Z277⟩,⟨Z1126,Z4956,Z1126,Z1126⟩,⟨Z1731,Z5488,Z1731,Z1731⟩,⟨Z2680,(R Z6982 u92 92),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z446 65),Z3875,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1222,(R Z5093 u78 78),Z1222,Z1222⟩,⟨(R u118 Z1972 118),Z5764,(R u118 Z1972 118),(R u118 Z1972 118)⟩,⟨(R u49 Z2902 49),Z7421,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4516 u93 93),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1364,Z5196,Z1364,Z1364⟩,⟨(R u43 Z2222 43),Z6330,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u45 Z3115 45),Z7602,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨Z161,Z3505,Z161,Z161⟩,⟨Z997,Z4864,Z997,Z997⟩,⟨(R (R Z1568 u78 78) u93 93),Z5374,(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R u113 Z2558 113),(R Z6806 u88 88),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z320,Z3684,Z320,Z320⟩,⟨Z1155,Z4996,Z1155,Z1155⟩,⟨Z1781,Z5545,Z1781,Z1781⟩,⟨(R u118 Z2769 118),Z7119,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z499,Z4108,Z499,Z499⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z5116 u78 78) u93 93),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨(R (R Z2021 u40 40) u47 47),Z5857,(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨Z2976,(R Z7455 u40 40),Z2976,Z2976⟩⟩,⟨⟨(R u16 Z780 16),Z4688,(R u16 Z780 16),(R u16 Z780 16)⟩,⟨(R Z1410 u92 92),Z5220,(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u107 Z2272 107),(R Z6410 u92 92),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u118 Z3204 118),(R Z7658 u88 88),(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3321,Z7773,(R u65 Z28 65)⟩,⟨Z904,(R Z4759 u78 78),Z904,Z904⟩,⟨Z1434,Z5255,Z1434,Z1434⟩,⟨(R u109 Z2327 109),Z6502,(R u109 Z2327 109),(R u109 Z2327 109)⟩⟩,⟨⟨Z190,Z3563,Z190,Z190⟩,⟨(R (R Z1040 u88 88) u92 92),(R Z4915 u78 78),(R (R Z1040 u88 88) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨(R u127 Z1616 127),(R Z5432 u93 93),(R u127 Z1616 127),(R u127 Z1616 127)⟩,⟨Z2645,(R Z6869 u40 40),Z2645,Z2645⟩⟩,⟨⟨Z353,Z3763,Z353,Z353⟩,⟨Z1191,(R Z5058 u78 78),Z1191,Z1191⟩,⟨Z1873,Z5615,Z1873,Z1873⟩,⟨Z2797,(R Z7227 u88 88),Z2797,Z2797⟩⟩,⟨⟨(R u107 Z557 107),Z4200,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1322,(R (R Z5144 u78 78) u93 93),Z1322,Z1322⟩,⟨Z2091,Z6102,Z2091,Z2091⟩,⟨Z2999,(R Z7529 u92 92),Z2999,Z2999⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3380,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z934 u81 81),Z4784,(R Z934 u81 81),(R Z934 u81 81)⟩,⟨Z1519,Z5283,Z1519,Z1519⟩,⟨(R u49 Z2505 49),Z6590,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3594,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1095,Z4938,Z1095,Z1095⟩,⟨(R u64 (R u16 Z1645 16) 64),(R Z5458 u93 93),(R u64 (R u16 Z1645 16) 64),(R u64 (R u16 Z1645 16) 64)⟩,⟨Z2667,(R Z6959 u88 88),Z2667,Z2667⟩⟩,⟨⟨(R Z401 u80 80),Z3843,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1209,(R (R Z5077 u78 78) u93 93),Z1209,Z1209⟩,⟨(R u45 Z1904 45),(R Z5711 u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2836,Z7398,Z2836,Z2836⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4328 u93 93),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨Z1351,(R Z5172 u78 78),Z1351,Z1351⟩,⟨(R (R Z2177 u44 44) u46 46),Z6206,(R (R Z2177 u44 44) u46 46),(R (R Z2177 u44 44) u46 46)⟩,⟨Z3067,Z7579,Z3067,Z3067⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3465,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R Z984 u81 81),Z4823,(R Z984 u81 81),(R Z984 u81 81)⟩,⟨Z1536,Z5324,Z1536,Z1536⟩,⟨(R u49 Z2530 49),(R Z6736 u88 88),(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨(R Z294 u78 78),Z3653,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1138,Z4962,Z1138,Z1138⟩,⟨Z1746,Z5503,Z1746,Z1746⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z6999 u92 92),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨Z471,Z3984,Z471,Z471⟩,⟨Z1226,(R Z5099 u78 78),Z1226,Z1226⟩,⟨Z1982,Z5771,Z1982,Z1982⟩,⟨Z2942,(R (R Z7428 u40 40) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z724,Z4556,Z724,Z724⟩,⟨Z1375,Z5204,Z1375,Z1375⟩,⟨(R u107 Z2228 107),(R Z6354 u88 88),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u109 Z3137 109),(R Z7634 u88 88),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨Z166,Z3521,Z166,Z166⟩,⟨Z1001,Z4881,Z1001,Z1001⟩,⟨Z1572,Z5380,Z1572,Z1572⟩,⟨(R u49 Z2586 49),(R Z6812 u40 40),(R u49 Z2586 49),(R u49 Z2586 49)⟩⟩,⟨⟨Z330,Z3708,Z330,Z330⟩,⟨Z1159,(R Z5006 u93 93),Z1159,Z1159⟩,⟨(R u107 Z1815 107),Z5563,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u118 Z2773 118),Z7140,(R u118 Z2773 118),(R u118 Z2773 118)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4132 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R (R Z1306 u81 81) u93 93),(R Z5121 u78 78),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2032,Z5958,Z2032,Z2032⟩,⟨Z2983,Z7481,Z2983,Z2983⟩⟩,⟨⟨(R u48 (R u16 Z786 16) 48),(R Z4733 u78 78),(R u48 (R u16 Z786 16) 48),(R u48 (R u16 Z786 16) 48)⟩,⟨Z1416,Z5231,Z1416,Z1416⟩,⟨(R Z2294 u112 112),(R Z6425 u40 40),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u127 Z3255 127),(R Z7689 u92 92),(R u127 Z3255 127),(R u127 Z3255 127)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z12 1),(R u127 (R Z3263 u111 111) 127),(R Z7699 u40 40),(R u1 Z12 1)⟩,⟨(R u48 (R u16 Z793 16) 48),Z4745,(R u48 (R u16 Z793 16) 48),(R u48 (R u16 Z793 16) 48)⟩,⟨Z1422,Z5237,Z1422,Z1422⟩,⟨(R u45 Z2311 45),(R Z6450 u88 88),(R u45 Z2311 45),(R u45 Z2311 45)⟩⟩,⟨⟨Z178,Z3533,Z178,Z178⟩,⟨Z1006,(R Z4904 u78 78),Z1006,Z1006⟩,⟨Z1584,Z5413,Z1584,Z1584⟩,⟨(R u113 Z2602 113),(R Z6824 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z335,Z3716,Z335,Z335⟩,⟨Z1164,Z5013,Z1164,Z1164⟩,⟨Z1833,Z5584,Z1833,Z1833⟩,⟨(R u118 Z2778 118),(R Z7192 u92 92),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z512,(R Z4149 u78 78),Z512,Z512⟩,⟨Z1311,(R Z5128 u78 78),Z1311,Z1311⟩,⟨(R Z2046 u111 111),(R Z5982 u88 88),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨Z2988,(R Z7495 u40 40),Z2988,Z2988⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3328,(R Z7784 u40 40),(R u1 Z36 1)⟩,⟨Z920,Z4768,Z920,Z920⟩,⟨Z1471,(R Z5264 u93 93),Z1471,Z1471⟩,⟨(R (R Z2381 u78 78) u112 112),Z6526,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩⟩,⟨⟨(R u1 Z195 1),Z3574,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1062,Z4922,Z1062,Z1062⟩,⟨Z1626,Z5439,Z1626,Z1626⟩,⟨Z2651,Z6906,Z2651,Z2651⟩⟩,⟨⟨Z359,Z3774,Z359,Z359⟩,⟨(R Z1196 u88 88),(R Z5063 u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z1880,(R Z5660 u93 93),Z1880,Z1880⟩,⟨Z2817,Z7239,Z2817,Z2817⟩⟩,⟨⟨(R u16 Z577 16),Z4220,(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1327,(R Z5150 u78 78),Z1327,Z1327⟩,⟨(R Z2100 u112 112),Z6134,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u127 (R u107 Z3031 107) 127),Z7536,(R u127 (R u107 Z3031 107) 127),(R u127 (R u107 Z3031 107) 127)⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3417,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z958,Z4795,Z958,Z958⟩,⟨Z1524,Z5294,Z1524,Z1524⟩,⟨(R u113 Z2511 113),Z6622,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨Z263,Z3602,Z263,Z263⟩,⟨Z1101,Z4943,Z1101,Z1101⟩,⟨(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),Z5466,(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128)⟩,⟨Z2673,(R Z6965 u40 40),Z2673,Z2673⟩⟩,⟨⟨Z406,Z3854,Z406,Z406⟩,⟨Z1215,(R Z5085 u78 78),Z1215,Z1215⟩,⟨Z1939,Z5753,Z1939,Z1939⟩,⟨(R u64 Z2858 64),Z7406,(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u109 Z657 109),Z4360,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R Z1356 u92 92),(R Z5181 u78 78),(R Z1356 u92 92),(R Z1356 u92 92)⟩,⟨Z2202,Z6294,Z2202,Z2202⟩,⟨(R Z3099 u128 128),(R Z7590 u92 92),(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3493,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z990,(R Z4849 u93 93),Z990,Z990⟩,⟨Z1545,Z5336,Z1545,Z1545⟩,⟨(R u113 Z2551 113),(R Z6758 u40 40),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3672,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1148,Z4977,Z1148,Z1148⟩,⟨Z1771,Z5511,Z1771,Z1771⟩,⟨(R u113 Z2720 113),Z7007,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z478,(R Z4052 u78 78),Z478,Z478⟩,⟨Z1275,(R Z5105 u78 78),Z1275,Z1275⟩,⟨(R u118 Z1989 118),Z5783,(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2965,(R Z7438 u40 40),Z2965,Z2965⟩⟩,⟨⟨(R (R Z772 u80 80) u111 111),Z4577,(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1397,Z5210,Z1397,Z1397⟩,⟨(R u107 Z2234 107),(R Z6378 u40 40),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨Z3165,(R (R Z7647 u88 88) u92 92),Z3165,Z3165⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R u64 (R u48 Z3281 48) 64),(R (R Z7735 u40 40) u92 92),(R u65 Z19 65)⟩,⟨(R u48 (R u16 Z797 16) 48),(R Z4752 u78 78),(R u48 (R u16 Z797 16) 48),(R u48 (R u16 Z797 16) 48)⟩,⟨Z1427,Z5243,Z1427,Z1427⟩,⟨(R u109 Z2316 109),(R (R Z6470 u40 40) u88 88),(R u109 Z2316 109),(R u109 Z2316 109)⟩⟩,⟨⟨Z182,Z3547,Z182,Z182⟩,⟨Z1018,(R Z4908 u78 78),Z1018,Z1018⟩,⟨Z1603,(R Z5420 u93 93),Z1603,Z1603⟩,⟨(R u113 Z2612 113),(R Z6843 u92 92),(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z346,Z3722,Z346,Z346⟩,⟨Z1174,Z5018,Z1174,Z1174⟩,⟨(R (R Z1858 u40 40) u44 44),(R Z5606 u93 93),(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,⟨(R u118 Z2782 118),(R Z7203 u88 88),(R u118 Z2782 118),(R u118 Z2782 118)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4164 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1315,(R Z5132 u78 78),Z1315,Z1315⟩,⟨Z2078,Z5998,Z2078,Z2078⟩,⟨Z2992,(R (R Z7506 u40 40) u88 88),Z2992,Z2992⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3353,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z924,Z4772,Z924,Z924⟩,⟨Z1475,Z5269,Z1475,Z1475⟩,⟨(R u49 Z2493 49),(R (R Z6546 u40 40) u92 92),(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨(R u65 Z225 65),Z3582,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1067,(R Z4926 u93 93),Z1067,Z1067⟩,⟨Z1636,Z5444,Z1636,Z1636⟩,⟨Z2659,(R Z6934 u88 88),Z2659,Z2659⟩⟩,⟨⟨(R u16 Z367 16),Z3799,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1202,(R Z5069 u78 78),Z1202,Z1202⟩,⟨Z1885,Z5668,Z1885,Z1885⟩,⟨(R u127 Z2822 127),(R Z7250 u92 92),(R u127 Z2822 127),(R u127 Z2822 127)⟩⟩,⟨⟨Z593,Z4244,Z593,Z593⟩,⟨Z1338,(R Z5155 u78 78),Z1338,Z1338⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6178,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u107 Z3041 107),(R (R Z7568 u88 88) u92 92),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩⟩,⟨⟨⟨Z87,Z3452,Z87,Z87⟩,⟨Z968,Z4800,Z968,Z968⟩,⟨Z1528,Z5300,Z1528,Z1528⟩,⟨(R u113 Z2516 113),(R Z6666 u40 40),(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨Z270,Z3620,Z270,Z270⟩,⟨Z1109,Z4953,Z1109,Z1109⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5471,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2677,(R Z6973 u88 88),Z2677,Z2677⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1219,(R Z5090 u78 78),Z1219,Z1219⟩,⟨(R (R Z1965 u40 40) u46 46),Z5759,(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,⟨(R u118 Z2878 118),Z7414,(R u118 Z2878 118),(R u118 Z2878 118)⟩⟩,⟨⟨Z676,Z4432,Z676,Z676⟩,⟨Z1361,Z5193,Z1361,Z1361⟩,⟨Z2206,Z6314,Z2206,Z2206⟩,⟨(R (R Z3103 u92 92) u128 128),Z7598,(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩⟩,⟨⟨⟨Z141,Z3500,Z141,Z141⟩,⟨Z994,Z4860,Z994,Z994⟩,⟨Z1563,Z5342,Z1563,Z1563⟩,⟨(R u118 (R u113 Z2555 113) 118),Z6797,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z310,Z3680,Z310,Z310⟩,⟨Z1152,Z4988,Z1152,Z1152⟩,⟨Z1778,Z5542,Z1778,Z1778⟩,⟨(R u118 Z2763 118),(R Z7095 u88 88),(R u118 Z2763 118),(R u118 Z2763 118)⟩⟩,⟨⟨Z485,Z4076,Z485,Z485⟩,⟨Z1284,(R Z5112 u78 78),Z1284,Z1284⟩,⟨(R (R Z2017 u40 40) u47 47),Z5835,(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨Z2972,(R Z7448 u92 92),Z2972,Z2972⟩⟩,⟨⟨(R Z776 u111 111),Z4608,(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R Z1407 u92 92),Z5216,(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R (R u107 Z2241 107) u111 111),(R Z6402 u88 88),(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,⟨(R u118 Z3201 118),(R (R Z7654 u40 40) u88 88),(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R (R Z7748 u40 40) u92 92),(R u65 Z24 65)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4756 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1431,Z5250,Z1431,Z1431⟩,⟨(R u109 Z2324 109),Z6497,(R u109 Z2324 109),(R u109 Z2324 109)⟩⟩,⟨⟨Z187,Z3557,Z187,Z187⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4912 u78 78),(R (R Z1036 u88 88) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨(R u127 Z1607 127),Z5428,(R u127 Z1607 127),(R u127 Z1607 127)⟩,⟨(R u113 Z2617 113),Z6853,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z350,Z3739,Z350,Z350⟩,⟨Z1188,Z5044,Z1188,Z1188⟩,⟨Z1866,Z5611,Z1866,Z1866⟩,⟨(R u118 Z2786 118),(R Z7217 u92 92),(R u118 Z2786 118),(R u118 Z2786 118)⟩⟩,⟨⟨(R u107 Z551 107),(R Z4184 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1319,(R (R Z5138 u78 78) u93 93),Z1319,Z1319⟩,⟨Z2085,Z6022,Z2085,Z2085⟩,⟨Z2996,(R Z7522 u92 92),Z2996,Z2996⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z931 u81 81),Z4780,(R Z931 u81 81),(R Z931 u81 81)⟩,⟨Z1489,Z5274,Z1489,Z1489⟩,⟨(R u49 Z2497 49),Z6574,(R u49 Z2497 49),(R u49 Z2497 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3589,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R Z1091 u81 81),Z4934,(R Z1091 u81 81),(R Z1091 u81 81)⟩,⟨(R u16 Z1642 16),Z5450,(R u16 Z1642 16),(R u16 Z1642 16)⟩,⟨Z2663,Z6941,Z2663,Z2663⟩⟩,⟨⟨Z386,Z3825,Z386,Z386⟩,⟨Z1206,(R Z5074 u78 78),Z1206,Z1206⟩,⟨Z1889,(R Z5708 u93 93),Z1889,Z1889⟩,⟨(R u127 Z2830 127),Z7263,(R u127 Z2830 127),(R u127 Z2830 127)⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),Z4300,(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨Z1342,(R Z5168 u78 78),Z1342,Z1342⟩,⟨Z2155,(R Z6194 u92 92),Z2155,Z2155⟩,⟨Z3052,(R Z7573 u88 88),Z3052,Z3052⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3462,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z981,Z4813,Z981,Z981⟩,⟨Z1532,Z5310,Z1532,Z1532⟩,⟨(R u49 Z2524 49),Z6722,(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z285,Z3637,Z285,Z285⟩,⟨(R u118 Z1128 118),Z4957,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z1742,Z5495,Z1742,Z1742⟩,⟨Z2681,Z6990,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z449 65),Z3878,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1223,(R Z5095 u78 78),Z1223,Z1223⟩,⟨(R u118 Z1975 118),Z5765,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R u113 Z2928 113),(R Z7423 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4532 u93 93),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1365,(R Z5197 u93 93),Z1365,Z1365⟩,⟨(R u43 Z2224 43),Z6338,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u45 Z3124 45),Z7603,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨Z162,Z3506,Z162,Z162⟩,⟨Z998,Z4865,Z998,Z998⟩,⟨(R (R Z1569 u78 78) u93 93),Z5376,(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨Z2575,(R Z6808 u92 92),Z2575,Z2575⟩⟩,⟨⟨Z321,Z3686,Z321,Z321⟩,⟨Z1156,Z4999,Z1156,Z1156⟩,⟨Z1782,Z5547,Z1782,Z1782⟩,⟨(R u118 Z2770 118),(R Z7128 u92 92),(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨Z500,Z4116,Z500,Z500⟩,⟨(R (R Z1302 u81 81) u93 93),(R Z5117 u78 78),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨Z2025,Z5858,Z2025,Z2025⟩,⟨Z2978,Z7456,Z2978,Z2978⟩⟩,⟨⟨(R u48 (R u16 Z781 16) 48),Z4712,(R u48 (R u16 Z781 16) 48),(R u48 (R u16 Z781 16) 48)⟩,⟨(R Z1411 u92 92),Z5222,(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u107 Z2276 107),Z6414,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R Z3207 u128 128),(R (R Z7673 u40 40) u88 88),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3322,(R Z7776 u40 40),(R u65 Z30 65)⟩,⟨Z905,(R Z4762 u78 78),Z905,Z905⟩,⟨Z1435,Z5256,Z1435,Z1435⟩,⟨(R (R u109 Z2328 109) u111 111),Z6506,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩⟩,⟨⟨Z191,Z3564,Z191,Z191⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4917 u78 78),(R (R Z1041 u88 88) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨(R u127 Z1617 127),Z5433,(R u127 Z1617 127),(R u127 Z1617 127)⟩,⟨Z2646,(R Z6871 u40 40),Z2646,Z2646⟩⟩,⟨⟨Z354,Z3765,Z354,Z354⟩,⟨Z1192,(R Z5059 u78 78),Z1192,Z1192⟩,⟨Z1875,Z5639,Z1875,Z1875⟩,⟨Z2806,(R (R Z7228 u88 88) u92 92),Z2806,Z2806⟩⟩,⟨⟨(R u107 Z558 107),Z4204,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1323,(R (R Z5145 u78 78) u93 93),Z1323,Z1323⟩,⟨Z2094,Z6110,Z2094,Z2094⟩,⟨(R u43 Z3009 43),Z7531,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3382,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z936,Z4785,Z936,Z936⟩,⟨Z1520,Z5286,Z1520,Z1520⟩,⟨(R u113 Z2506 113),Z6594,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z244,Z3595,Z244,Z244⟩,⟨Z1096,Z4939,Z1096,Z1096⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),(R Z5460 u93 93),(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨Z2668,Z6960,Z2668,Z2668⟩⟩,⟨⟨(R Z402 u88 88),Z3845,(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1210,(R Z5078 u78 78),Z1210,Z1210⟩,⟨(R u45 Z1905 45),(R Z5713 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2840,(R Z7399 u88 88),Z2840,Z2840⟩⟩,⟨⟨Z618,Z4332,Z618,Z618⟩,⟨Z1352,(R Z5175 u78 78),Z1352,Z1352⟩,⟨(R (R Z2178 u44 44) u46 46),(R Z6210 u40 40),(R (R Z2178 u44 44) u46 46),(R (R Z2178 u44 44) u46 46)⟩,⟨(R u64 Z3070 64),(R Z7582 u40 40),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3467,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R Z985 u81 81),Z4824,(R Z985 u81 81),(R Z985 u81 81)⟩,⟨Z1538,Z5328,Z1538,Z1538⟩,⟨(R u49 Z2531 49),Z6739,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨(R Z295 u78 78),Z3654,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u118 Z1139 118),Z4963,(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨Z1754,Z5504,Z1754,Z1754⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7002,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨Z472,Z3996,Z472,Z472⟩,⟨Z1227,(R Z5100 u78 78),Z1227,Z1227⟩,⟨(R u118 Z1983 118),Z5772,(R u118 Z1983 118),(R u118 Z1983 118)⟩,⟨Z2946,(R Z7429 u88 88),Z2946,Z2946⟩⟩,⟨⟨(R u16 Z729 16),Z4560,(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1381,Z5205,Z1381,Z1381⟩,⟨(R u107 Z2229 107),Z6358,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u109 Z3139 109),(R Z7640 u88 88),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨Z167,Z3522,Z167,Z167⟩,⟨Z1002,Z4892,Z1002,Z1002⟩,⟨Z1573,Z5388,Z1573,Z1573⟩,⟨(R u49 Z2587 49),(R (R Z6819 u88 88) u92 92),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z331,Z3710,Z331,Z331⟩,⟨Z1160,(R Z5008 u93 93),Z1160,Z1160⟩,⟨(R u107 Z1818 107),Z5573,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u118 Z2774 118),Z7142,(R u118 Z2774 118),(R u118 Z2774 118)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4136 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1307,(R Z5123 u78 78),Z1307,Z1307⟩,⟨Z2038,Z5962,Z2038,Z2038⟩,⟨Z2984,(R Z7489 u88 88),Z2984,Z2984⟩⟩,⟨⟨(R u48 (R u16 Z787 16) 48),Z4734,(R u48 (R u16 Z787 16) 48),(R u48 (R u16 Z787 16) 48)⟩,⟨Z1417,Z5232,Z1417,Z1417⟩,⟨(R u45 Z2306 45),(R Z6426 u40 40),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R Z7691 u40 40) u92 92),(R (R u127 (R Z3258 u111 111) 127) u128 128),(R (R u127 (R Z3258 u111 111) 127) u128 128)⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p33306 ok33306)
