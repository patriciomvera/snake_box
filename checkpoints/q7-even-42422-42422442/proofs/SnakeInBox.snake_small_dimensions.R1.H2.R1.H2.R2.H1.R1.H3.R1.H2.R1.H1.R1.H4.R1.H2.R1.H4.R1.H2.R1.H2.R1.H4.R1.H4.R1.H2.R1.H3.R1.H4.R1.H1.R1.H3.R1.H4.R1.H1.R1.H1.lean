import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1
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
private def s39267 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 828743699054886924) (lf 57349)) (node (lf 15637749927) (lf 107214597963828) (lf 9445777898717966041138) (lf 15637749927)) (node (lf 117111478853765) (lf 819738703387082776) (lf 117111478853765) (lf 117111478853765)) (node (lf 7852564517) (lf 918844280247222336) (lf 7852564517) (lf 7852564517))) (node (node (lf 92919001325703) (lf 3178821) (lf 6936714440123032567822) (lf 92919001325703)) (node (lf 16040583311) (lf 927851485340483656) (lf 9445795923012080205892) (lf 16040583311)) (node (lf 42336231399437) (lf 86869740519454) (lf 42336231399437) (lf 42336231399437)) (node (lf 68727060930605) (lf 116007603634184) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 7748434236364146507923) (lf 3482023) (lf 8781397866791225835556) (lf 7748434236364146507923)) (node (lf 105015777091763) (lf 927828394321231902) (lf 105015777091763) (lf 105015777091763)) (node (lf 1745107) (lf 7527172394363048755240) (lf 1745107) (lf 1745107)) (node (lf 17248952553) (lf 1004406082405629994) (lf 17248952553) (lf 17248952553))) (node (node (lf 1302559) (lf 107212584779800) (lf 8707691956389057855526) (lf 1302559)) (node (lf 35738222026797) (lf 1080976070419546188) (lf 35738222026797) (lf 35738222026797)) (node (lf 2056413) (lf 113254932676660) (lf 2056413) (lf 2056413)) (node (lf 17114816755) (lf 846751500762972168) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1335431) (lf 3227941) (lf 1098968476816801804) (lf 1335431)) (node (lf 10994736881380184383522) (lf 13087244340) (lf 9445615772429915291704) (lf 10994736881380184383522)) (node (lf 13893165191) (lf 7822320290746845429784) (lf 13893165191) (lf 13893165191)) (node (lf 7449927719) (lf 113258019799104) (lf 7449927719) (lf 7449927719))) (node (node (lf 1006739467) (lf 3457359) (lf 9445669792535699652622) (lf 1006739467)) (node (lf 92484965266054652776169490) (lf 1080976073842098252) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 1062970472097464516) (lf 8855274911780210950174) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 1067481769849749676) (lf 116009482878988) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 3691241495) (lf 3539325) (lf 7674647265562168016932) (lf 3691241495)) (node (lf 9076653869361651826838) (lf 837764098355052588) (lf 9076653869361651826838) (lf 9076653869361651826838)) (node (lf 9003002018649834406036) (lf 94564442865708) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 68727329300565) (lf 1044951123972915250) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 319523) (lf 878296495940796446) (lf 8707664936990316838954) (lf 319523)) (node (lf 35738356244511) (lf 6346391613663047041048) (lf 35738356244511) (lf 35738356244511)) (node (lf 6241820749) (lf 8322285620) (lf 6241820749) (lf 6241820749)) (node (lf 2089087) (lf 8707601867903835865096) (lf 2089087) (lf 2089087)))) (node (node (node (lf 2483200005) (lf 3391789) (lf 846774590507466764) (lf 2483200005)) (node (lf 59926403964941) (lf 102265520652346) (lf 7674728343549600366652) (lf 59926403964941)) (node (lf 114912455614661) (lf 83571205996568) (lf 114912455614661) (lf 114912455614661)) (node (lf 16175145191) (lf 927851480844189768) (lf 16175145191) (lf 16175145191))) (node (node (lf 1216014781350232070) (lf 3408225) (lf 6936777493816350752788) (lf 1216014781350232070)) (node (lf 31339638579221) (lf 131954482479200) (lf 31339638579221) (lf 31339638579221)) (node (lf 8781650092566125297806) (lf 900806795214782494) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773485263) (lf 1004406080526581774) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 84628054252196339615170568) (lf 13087408180) (lf 8560136017098110894116) (lf 84628054252196339615170568)) (node (lf 12416639129) (lf 837769595913191478) (lf 12416639129) (lf 12416639129)) (node (lf 1728711) (lf 94566322012204) (lf 1728711) (lf 1728711)) (node (lf 17114783987) (lf 1153044112502423608) (lf 17114783987) (lf 17114783987))) (node (node (lf 88255274414894044026257412) (lf 107212987695134) (lf 8707718980185845383210) (lf 88255274414894044026257412)) (node (lf 12819292319) (lf 7527028270378879615000) (lf 12819292319) (lf 12819292319)) (node (lf 843877) (lf 8855337975369133785142) (lf 843877) (lf 843877)) (node (lf 9408965512754617893054) (lf 7674674271766769500168) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 13355786375) (lf 3277113) (lf 1071960072789655564) (lf 13355786375)) (node (lf 1062952877763674276) (lf 112163272884288) (lf 9445804925813288452156) (lf 1062952877763674276)) (node (lf 7969930299079227113608) (lf 7527046288075924013086) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 7449960491) (lf 1144026463994642508) (lf 7449960491) (lf 7449960491))) (node (node (lf 10671480967) (lf 3342697) (lf 9445579723841686962196) (lf 10671480967)) (node (lf 64325524299797) (lf 900803498022076440) (lf 64325524299797) (lf 64325524299797)) (node (lf 132505178595533) (lf 1080950780309930014) (lf 132505178595533) (lf 132505178595533)) (node (lf 111225898279995991999184976) (lf 1004406082002976804) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 1269907) (lf 10939924604) (lf 8781695104366632828964) (lf 1269907)) (node (lf 103916399648939) (lf 109960827043904) (lf 103916399648939) (lf 103916399648939)) (node (lf 5973286937) (lf 94566322274348) (lf 5973286937) (lf 5973286937)) (node (lf 16443449529) (lf 1044951125986181200) (lf 16443449529) (lf 16443449529))) (node (node (lf 1384489) (lf 837764099630121004) (lf 9445561725935851864114) (lf 1384489)) (node (lf 565315) (lf 837753097467363352) (lf 565315) (lf 565315)) (node (lf 1990891) (lf 102261024358458) (lf 1990891) (lf 1990891)) (node (lf 3195139) (lf 8707800026287440527368) (lf 3195139) (lf 3195139))))) (node (node (node (node (lf 90119) (lf 3244303) (lf 1153002877057400844) (lf 90119)) (node (lf 11342749833) (lf 13086752820) (lf 7010609525898806263864) (lf 11342749833)) (node (lf 7822338331541218279556) (lf 837753100017549336) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 15638241477) (lf 1080973869248479296) (lf 15638241477) (lf 15638241477))) (node (node (lf 110511187370117) (lf 3293509) (lf 6936723447322287325198) (lf 110511187370117)) (node (lf 1974445) (lf 109964249792584) (lf 9445777915210640457808) (lf 1974445)) (node (lf 59928551661581) (lf 7379517371482252951582) (lf 59928551661581) (lf 59928551661581)) (node (lf 110016382146554406048989228) (lf 950357387037261832) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 10182836929063844724740) (lf 3228021) (lf 6936741473815424745508) (lf 10182836929063844724740)) (node (lf 105015777091751) (lf 86871083286558) (lf 105015777091751) (lf 105015777091751)) (node (lf 1744981) (lf 900812292772921384) (lf 1744981) (lf 1744981)) (node (lf 1990771) (lf 1044951123436044330) (lf 1990771) (lf 1990771))) (node (node (lf 105014031999119) (lf 954852741401444376) (lf 7674692302657953431590) (lf 105014031999119)) (node (lf 68723570860077) (lf 113259362353230) (lf 68723570860077) (lf 68723570860077)) (node (lf 1826971) (lf 8322023476) (lf 1826971) (lf 1826971)) (node (lf 16846250171) (lf 1152996279987568648) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 1597579) (lf 3162407) (lf 1153012772662198284) (lf 1597579)) (node (lf 12550774955) (lf 100066497396790) (lf 8707908139066776682552) (lf 12550774955)) (node (lf 57729259987013) (lf 9371846792941266337816) (lf 57729259987013) (lf 57729259987013)) (node (lf 15638257831) (lf 1144030862041055296) (lf 15638257831) (lf 15638257831))) (node (node (lf 11476885643) (lf 3391829) (lf 6789140490831622602772) (lf 11476885643)) (node (lf 92487031319406406267060242) (lf 113262784675918) (lf 92487031319406406267060242) (lf 92487031319406406267060242)) (node (lf 43435743043599) (lf 918821190502973470) (lf 43435743043599) (lf 43435743043599)) (node (lf 69826438324303) (lf 116010825220108) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 12282175639) (lf 3441023) (lf 9002812838871671652388) (lf 12282175639)) (node (lf 31339772813353) (lf 94567664681004) (lf 31339772813353) (lf 31339772813353)) (node (lf 974937) (lf 819749696624312364) (lf 974937) (lf 974937)) (node (lf 13724904574675183108148) (lf 1153037515030003762) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1368227) (lf 878301993499017246) (lf 7231952432688632627242) (lf 1368227)) (node (lf 69823350956063) (lf 711652308303462424) (lf 69823350956063) (lf 69823350956063)) (node (lf 1810645) (lf 7379535399074901999670) (lf 1810645) (lf 1810645)) (node (lf 115457138711704186097745982) (lf 6936723444023752441864) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 11074084997) (lf 3227955) (lf 846777889042399244) (lf 11074084997)) (node (lf 59927477723149) (lf 927843788759089210) (lf 8560226102284798001212) (lf 59927477723149)) (node (lf 114912455614601) (lf 6346436652957855711262) (lf 114912455614601) (lf 114912455614601)) (node (lf 16175145189) (lf 109959485063240) (lf 16175145189) (lf 16175145189))) (node (node (lf 87420906365067) (lf 3514795) (lf 9002812830075578630164) (lf 87420906365067)) (node (lf 64325524299827) (lf 139648916504672) (lf 64325524299827) (lf 64325524299827)) (node (lf 44535523156041) (lf 8855355976573503766558) (lf 44535523156041) (lf 44535523156041)) (node (lf 17114718415) (lf 950360686377500692) (lf 17114718415) (lf 17114718415))) (node (node (lf 101715094446217) (lf 102264245608506) (lf 9445579732637779984420) (lf 101715094446217)) (node (lf 34638710399027) (lf 927841588460765238) (lf 34638710399027) (lf 34638710399027)) (node (lf 2023647) (lf 7822320301741961707564) (lf 2023647) (lf 2023647)) (node (lf 16577781943) (lf 1098994320172548156) (lf 16577781943) (lf 16577781943))) (node (node (lf 1026913085091496068) (lf 107212987924510) (lf 9445777894319919530026) (lf 1026913085091496068)) (node (lf 1144019321196298398) (lf 774702702281457688) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 942183) (lf 927841585239539766) (lf 942183) (lf 942183)) (node (lf 70927023841345) (lf 7231970428395444469768) (lf 70927023841345) (lf 70927023841345)))) (node (node (node (lf 13356032135) (lf 3522875) (lf 1153029265336860684) (lf 13356032135)) (node (lf 1958059) (lf 116561319460928) (lf 8707800055974254477374) (lf 1958059)) (node (lf 8560262142083443753096) (lf 8855211861385427648542) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 15906726059) (lf 1080977167783559246) (lf 15906726059) (lf 15906726059))) (node (node (lf 9731956873) (lf 3309933) (lf 9002947938064399990804) (lf 9731956873)) (node (lf 93091568025198314593337364) (lf 83572548173848) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 132505178595473) (lf 774711501327269928) (lf 132505178595473) (lf 132505178595473)) (node (lf 13577380161132188991568) (lf 1062965521542905892) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 10671579275) (lf 139651064135806) (lf 9445795905419894161444) (lf 10671579275)) (node (lf 138001394393259) (lf 9664462912) (lf 138001394393259) (lf 138001394393259)) (node (lf 1777865) (lf 837769590141796404) (lf 1777865) (lf 1777865)) (node (lf 15638143161) (lf 1153044114113036368) (lf 15638143161) (lf 15638143161))) (node (node (lf 31338833174537) (lf 900827139401121836) (lf 8781496953679609561138) (lf 31338833174537)) (node (lf 1630403) (lf 927825091356950552) (lf 1630403) (lf 1630403)) (node (lf 1990819) (lf 900822186498523194) (lf 1990819) (lf 1990819)) (node (lf 3285391) (lf 8781695088973470040072) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3195157) (lf 828752495148040204) (lf 77978150488493595035746308)) (node (lf 128104447385737) (lf 113262784528436) (lf 8707709980683172020280) (lf 128104447385737)) (node (lf 1630279) (lf 927825091357048856) (lf 1630279) (lf 1630279)) (node (lf 15906676901) (lf 954875276826345536) (lf 15906676901) (lf 15906676901))) (node (node (lf 110512261177481) (lf 3424585) (lf 6936804512115580141582) (lf 110512261177481)) (node (lf 11611218065) (lf 109964250021960) (lf 9445831958406169002064) (lf 11611218065)) (node (lf 130305886871749) (lf 819742001921966110) (lf 130305886871749) (lf 130305886871749)) (node (lf 130307900154029) (lf 950373879711924232) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 10268876933) (lf 3187075) (lf 8707628904894762926116) (lf 10268876933)) (node (lf 105015642841255) (lf 900812294115098664) (lf 105015642841255) (lf 105015642841255)) (node (lf 102762974726248130400632852) (lf 92367299018792) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 16443662515) (lf 1153037514493132842) (lf 16443662515) (lf 16443662515))) (node (node (lf 999903581552427150) (lf 1080971123154092056) (lf 9445579733737291612198) (lf 999903581552427150)) (node (lf 68723570810925) (lf 1144030863249358932) (lf 68723570810925) (lf 68723570810925)) (node (lf 2056395) (lf 109957605818420) (lf 2056395) (lf 2056395)) (node (lf 70926889492541) (lf 8707529810309797806088) (lf 70926889492541) (lf 70926889492541)))) (node (node (node (lf 1089541) (lf 3309863) (lf 855777391849848844) (lf 1089541)) (node (lf 15772115115) (lf 100066497658934) (lf 9445795916415010439224) (lf 15772115115)) (node (lf 48933166948361) (lf 8855355973274968883224) (lf 48933166948361) (lf 48933166948361)) (node (lf 1908841) (lf 131949717749824) (lf 1908841) (lf 1908841))) (node (node (lf 1207006482449645572) (lf 3539285) (lf 7674584206371291693076) (lf 1207006482449645572)) (node (lf 133603213598867) (lf 116554675683395) (lf 133603213598867) (lf 133603213598867)) (node (lf 100949364644900102929432590) (lf 1080950779504230430) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 13503584177088541540430) (lf 116012436029452) (lf 13503584177088541540430) (lf 13503584177088541540430))) (node (node (lf 12282224791) (lf 10939531331) (lf 7231952429390097743908) (lf 12282224791)) (node (lf 31339772715033) (lf 9664200756) (lf 31339772715033) (lf 31339772715033)) (node (lf 581655) (lf 837764095133827116) (lf 581655) (lf 581655)) (node (lf 134706416615636) (lf 950367285863284792) (lf 134706416615636) (lf 134706416615636))) (node (node (lf 29140078370853) (lf 107212987432990) (lf 9445561721537805353002) (lf 29140078370853)) (node (lf 69823216672799) (lf 711652310450946072) (lf 69823216672799) (lf 69823216672799)) (node (lf 1040479) (lf 900819985864589366) (lf 1040479) (lf 1040479)) (node (lf 141304358953199) (lf 6789167505832317108232) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221798021) (lf 3424565) (lf 1071957873766367244) (lf 13221798021)) (node (lf 12684992683) (lf 107214866743354) (lf 9445669817824467091516) (lf 12684992683)) (node (lf 128107668906181) (lf 756691605259616286) (lf 128107668906181) (lf 128107668906181)) (node (lf 16175145161) (lf 7822347340931912024140) (lf 16175145161) (lf 16175145161))) (node (node (lf 9731956871) (lf 3228003) (lf 7674674278363839266836) (lf 9731956871)) (node (lf 33538930286629) (lf 139648916504700) (lf 33538930286629) (lf 33538930286629)) (node (lf 62127843434569) (lf 8855364983772758523934) (lf 62127843434569) (lf 62127843434569)) (node (lf 70926084202605) (lf 1153044110086504468) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 972861642219094152) (lf 13087408192) (lf 9002866882067200196644) (lf 972861642219094152)) (node (lf 94902964506261946789871642) (lf 100065222819894) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 2023575) (lf 7600977387255553949740) (lf 2023575) (lf 2023575)) (node (lf 17249001705) (lf 1062965523287736382) (lf 17249001705) (lf 17249001705))) (node (node (lf 10847144912192706764834) (lf 92369916002344) (lf 9445804915917683802154) (lf 10847144912192706764834)) (node (lf 4362592313) (lf 7379472332187444281368) (lf 4362592313) (lf 4362592313)) (node (lf 1925349) (lf 100063880413238) (lf 1925349) (lf 1925349)) (node (lf 70926889525345) (lf 9002857859474782650376) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 9740061028098481635332) (lf 3244351) (lf 1153049056546455564) (lf 9740061028098481635332)) (node (lf 1564815) (lf 131948912074816) (lf 9003056047545201262654) (lf 1564815)) (node (lf 13893214411) (lf 837756396002246686) (lf 13893214411) (lf 13893214411)) (node (lf 16846250155) (lf 116556554829908) (lf 16846250155) (lf 16846250155))) (node (node (lf 114358941237384) (lf 3244399) (lf 9445795896623801139220) (lf 114358941237384)) (node (lf 31339772796967) (lf 756691608480841758) (lf 31339772796967) (lf 31339772796967)) (node (lf 132505178546321) (lf 819747495453573160) (lf 132505178546321) (lf 132505178546321)) (node (lf 16175194345) (lf 1153044111160246308) (lf 16175194345) (lf 16175194345))) (node (node (lf 12684845205) (lf 878296495538143256) (lf 6936741474914936373286) (lf 12684845205)) (node (lf 7010609527555859234970) (lf 918844284810657864) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 1007709) (lf 1080963973643681844) (lf 1007709) (lf 1007709)) (node (lf 1108019664322756792) (lf 1099008065611399276) (lf 1108019664322756792) (lf 1108019664322756792))) (node (node (lf 57728185999397) (lf 94568939520044) (lf 8560145031993947045938) (lf 57728185999397)) (node (lf 97926090784102505085681668) (lf 83571205636120) (lf 97926090784102505085681668) (lf 97926090784102505085681668)) (node (lf 7315726437) (lf 918836585008037946) (lf 7315726437) (lf 7315726437)) (node (lf 3178761) (lf 9445831918823750402056) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1335429) (lf 3424537) (lf 936838887815544844) (lf 1335429)) (node (lf 128105521160329) (lf 10939531316) (lf 8707718987882426777656) (lf 128105521160329)) (node (lf 13893181639) (lf 83571205734424) (lf 13893181639) (lf 13893181639)) (node (lf 9003074085041038983332) (lf 1144026463994478656) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 7379454313395251101828) (lf 3391821) (lf 8560136005003482988558) (lf 7379454313395251101828)) (node (lf 131952939434128) (lf 954875282128011340) (lf 9445831973799331790956) (lf 131952939434128)) (node (lf 8707854109071898132676) (lf 7527109338470707314718) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 1080994218402152652) (lf 1062965519663857672) (lf 1080994218402152652) (lf 1080994218402152652))) (node (node (lf 954846693886673028) (lf 3416479) (lf 6789203550022498926628) (lf 954846693886673028)) (node (lf 7010591510958326464662) (lf 1080956279210246184) (lf 7010591510958326464662) (lf 7010591510958326464662)) (node (lf 121510330671253) (lf 819749693805723692) (lf 121510330671253) (lf 121510330671253)) (node (lf 2007157) (lf 950362887414054962) (lf 2007157) (lf 2007157))) (node (node (lf 6510092319) (lf 1144021517937393688) (lf 8781695105466144456742) (lf 6510092319)) (node (lf 12685107373) (lf 131951060025456) (lf 12685107373) (lf 12685107373)) (node (lf 1810525) (lf 113256140750900) (lf 1810525) (lf 1810525)) (node (lf 114852675792889672658288700) (lf 6936714436824497684488) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 4630585349) (lf 3244331) (lf 1071950177184858124) (lf 4630585349)) (node (lf 24741897609229) (lf 100066497888310) (lf 8560145037491505184828) (lf 24741897609229)) (node (lf 99135164195684672269221896) (lf 954846690329395224) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 108807456308923179341512744) (lf 7822338331533634011208) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 1207006484530044932) (lf 3391835) (lf 6936741465019331723284) (lf 1207006484530044932)) (node (lf 1089973376418857106) (lf 116561319788628) (lf 1089973376418857106) (lf 1089973376418857106)) (node (lf 131405666967695) (lf 7600959365160463040542) (lf 131405666967695) (lf 131405666967695)) (node (lf 132507192058063) (lf 140751649374220) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 1677893641) (lf 89620802043934) (lf 9445561718239270469668) (lf 1677893641)) (node (lf 35737953443865) (lf 116557896908852) (lf 35737953443865) (lf 35737953443865)) (node (lf 1827033) (lf 927836086473326636) (lf 1827033) (lf 1827033)) (node (lf 2023667) (lf 1071979319209607224) (lf 2023667) (lf 2023667))) (node (node (lf 88253503491431971867082756) (lf 927848736225869854) (lf 8560136020396645777450) (lf 88253503491431971867082756)) (node (lf 140200551866551) (lf 756688303771942936) (lf 140200551866551) (lf 140200551866551)) (node (lf 1826975) (lf 100063880151094) (lf 1826975) (lf 1826975)) (node (lf 9445881521099734106334) (lf 7674647250169005228040) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617368583) (lf 3408183) (lf 882808885621522444) (lf 2617368583)) (node (lf 12684992677) (lf 1144021520219095098) (lf 9445777904215524180028) (lf 12684992677)) (node (lf 119311039013001) (lf 6715389548831227346974) (lf 119311039013001) (lf 119311039013001)) (node (lf 1925227) (lf 954875279510765644) (lf 1925227) (lf 1925227))) (node (node (lf 13892722831) (lf 3211625) (lf 7231970434992514236436) (lf 13892722831)) (node (lf 64325255864357) (lf 83572547813400) (lf 64325255864357) (lf 64325255864357)) (node (lf 62128917192781) (lf 954849990743326750) (lf 62128917192781) (lf 62128917192781)) (node (lf 70926084202577) (lf 1004400584444756004) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 972878684850651272) (lf 113262785069134) (lf 8707800041680603316260) (lf 972878684850651272)) (node (lf 105016045559987) (lf 954865385248292922) (lf 105016045559987) (lf 105016045559987)) (node (lf 5973385289) (lf 7822347323339725979692) (lf 5973385289) (lf 5973385289)) (node (lf 17248985305) (lf 1044951125180874820) (lf 17248985305) (lf 17248985305))) (node (node (lf 12282306727) (lf 92369916493864) (lf 7231952437086679138354) (lf 12282306727)) (node (lf 70922862567481) (lf 774702705234247704) (lf 70922862567481) (lf 70922862567481)) (node (lf 1925351) (lf 900822184887844922) (lf 1925351) (lf 1925351)) (node (lf 17249067249) (lf 9002866866674037407752) (lf 17249067249) (lf 17249067249)))) (node (node (node (lf 9740205152083657170950) (lf 3440961) (lf 1153052355081388044) (lf 9740205152083657170950)) (node (lf 16040419471) (lf 139648916504640) (lf 9445831948510564352062) (lf 16040419471)) (node (lf 13893197963) (lf 927828389891833886) (lf 13893197963) (lf 13893197963)) (node (lf 68727060930667) (lf 131949717749856) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 10403094675) (lf 3375473) (lf 6936723459416915230756) (lf 10403094675)) (node (lf 34638307680295) (lf 837756401773658142) (lf 34638307680295) (lf 34638307680295)) (node (lf 1080978823360118928) (lf 92365419708456) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 132507057856721) (lf 1153037514224697382) (lf 132507057856721) (lf 132507057856721))) (node (node (lf 120958896783508) (lf 878301993096364056) (lf 8560090982201348735014) (lf 120958896783508)) (node (lf 9224218816401005428890) (lf 109960827469896) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 104576584825608356753915930) (lf 102261024309300) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 8523849851) (lf 1153055659991761012) (lf 8523849851) (lf 8523849851))) (node (node (lf 92919941079177) (lf 107213927448620) (lf 9445615769131380408370) (lf 92919941079177)) (node (lf 117111747322053) (lf 7527091320773662916632) (lf 117111747322053) (lf 117111747322053)) (node (lf 7852630117) (lf 1080966172667281466) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 846754799297871884) (lf 3326217) (lf 3326217)))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 846758097832804364) (lf 90117)) (node (lf 101716168335497) (lf 102265520603188) (lf 9003074055346641010738) (lf 101716168335497)) (node (lf 125908377247941) (lf 9371765728147973521432) (lf 125908377247941) (lf 125908377247941)) (node (lf 6778560549) (lf 927851479636181056) (lf 6778560549) (lf 6778560549))) (node (node (lf 110511187370119) (lf 3195205) (lf 8707601871202370748430) (lf 110511187370119)) (node (lf 1071961176328683662) (lf 927851487487967304) (lf 9445831951809099235396) (lf 1071961176328683662)) (node (lf 59928820162629) (lf 1144001175226843166) (lf 59928820162629) (lf 59928820162629)) (node (lf 62129722466349) (lf 950340894362599432) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 1220629) (lf 3506545) (lf 9445480653445977653284) (lf 1220629)) (node (lf 101717107957927) (lf 954849992085504030) (lf 101717107957927) (lf 101717107957927)) (node (lf 1728707) (lf 7822320299542938452008) (lf 1728707) (lf 1728707)) (node (lf 16175145169) (lf 950363986388828202) (lf 16175145169) (lf 16175145169))) (node (node (lf 4228112399) (lf 900827138058944536) (lf 9445561719338782097446) (lf 4228112399)) (node (lf 68723839311931) (lf 112159850725452) (lf 68723839311931) (lf 68723839311931)) (node (lf 1810587) (lf 116553870213172) (lf 1810587) (lf 1810587)) (node (lf 17114816747) (lf 882780298318807048) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 1597575) (lf 3260709) (lf 1153011673150554124) (lf 1597575)) (node (lf 10994736873683535806474) (lf 139648916504628) (lf 8707800052675719594040) (lf 10994736873683535806474)) (node (lf 15503777927) (lf 900803494800850968) (lf 15503777927) (lf 15503777927)) (node (lf 16040927463) (lf 116554675683392) (lf 16040927463) (lf 16040927463))) (node (node (lf 2885787659) (lf 3211601) (lf 9445795893325266255886) (lf 2885787659)) (node (lf 92487031319406406334308386) (lf 112163273277516) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1062970472298815684) (lf 837756400431480862) (lf 1062970472298815684) (lf 1062970472298815684)) (node (lf 1080994217999302828) (lf 116009617113100) (lf 1080994217999302828) (lf 1080994217999302828))) (node (node (lf 10268893331) (lf 3359103) (lf 8560090981101837107236) (lf 10268893331)) (node (lf 9076653868811560468630) (lf 94567664189484) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 9002984002601856041108) (lf 94566321913900) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 68727329300533) (lf 1062965522482430002) (lf 68727329300533) (lf 68727329300533))) (node (node (lf 352291) (lf 89620801290270) (lf 9002812842170206535722) (lf 352291)) (node (lf 69823350956091) (lf 711652307498156056) (lf 69823350956091) (lf 69823350956091)) (node (lf 8389369941) (lf 139646433230900) (lf 8389369941) (lf 8389369941)) (node (lf 70927023726655) (lf 8781388844198808289288) (lf 70927023726655) (lf 70927023726655)))) (node (node (node (lf 4630683653) (lf 3457325) (lf 1062947375842476044) (lf 4630683653)) (node (lf 33538124849165) (lf 107214866481210) (lf 8560172059089269456956) (lf 33538124849165)) (node (lf 128106595147973) (lf 1143997876692320280) (lf 128106595147973) (lf 128106595147973)) (node (lf 132506789404873) (lf 8855365006862502707272) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 1216014782356905994) (lf 3440993) (lf 7010564470111323176980) (lf 1216014782356905994)) (node (lf 64325255864371) (lf 10939760736) (lf 64325255864371) (lf 64325255864371)) (node (lf 8781650092566125265038) (lf 9371846796239801221150) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718443) (lf 1062965520066510862) (lf 17114718443) (lf 17114718443))) (node (node (lf 84122774184073) (lf 100066498052150) (lf 8707709969688055742500) (lf 84122774184073)) (node (lf 12416524441) (lf 100065222328374) (lf 12416524441) (lf 12416524441)) (node (lf 2023635) (lf 1144008871808335916) (lf 2023635) (lf 2023635)) (node (lf 16577880247) (lf 950367286131720252) (lf 16577880247) (lf 16577880247))) (node (node (lf 774711505958748292) (lf 1080953531370700830) (lf 9445615764733333897258) (lf 774711505958748292)) (node (lf 17114325175) (lf 7822176175558769311768) (lf 17114325175) (lf 17114325175)) (node (lf 876645) (lf 7822338321638029361206) (lf 876645) (lf 876645)) (node (lf 2105473) (lf 8707691939896383438856) (lf 2105473) (lf 2105473)))) (node (node (node (lf 10134610055) (lf 3359035) (lf 1098981670956531724) (lf 10134610055)) (node (lf 1400999) (lf 113260637044800) (lf 9445831947411052724284) (lf 1400999)) (node (lf 8560226109437932765320) (lf 7600833264370896437278) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 16040960235) (lf 1080976069077368908) (lf 16040960235) (lf 16040960235))) (node (node (lf 113810124955783) (lf 3178861) (lf 9002866873271107174420) (lf 113810124955783)) (node (lf 64324987297813) (lf 918817896531591192) (lf 64324987297813) (lf 64324987297813)) (node (lf 114912858316945) (lf 1144001175227432990) (lf 114912858316945) (lf 114912858316945)) (node (lf 13577380161132323242088) (lf 1004407181514620964) (lf 13577380161132323242088) (lf 13577380161132323242088))) (node (node (lf 1269899) (lf 9664692291) (lf 9445777891021384646692) (lf 1269899)) (node (lf 103916399648923) (lf 112159850332224) (lf 103916399648923) (lf 103916399648923)) (node (lf 14564368585) (lf 1144008871808598060) (lf 14564368585) (lf 14564368585)) (node (lf 17248887001) (lf 1062965524495695952) (lf 17248887001) (lf 17248887001))) (node (node (lf 31338833174565) (lf 94568939257900) (lf 7010609522600271380530) (lf 31338833174565)) (node (lf 581699) (lf 83567179104280) (lf 581699) (lf 581699)) (node (lf 1925315) (lf 1080966172667019322) (lf 1925315) (lf 1925315)) (node (lf 3219847) (lf 8781587002582412951560) (lf 3219847) (lf 3219847))))) (node (node (node (node (lf 155655) (lf 3293455) (lf 747687700647411724) (lf 155655)) (node (lf 15637749925) (lf 109962102112308) (lf 7231970454783723536440) (lf 15637749925)) (node (lf 8412634141899923931268) (lf 8855274908481676066840) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638241445) (lf 109959484866624) (lf 15638241445) (lf 15638241445))) (node (node (lf 110512261111941) (lf 3342661) (lf 6789167509130851991566) (lf 110512261111941)) (node (lf 1384593) (lf 1080973872671359048) (lf 9003074071839315427408) (lf 1384593)) (node (lf 100344827939109294114947140) (lf 7822239229252087496734) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 110016824868412175078228012) (lf 950360685572194312) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 10182981059645083369476) (lf 3277173) (lf 7010528450110397169700) (lf 10182981059645083369476)) (node (lf 105015777091735) (lf 1144001176435408926) (lf 105015777091735) (lf 105015777091735)) (node (lf 64327135043605) (lf 9371846801737359360040) (lf 64327135043605) (lf 64327135043605)) (node (lf 8255348851) (lf 1062965521945559082) (lf 8255348851) (lf 8255348851))) (node (node (lf 999886538786652302) (lf 954870333587488792) (lf 8560136018197622521894) (lf 999886538786652302)) (node (lf 35738221977645) (lf 1144027564714475598) (lf 35738221977645) (lf 35738221977645)) (node (lf 1728715) (lf 139646432968756) (lf 1728715) (lf 1728715)) (node (lf 1144052310303654074) (lf 6936615357632695353352) (lf 1144052310303654074) (lf 1144052310303654074)))) (node (node (node (lf 1335443) (lf 3211559) (lf 801734195516096524) (lf 1335443)) (node (lf 11611234443) (lf 107214598045750) (lf 9445777902016500924472) (lf 11611234443)) (node (lf 57729796874309) (lf 7600977376260437671960) (lf 57729796874309) (lf 57729796874309)) (node (lf 16040911047) (lf 131948912312384) (lf 16040911047) (lf 16040911047))) (node (node (lf 13624500363) (lf 3424597) (lf 6936714443421567451156) (lf 13624500363)) (node (lf 102816619585683) (lf 113262784905294) (lf 102816619585683) (lf 102816619585683)) (node (lf 100949364644900102929465414) (lf 927828389891932190) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13503584177088541573222) (lf 116011093688332) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 10671546515) (lf 3473791) (lf 9445534696641506197540) (lf 10671546515)) (node (lf 31339772813337) (lf 1144008873016803372) (lf 31339772813337) (lf 31339772813337)) (node (lf 729111) (lf 837764092986343468) (lf 729111) (lf 729111)) (node (lf 13724936101521842143284) (lf 1153044112099770418) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 1400995) (lf 837759151492251678) (lf 8560118005998136262698) (lf 1400995)) (node (lf 34638576148511) (lf 7379409281792660979736) (lf 34638576148511) (lf 34638576148511)) (node (lf 1810637) (lf 837769592691966006) (lf 1810637) (lf 1810637)) (node (lf 115457138711701987074490430) (lf 7674593206973476683784) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 13221568645) (lf 3277107) (lf 882806686598234124) (lf 13221568645)) (node (lf 11068532865973856059428) (lf 954865386523361338) (lf 8707800054874742849596) (lf 11068532865973856059428)) (node (lf 128106595147913) (lf 756691602306826270) (lf 128106595147913) (lf 128106595147913)) (node (lf 132506789388489) (lf 1144024264971386952) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 9731956875) (lf 3539297) (lf 9445534687845413175316) (lf 9731956875)) (node (lf 29140480991253) (lf 139651063988320) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750412365) (lf 918821193724297246) (lf 53331750412365) (lf 53331750412365)) (node (lf 9372026984762366017742) (lf 950367283447365652) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 119307280490633) (lf 107214867136570) (lf 7674701308757696561188) (lf 119307280490633)) (node (lf 34638710399019) (lf 954863186225037366) (lf 34638710399019) (lf 34638710399019)) (node (lf 1826967) (lf 900814489917128748) (lf 1826967) (lf 1826967)) (node (lf 17249001717) (lf 1153024867290472508) (lf 17249001717) (lf 17249001717))) (node (node (lf 1026915284114751620) (lf 1144003926154002462) (lf 8781713122063677227050) (lf 1026915284114751620)) (node (lf 35738356260921) (lf 6715389545532692463640) (lf 35738356260921) (lf 35738356260921)) (node (lf 942187) (lf 954863183003811894) (lf 942187) (lf 942187)) (node (lf 70927023743073) (lf 7674692286165279014920) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 7305658333200028598407) (lf 3178813) (lf 1062963868517138444) (lf 7305658333200028598407)) (node (lf 1564839) (lf 10939531328) (lf 9002947961154144174142) (lf 1564839)) (node (lf 1663051) (lf 774706005648179230) (lf 1663051) (lf 1663051)) (node (lf 16846282987) (lf 113258019946574) (lf 16846282987) (lf 16846282987))) (node (node (lf 114908697059465) (lf 3342701) (lf 9445669795834234535956) (lf 114908697059465)) (node (lf 93091568025198314593222676) (lf 1080947483117223960) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 132505178579145) (lf 927833887449972776) (lf 132505178579145) (lf 132505178579145)) (node (lf 132507192107241) (lf 1098994318561935396) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 12550660251) (lf 734173610880778264) (lf 9445804912619148918820) (lf 12550660251)) (node (lf 105015911276715) (lf 131951059927104) (lf 105015911276715) (lf 105015911276715)) (node (lf 14564270233) (lf 100059853537332) (lf 14564270233) (lf 14564270233)) (node (lf 1153056760913527000) (lf 1153049062116687976) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 57728185999399) (lf 918841537910636588) (lf 9002857882564526833714) (lf 57728185999399)) (node (lf 1663171) (lf 954846689523826712) (lf 1663171) (lf 1663171)) (node (lf 1597603) (lf 900822188377571386) (lf 1597603) (lf 1597603)) (node (lf 3318163) (lf 9445777875628221857800) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1106053) (lf 3277077) (lf 846766893925957644) (lf 1106053)) (node (lf 12416524425) (lf 116559171977268) (lf 8781496956978144444472) (lf 12416524425)) (node (lf 5302198343) (lf 954846689523925016) (lf 5302198343) (lf 5302198343)) (node (lf 16443547845) (lf 112156629106752) (lf 16443547845) (lf 16443547845))) (node (node (lf 110512261243017) (lf 3457353) (lf 8707691943194918322190) (lf 110512261243017)) (node (lf 16174653609) (lf 1144024267454660680) (lf 9445795942803289505896) (lf 16174653609)) (node (lf 130306155323589) (lf 9371765731446508404766) (lf 130306155323589) (lf 130306155323589)) (node (lf 132507057823949) (lf 936823495659749384) (lf 132507057823949) (lf 132507057823949))) (node (node (lf 14295441557) (lf 3219847) (lf 8781415881189735350308) (lf 14295441557)) (node (lf 105015642841239) (lf 918826692624613416) (lf 105015642841239) (lf 105015642841239)) (node (lf 102762974726246480931749908) (lf 1144006672785342504) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 16577880243) (lf 1153044111562899498) (lf 16577880243) (lf 16577880243))) (node (node (lf 8191210140077751713934) (lf 89620399226904) (lf 8707718977986822127654) (lf 8191210140077751713934)) (node (lf 11658630518499585720364) (lf 131951059927136) (lf 11658630518499585720364) (lf 11658630518499585720364)) (node (lf 1663131) (lf 112156629106740) (lf 1663131) (lf 1663131)) (node (lf 68727329366077) (lf 9445399573259522048008) (lf 68727329366077) (lf 68727329366077)))) (node (node (node (lf 872488965) (lf 3326247) (lf 936842186350477324) (lf 872488965)) (node (lf 8633913990596238000266) (lf 107214598307894) (lf 9445804923614265196600) (lf 8633913990596238000266)) (node (lf 57729259970569) (lf 918817895189413912) (lf 57729259970569) (lf 57729259970569)) (node (lf 62129453998121) (lf 1144046255204073536) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9887797121270128132100) (lf 3359063) (lf 8707601874500905631764) (lf 9887797121270128132100)) (node (lf 837769598262853778) (lf 116561319559252) (lf 837769598262853778) (lf 837769598262853778)) (node (lf 131405666967755) (lf 86869740617758) (lf 131405666967755) (lf 131405666967755)) (node (lf 13503584176538450182222) (lf 127557509644300) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 12282159239) (lf 89620399390744) (lf 7674674287159932289060) (lf 12282159239)) (node (lf 35737953542185) (lf 109960827043892) (lf 35737953542185) (lf 35737953542185)) (node (lf 974871) (lf 837764097012875308) (lf 974871) (lf 974871)) (node (lf 2023543) (lf 950373882933149752) (lf 2023543) (lf 2023543))) (node (node (lf 55528894308389) (lf 900809546275553310) (lf 7010609518202224869418) (lf 55528894308389)) (node (lf 11732696719620923932726) (lf 8855148807692109463576) (lf 11732696719620923932726) (lf 11732696719620923932726)) (node (lf 778271) (lf 954863182198341686) (lf 778271) (lf 778271)) (node (lf 141304358887615) (lf 6936741458422261956616) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1105927) (lf 3506485) (lf 1098979471933243404) (lf 1105927)) (node (lf 15906218155) (lf 1080971125435793466) (lf 8707908141265799938108) (lf 15906218155)) (node (lf 119310502109321) (lf 8855193846986918133790) (lf 119310502109321) (lf 119310502109321)) (node (lf 16175145129) (lf 927853679867445324) (lf 16175145129) (lf 16175145129))) (node (node (lf 113809185431687) (lf 3309923) (lf 8707691946493453205524) (lf 113809185431687)) (node (lf 33538930286613) (lf 139651063988348) (lf 33538930286613) (lf 33538930286613)) (node (lf 62128917192783) (lf 927828392979054622) (lf 62128917192783) (lf 62128917192783)) (node (lf 62129856946257) (lf 950350791846445092) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 972878684850667668) (lf 109960827043907) (lf 9445588739837034741796) (lf 972878684850667668)) (node (lf 94905178124558541550665770) (lf 1144014370574942262) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 9076798002143725928598) (lf 918828888426643500) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17249001657) (lf 1153037515835310142) (lf 17249001657) (lf 17249001657))) (node (node (lf 10847144904496058220550) (lf 918841537642201128) (lf 9445831937515448074282) (lf 10847144904496058220550)) (node (lf 70922862583865) (lf 7527046284777389129752) (lf 70922862583865) (lf 70922862583865)) (node (lf 1990885) (lf 1144014369366736950) (lf 1990885) (lf 1990885)) (node (lf 70926889525313) (lf 9445579717244617195528) (lf 70926889525313) (lf 70926889525313)))) (node (node (node (lf 9740205143286557491204) (lf 3350935) (lf 1071986461069115404) (lf 9740205143286557491204)) (node (lf 1958079) (lf 131954482479168) (lf 9445777905315035807806) (lf 1958079)) (node (lf 15772262603) (lf 86865713987614) (lf 15772262603) (lf 15772262603)) (node (lf 15772246187) (lf 1144030862041153620) (lf 15772246187) (lf 15772246187))) (node (node (lf 1204243) (lf 3285391) (lf 9445831925420820168724) (lf 1204243)) (node (lf 34638441930791) (lf 774706006990356510) (lf 34638441930791) (lf 34638441930791)) (node (lf 1080978823360118984) (lf 819747497601056808) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 17248952559) (lf 950352991003951142) (lf 17248952559) (lf 17248952559))) (node (node (lf 14832607381) (lf 89620398637080) (lf 9445498668943998795814) (lf 14832607381)) (node (lf 9224227824150620029098) (lf 927851484065415240) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 761883) (lf 102258876825652) (lf 761883) (lf 761883)) (node (lf 1153056760108089528) (lf 1153051261139943532) (lf 1153056760108089528) (lf 1153056760108089528))) (node (node (lf 57727112224777) (lf 107213927219244) (lf 8707718984583891894322) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 1143997876691959832) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 7852597349) (lf 918836586887086138) (lf 7852597349) (lf 7852597349)) (node (lf 3211529) (lf 738668406630367244) (lf 3211529) (lf 3211529))))) (node (node (node (node (lf 1597573) (lf 3359007) (lf 1044925280483049484) (lf 1597573)) (node (lf 8560118005452542083208) (lf 6442999860) (lf 9002866893062316474424) (lf 8560118005452542083208)) (node (lf 15503794375) (lf 1143997876692058136) (lf 15503794375) (lf 15503794375)) (node (lf 1892455) (lf 954876376337989696) (lf 1892455) (lf 1892455))) (node (node (lf 7379454317793297612932) (lf 3359055) (lf 8707709957593427836942) (lf 7379454317793297612932)) (node (lf 1466419) (lf 954875284275494988) (lf 1466419) (lf 1466419)) (node (lf 990906280989769924) (lf 7600896314765679738910) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 1080994218402152620) (lf 1153037512211431432) (lf 1080994218402152620) (lf 1080994218402152620))) (node (node (lf 1237015) (lf 3441021) (lf 6936777502612443775012) (lf 1237015)) (node (lf 9076653869361651925158) (lf 92368641425448) (lf 9076653869361651925158) (lf 9076653869361651925158)) (node (lf 134704470204565) (lf 94562295382060) (lf 134704470204565) (lf 134704470204565)) (node (lf 68727329415253) (lf 1004406082942500914) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 6510092313) (lf 756694358199435294) (lf 9445795906519405789222) (lf 6510092313)) (node (lf 12685099180) (lf 1144046256412147824) (lf 12685099180) (lf 12685099180)) (node (lf 6510321749) (lf 116554675683380) (lf 6510321749) (lf 6510321749)) (node (lf 114852675792889672121417788) (lf 7010501413119470108680) (lf 114852675792889672121417788) (lf 114852675792889672121417788)))) (node (node (node (lf 1409392645) (lf 3260715) (lf 1098971775351734284) (lf 1409392645)) (node (lf 59926403964965) (lf 107214598537270) (lf 8707718990081450033212) (lf 59926403964965)) (node (lf 99135754527523827993837576) (lf 8855392002071987912728) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 13282128667113555558440) (lf 918844281589432392) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 1171471) (lf 3490139) (lf 8707628896098669903892) (lf 1171471)) (node (lf 8929061901273685835922) (lf 1144030864524427348) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 131405532684431) (lf 7822320294045380313118) (lf 131405532684431) (lf 131405532684431)) (node (lf 140203907735759) (lf 140752454680588) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 3825410069) (lf 86871082819614) (lf 7010609514903689986084) (lf 3825410069)) (node (lf 11511025036863824265240) (lf 9664462900) (lf 11511025036863824265240) (lf 11511025036863824265240)) (node (lf 1777863) (lf 954857684640202796) (lf 1777863) (lf 1777863)) (node (lf 2089207) (lf 1098994319904112696) (lf 2089207) (lf 2089207))) (node (node (lf 88255274414894044227608610) (lf 954852741804097566) (lf 8707709972986590625834) (lf 88255274414894044227608610)) (node (lf 12819325087) (lf 6715371531134182948888) (lf 12819325087) (lf 12819325087)) (node (lf 8657838173) (lf 1144014369366474806) (lf 8657838173) (lf 8657838173)) (node (lf 9445881521099733975230) (lf 8560090965708674318344) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3424567) (lf 936852081955274764) (lf 9597689991)) (node (lf 15906218149) (lf 109962102112320) (lf 8781713131959281877052) (lf 15906218149)) (node (lf 128107132035209) (lf 6862963501421172195358) (lf 128107132035209) (lf 128107132035209)) (node (lf 7449976939) (lf 9371900864724097204300) (lf 7449976939) (lf 7449976939))) (node (node (lf 10671480971) (lf 3228009) (lf 8560136008302017871892) (lf 10671480971)) (node (lf 64325255864341) (lf 819738704729260056) (lf 64325255864341) (lf 64325255864341)) (node (lf 62128917192777) (lf 1080950779504492574) (lf 62128917192777) (lf 62128917192777)) (node (lf 70926084186217) (lf 950360687451242532) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 1269787) (lf 10939924576) (lf 9002947946860493013028) (lf 1269787)) (node (lf 105016045559979) (lf 102264245846074) (lf 105016045559979) (lf 105016045559979)) (node (lf 5973385241) (lf 927836087681400876) (lf 5973385241) (lf 5973385241)) (node (lf 17248985273) (lf 1062965523690389572) (lf 17248985273) (lf 17248985273))) (node (node (lf 12282290311) (lf 107213659013160) (lf 7674674294856513683506) (lf 12282290311)) (node (lf 8657575997) (lf 774702707113295896) (lf 8657575997) (lf 8657575997)) (node (lf 1990887) (lf 918836583665762362) (lf 1990887) (lf 1990887)) (node (lf 17249059056) (lf 7674728314962298044424) (lf 17249059056) (lf 17249059056)))) (node (node (node (lf 9740205152083657170948) (lf 3473729) (lf 1153055653616320524) (lf 9740205152083657170948)) (node (lf 12819161231) (lf 139651063988288) (lf 8707800059272789360708) (lf 12819161231)) (node (lf 15772246155) (lf 954849988058710046) (lf 15772246155) (lf 15772246155)) (node (lf 68726792478765) (lf 1144046255204073568) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 12013707411) (lf 3408241) (lf 7010510435711887654948) (lf 12013707411)) (node (lf 93694038668630720082395158) (lf 86871082795038) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1080978823360086160) (lf 1080956277062369320) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 16175177961) (lf 950357389318963242) (lf 16175177961) (lf 16175177961))) (node (node (lf 14765490330) (lf 837759151089598488) (lf 9002812839971183280166) (lf 14765490330)) (node (lf 9224227823600260169882) (lf 1144024266179592264) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 1827037) (lf 102262903357492) (lf 1827037) (lf 1827037)) (node (lf 8389615723) (lf 738665108095467528) (lf 8389615723) (lf 8389615723))) (node (node (lf 128104447402149) (lf 1144008874291871788) (lf 8707800049377184710706) (lf 128104447402149)) (node (lf 125907840344261) (lf 7822239225953552613400) (lf 125907840344261) (lf 125907840344261)) (node (lf 7315693637) (lf 102262903668794) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 1062927584632881164) (lf 3178765) (lf 3178765)))))) (node (node (node (node (node (lf 155653) (lf 3162383) (lf 882786895388639244) (lf 155653)) (node (lf 128104447402121) (lf 107214866432052) (lf 9445795913116475555890) (lf 128104447402121)) (node (lf 117111747289221) (lf 837753097870065688) (lf 117111747289221) (lf 117111747289221)) (node (lf 15906709733) (lf 954873077803057216) (lf 15906709733) (lf 15906709733))) (node (node (lf 84122371432581) (lf 3227973) (lf 9002749776382260445198) (lf 84122371432581)) (node (lf 1417385) (lf 954873085252239432) (lf 8707908152260916215888) (lf 1417385)) (node (lf 44535388872717) (lf 6863008537417445982238) (lf 44535388872717) (lf 44535388872717)) (node (lf 68726792233005) (lf 950349690455752712) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 46730922074131) (lf 3178869) (lf 6567806592340562624548) (lf 46730922074131)) (node (lf 101717107957911) (lf 86871083057182) (lf 101717107957911) (lf 101717107957911)) (node (lf 1990867) (lf 900812290893873192) (lf 1990867) (lf 1990867)) (node (lf 17248952529) (lf 950367284923760682) (lf 17248952529) (lf 17248952529))) (node (node (lf 86441664369572064459407374) (lf 918841536568459288) (lf 7010609516003201613862) (lf 86441664369572064459407374)) (node (lf 33539064504365) (lf 113259362123854) (lf 33539064504365) (lf 33539064504365)) (node (lf 1827027) (lf 6442975284) (lf 1827027) (lf 1827027)) (node (lf 17114816699) (lf 936823494652559368) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1204363) (lf 3309861) (lf 828753594659684364) (lf 1204363)) (node (lf 90068884532266470469812234) (lf 139651063988276) (lf 9002947957855609290808) (lf 90068884532266470469812234)) (node (lf 8486430125394151096454) (lf 8855337958876459368472) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 16577798375) (lf 1080980466318344256) (lf 16577798375) (lf 16577798375))) (node (node (lf 2885804043) (lf 3244369) (lf 6272631656766815633428) (lf 2885804043)) (node (lf 92487031301390908245950482) (lf 1144026466477916236) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1695823) (lf 9371783745845017919518) (lf 1695823) (lf 1695823)) (node (lf 1957999) (lf 116009885581324) (lf 1957999) (lf 1957999))) (node (node (lf 10671562903) (lf 3383707) (lf 8707664933691781955620) (lf 10671562903)) (node (lf 1515577) (lf 918828891647868972) (lf 1515577) (lf 1515577)) (node (lf 9003002017000365523092) (lf 1144008871808237612) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 68727329169461) (lf 1098994319501459506) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 417827) (lf 107212987334686) (lf 9445534699940041080874) (lf 417827)) (node (lf 35738356211743) (lf 6715326495137909162008) (lf 35738356211743) (lf 35738356211743)) (node (lf 8389369933) (lf 139646433460276) (lf 8389369933) (lf 8389369933)) (node (lf 115457138711704186634747998) (lf 9445471630853560107016) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 4630814725) (lf 3162419) (lf 1098976173398310924) (lf 4630814725)) (node (lf 59927477723173) (lf 900827140340645946) (lf 8707746011679214305340) (lf 59927477723173)) (node (lf 110514274869385) (lf 1080947481775046680) (lf 110514274869385) (lf 110514274869385)) (node (lf 15638257865) (lf 954873078608461896) (lf 15638257865) (lf 15638257865))) (node (node (lf 1216014782356905990) (lf 3473761) (lf 7674647256766074994708) (lf 1216014782356905990)) (node (lf 33538661834789) (lf 8322285635) (lf 33538661834789) (lf 33538661834789)) (node (lf 8781650092016033906830) (lf 7822338308443889827870) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 140203773452495) (lf 950350790772703252) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 101715094462613) (lf 100065222352950) (lf 8781496945983028166692) (lf 101715094462613)) (node (lf 101717040758936) (lf 900819990696493110) (lf 101717040758936) (lf 101717040758936)) (node (lf 1728663) (lf 7527172396562072010796) (lf 1728663) (lf 1728663)) (node (lf 17114783975) (lf 1062965523153518652) (lf 17114783975) (lf 17114783975))) (node (node (lf 1026915284316102818) (lf 1080971123556745246) (lf 8707800044979138199594) (lf 1026915284316102818)) (node (lf 140200551833759) (lf 756688306724732952) (lf 140200551833759) (lf 140200551833759)) (node (lf 942181) (lf 918834385984782390) (lf 942181) (lf 942181)) (node (lf 70927023841393) (lf 9445561702846107680776) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 13355835527) (lf 3391803) (lf 1153024867290284044) (lf 13355835527)) (node (lf 1564843) (lf 113262784528448) (lf 8707746012778725933118) (lf 1564843)) (node (lf 8560262138234951729288) (lf 7822194193255813709854) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16846266603) (lf 1144026463994871884) (lf 16846266603) (lf 16846266603))) (node (node (lf 13892706439) (lf 3195245) (lf 9445588731040941719572) (lf 13892706439)) (node (lf 93089501971846011145191444) (lf 927825095786348568) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 132505178595529) (lf 774711498374479912) (lf 132505178595529) (lf 132505178595529)) (node (lf 13577380161132323242064) (lf 950367284521107492) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 1532059) (lf 139648916652158) (lf 8781713118765142343716) (lf 1532059)) (node (lf 138001394393267) (lf 113259361976384) (lf 138001394393267) (lf 138001394393267)) (node (lf 1777877) (lf 1080958476891324460) (lf 1777877) (lf 1777877)) (node (lf 17248886969) (lf 1071972723750453328) (lf 17248886969) (lf 17248886969))) (node (node (lf 22542605918217) (lf 107213926957100) (lf 8560136024794692288562) (lf 22542605918217)) (node (lf 614467) (lf 900803493190074392) (lf 614467) (lf 614467)) (node (lf 1925283) (lf 102262903406650) (lf 1925283) (lf 1925283)) (node (lf 3227907) (lf 9002947931467330224136) (lf 3227907) (lf 3227907))))) (node (node (node (node (lf 155659) (lf 3326223) (lf 765702099425329164) (lf 155659)) (node (lf 101716168319113) (lf 109964249595956) (lf 7674692312553558081592) (lf 101716168319113)) (node (lf 8412670170696942895236) (lf 900803493190172696) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16443613413) (lf 1144024264971190336) (lf 16443613413) (lf 16443613413))) (node (node (lf 92919001391241) (lf 3375433) (lf 6936741461720796839950) (lf 92919001391241)) (node (lf 1974441) (lf 1080973874818842696) (lf 9445795929609149972560) (lf 1974441)) (node (lf 114912724082885) (lf 819742000042917918) (lf 114912724082885) (lf 114912724082885)) (node (lf 132507057873101) (lf 950367282642059272) (lf 132507057873101) (lf 132507057873101))) (node (node (lf 10268876947) (lf 3252619) (lf 7674611236765148987428) (lf 10268876947)) (node (lf 101717107859607) (lf 774711504548495400) (lf 101717107859607) (lf 101717107859607)) (node (lf 102762974726248130400632900) (lf 954855486422417448) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 7852679219) (lf 1071972721200316458) (lf 7852679219) (lf 7852679219))) (node (node (lf 999903581552459926) (lf 89620398997528) (lf 8707709970787567370278) (lf 999903581552459926)) (node (lf 68723839311925) (lf 116557897007188) (lf 68723839311925) (lf 68723839311925)) (node (lf 2056403) (lf 918844280247222324) (lf 2056403) (lf 2056403)) (node (lf 70926889558125) (lf 7674485120582419595272) (lf 70926889558125) (lf 70926889558125)))) (node (node (node (lf 1597587) (lf 3227943) (lf 828755793682972684) (lf 1597587)) (node (lf 102815948431499) (lf 927848737836482614) (lf 8781713129760258621496) (lf 102815948431499)) (node (lf 44535120437257) (lf 7822338305145354944536) (lf 44535120437257) (lf 44535120437257)) (node (lf 15503777959) (lf 8322285632) (lf 15503777959) (lf 15503777959))) (node (node (lf 909820593553129611) (lf 3473749) (lf 7010501419716539875348) (lf 909820593553129611)) (node (lf 133603213631667) (lf 1144027568137027662) (lf 133603213631667) (lf 133603213631667)) (node (lf 100948774286038799349235726) (lf 954849988058808350) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13503521126143666995278) (lf 122608163454988) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 12282159251) (lf 3506559) (lf 6936804524210208047140) (lf 12282159251)) (node (lf 35737953558569) (lf 100065222246452) (lf 35737953558569) (lf 35737953558569)) (node (lf 974931) (lf 7379535393577343860780) (lf 974931) (lf 974931)) (node (lf 16443662549) (lf 950362887816708152) (lf 16443662549) (lf 16443662549))) (node (node (lf 1466531) (lf 878304192522305566) (lf 8707691958588081111082) (lf 1466531)) (node (lf 69823216705591) (lf 7526983234382605828120) (lf 69823216705591) (lf 69823216705591)) (node (lf 794719) (lf 837769594571014198) (lf 794719) (lf 794719)) (node (lf 141304358985967) (lf 8781397851398063046664) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11074183301) (lf 3375413) (lf 1044936275599491084) (lf 11074183301)) (node (lf 11068532865973856010252) (lf 954870335869190202) (lf 8781587031169715273788) (lf 11068532865973856010252)) (node (lf 128107132035269) (lf 756691603112132638) (lf 128107132035269) (lf 128107132035269)) (node (lf 15638241481) (lf 9372026963314640552008) (lf 15638241481) (lf 15638241481))) (node (node (lf 113809185431691) (lf 3162467) (lf 6936804515414115024916) (lf 113809185431691)) (node (lf 64324987412517) (lf 131952335093872) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843434573) (lf 7822347315643144585246) (lf 62127843434573) (lf 62127843434573)) (node (lf 1974385) (lf 1044951121959649300) (lf 1974385) (lf 1974385))) (node (node (lf 119309428007061) (lf 10939924544) (lf 8560145024297365651492) (lf 119309428007061)) (node (lf 33539064487979) (lf 100065222590518) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023623) (lf 8855337969871575646252) (lf 2023623) (lf 2023623)) (node (lf 16577896681) (lf 1153037515701092412) (lf 16577896681) (lf 16577896681))) (node (node (lf 1368103) (lf 1144021518340046878) (lf 9003074050948594499626) (lf 1368103)) (node (lf 4362592317) (lf 6862963498122637312024) (lf 4362592317) (lf 4362592317)) (node (lf 106994141370981130044981282) (lf 8855392018564662329398) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 70927023743041) (lf 8560136001704948105224) (lf 70927023743041) (lf 70927023743041)))) (node (node (node (lf 1122313) (lf 3244349) (lf 1153035862406725644) (lf 1122313)) (node (lf 1368207) (lf 13087014976) (lf 9445669818923978719294) (lf 1368207)) (node (lf 5302231115) (lf 9371720695450234617886) (lf 5302231115) (lf 5302231115)) (node (lf 16040943819) (lf 9372026966613175435342) (lf 16040943819) (lf 16040943819))) (node (node (lf 14026940559) (lf 3162479) (lf 9445777882225291624468) (lf 14026940559)) (node (lf 1499191) (lf 83572548403224) (lf 1499191) (lf 1499191)) (node (lf 114912724066449) (lf 92365419610152) (lf 114912724066449) (lf 114912724066449)) (node (lf 16175194349) (lf 1099000915631702052) (lf 16175194349) (lf 16175194349))) (node (node (lf 12550627475) (lf 878288798956634136) (lf 9445831934216913190948) (lf 12550627475)) (node (lf 102816351084699) (lf 9664692288) (lf 102816351084699) (lf 102816351084699)) (node (lf 1777817) (lf 918834384642424884) (lf 1777817) (lf 1777817)) (node (lf 1153056760913526968) (lf 1153049062921994344) (lf 1153056760913526968) (lf 1153056760913526968))) (node (node (lf 57727112241161) (lf 954857689941966892) (lf 9445579740334361378866) (lf 57727112241161)) (node (lf 1613893) (lf 83569326587928) (lf 1613893) (lf 1613893)) (node (lf 8929278100447367282850) (lf 9371846811632964010042) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 3350935) (lf 9003074032256896827400) (lf 3350935) (lf 3350935))))) (node (node (node (node (lf 1138821) (lf 3375385) (lf 855774093314916364) (lf 1138821)) (node (lf 15637881001) (lf 116561319460916) (lf 9002857885863061717048) (lf 15637881001)) (node (lf 6912811079) (lf 83569326686232) (lf 6912811079) (lf 6912811079)) (node (lf 16443547813) (lf 1080976068271767616) (lf 16443547813) (lf 16443547813))) (node (node (lf 6198790635083801870468) (lf 3244363) (lf 9445561706144642564110) (lf 6198790635083801870468)) (node (lf 16174653585) (lf 1144024269602144328) (lf 9445831971600308535400) (lf 16174653585)) (node (lf 130306960662733) (lf 837756396404949022) (lf 130306960662733) (lf 130306960662733)) (node (lf 132507057627309) (lf 1004417075240370184) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 117108257235077) (lf 3375485) (lf 9002776810074652622884) (lf 117108257235077)) (node (lf 100617327796375) (lf 927833891879370792) (lf 100617327796375) (lf 100617327796375)) (node (lf 119311307415701) (lf 1080956277868068904) (lf 119311307415701) (lf 119311307415701)) (node (lf 16846315699) (lf 950360688390766642) (lf 16846315699) (lf 16846315699))) (node (node (lf 4362330137) (lf 107212585271320) (lf 9002866883166711824422) (lf 4362330137)) (node (lf 95509714830349899919687724) (lf 9664692320) (lf 95509714830349899919687724) (lf 95509714830349899919687724)) (node (lf 2056347) (lf 1080976068271767604) (lf 2056347) (lf 2056347)) (node (lf 114852675792889672658419804) (lf 6272631650169745866760) (lf 114852675792889672658419804) (lf 114852675792889672658419804)))) (node (node (node (lf 1409359877) (lf 3162411) (lf 1044928579017981964) (lf 1409359877)) (node (lf 1417261) (lf 1080963977066709046) (lf 9445831945212029468728) (lf 1417261)) (node (lf 57729796874249) (lf 7822347312344609701912) (lf 57729796874249) (lf 57729796874249)) (node (lf 13282160193960349040712) (lf 139646433460288) (lf 13282160193960349040712) (lf 13282160193960349040712))) (node (node (lf 1207006484530044938) (lf 3424599) (lf 9002749779680795328532) (lf 1207006484530044938)) (node (lf 1089973376620322978) (lf 1080980469741125716) (lf 1089973376620322978) (lf 1089973376620322978)) (node (lf 131405666967751) (lf 1144001175226941470) (lf 131405666967751) (lf 131405666967751)) (node (lf 140203907735787) (lf 129756532932620) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 6715326495144419672198) (lf 83572547936280) (lf 8707691955289546227748) (lf 6715326495144419672198)) (node (lf 35737953542169) (lf 112159850332212) (lf 35737953542169) (lf 35737953542169)) (node (lf 103367511432038938879508502) (lf 900814488306450476) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 8523800631) (lf 1044951124375568440) (lf 8523800631) (lf 8523800631))) (node (node (lf 55528088969221) (lf 900827138461597726) (lf 7231970447087142141994) (lf 55528088969221)) (node (lf 12819325111) (lf 711652312329994264) (lf 12819325111) (lf 12819325111)) (node (lf 1827023) (lf 100062001102902) (lf 1827023) (lf 1827023)) (node (lf 140204578824383) (lf 7674611221371986198536) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1006706695) (lf 3522869) (lf 1153022668266995724) (lf 1006706695)) (node (lf 130303739125925) (lf 102265521143866) (lf 8781695117560772362300) (lf 130303739125925)) (node (lf 128106595131529) (lf 756691607138664478) (lf 128106595131529) (lf 128106595131529)) (node (lf 15638012073) (lf 8855365009061525962828) (lf 15638012073) (lf 15638012073))) (node (node (lf 10671497359) (lf 3342691) (lf 9002839851673342902292) (lf 10671497359)) (node (lf 64325524332597) (lf 711652313672171544) (lf 64325524332597) (lf 64325524332597)) (node (lf 53331750395977) (lf 954849988864278558) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084202601) (lf 950352990869733412) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 7969822186296669536392) (lf 112159850332227) (lf 9445615761434799013924) (lf 7969822186296669536392)) (node (lf 94905178124558541550665754) (lf 102264245583930) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1777753) (lf 8855355984270085161004) (lf 1777753) (lf 1777753)) (node (lf 16577798329) (lf 1153044112905076798) (lf 16577798329) (lf 16577798329))) (node (node (lf 88859811120682653817520134) (lf 92369916264488) (lf 6936804531906789441586) (lf 88859811120682653817520134)) (node (lf 8657575999) (lf 7600833261072361553944) (lf 8657575999) (lf 8657575999)) (node (lf 1876163) (lf 1080963974449463350) (lf 1876163) (lf 1876163)) (node (lf 70926889394241) (lf 7674701293364533772296) (lf 70926889394241) (lf 70926889394241)))) (node (node (node (lf 9740205152082650513412) (lf 3375425) (lf 1099008059235991564) (lf 9740205152082650513412)) (node (lf 1958031) (lf 10939760704) (lf 9003074061943710777406) (lf 1958031)) (node (lf 13758980235) (lf 900806791724957726) (lf 13758980235) (lf 13758980235)) (node (lf 9224444023324234301610) (lf 1080980467123880020) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 3422724115) (lf 3309935) (lf 6272640672762163413028) (lf 3422724115)) (node (lf 31339772698647) (lf 86871082696734) (lf 31339772698647) (lf 31339772698647)) (node (lf 941365585509941392) (lf 837761893963087912) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 16175194321) (lf 950373881725190182) (lf 16175194321) (lf 16175194321))) (node (node (lf 12617728148) (lf 107212584681496) (lf 6936777503711955402790) (lf 12617728148)) (node (lf 9224227824150620029082) (lf 109960827240520) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 1007691) (lf 900822184887795764) (lf 1007691) (lf 1007691)) (node (lf 1153055660596461752) (lf 1153052360651571310) (lf 1153055660596461752) (lf 1153055660596461752))) (node (node (lf 57728185999369) (lf 1080971124496269356) (lf 9002866889763781591090) (lf 57728185999369)) (node (lf 97926681115941660810297348) (lf 819738699360550936) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 7047258181) (lf 954865382027067450) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 765690004797243404) (lf 3227913) (lf 3227913))))) (node (node (node (node (lf 1138823) (lf 3178789) (lf 1062939679260966924) (lf 1138823)) (node (lf 1400875) (lf 13087014964) (lf 9445588750832151019576) (lf 1400875)) (node (lf 13490512007) (lf 7527172385566955733016) (lf 13490512007) (lf 13490512007)) (node (lf 7449944167) (lf 113256140750912) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379454317793767399558) (lf 3408207) (lf 8781496933888400261134) (lf 7379454317793767399558)) (node (lf 32439284441139) (lf 112163273048140) (lf 32439284441139) (lf 32439284441139)) (node (lf 1062963875027697860) (lf 7822257243650597011486) (lf 1062963875027697860) (lf 1062963875027697860)) (node (lf 8855504637150434525356) (lf 1153044109281198088) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 2080579607) (lf 3473789) (lf 7010564478907416199204) (lf 2080579607)) (node (lf 9076653869361651925142) (lf 1144006673993547816) (lf 9076653869361651925142) (lf 9076653869361651925142)) (node (lf 9003002018649834406084) (lf 918828887084269612) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 68727329415221) (lf 1004407182454145074) (lf 68727329415221) (lf 68727329415221))) (node (node (lf 1335331) (lf 878294296917508126) (lf 9445831935316424818726) (lf 1335331)) (node (lf 1564735) (lf 139647641436284) (lf 1564735) (lf 1564735)) (node (lf 6510321741) (lf 116556554731572) (lf 6510321741) (lf 6510321741)) (node (lf 114852565098911132447113276) (lf 7231862342004387381256) (lf 114852565098911132447113276) (lf 114852565098911132447113276)))) (node (node (node (lf 2483134469) (lf 3309867) (lf 1153014971685486604) (lf 2483134469)) (node (lf 33538124898317) (lf 1144014371850010678) (lf 9002866895261339729980) (lf 33538124898317)) (node (lf 99135754527527676485877768) (lf 9371900836136794882072) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 13282160193960348811304) (lf 8855355999663247949896) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 1215988393071165446) (lf 3318163) (lf 9445498659048394145812) (lf 1215988393071165446)) (node (lf 33538930286643) (lf 1144030866671910996) (lf 33538930286643) (lf 33538930286643)) (node (lf 8781650092566125297862) (lf 900806793335734302) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 17114734831) (lf 950352989393338382) (lf 17114734831) (lf 17114734831))) (node (node (lf 31337759285257) (lf 107212988088350) (lf 7231970443788607258660) (lf 31337759285257)) (node (lf 101717107875993) (lf 9664692276) (lf 101717107875993) (lf 101717107875993)) (node (lf 2023641) (lf 94564442964012) (lf 2023641) (lf 2023641)) (node (lf 2023655) (lf 1099000916973879352) (lf 2023655) (lf 2023655))) (node (node (lf 88255274378863047984037892) (lf 954870333990141982) (lf 8781496949281563050026) (lf 88255274378863047984037892)) (node (lf 17114325179) (lf 756688304577249304) (lf 17114325179) (lf 17114325179)) (node (lf 8657838161) (lf 7527172402059630149686) (lf 8657838161) (lf 8657838161)) (node (lf 9445881521099197104318) (lf 9445534681248343408648) (lf 9445881521099197104318) (lf 9445881521099197104318)))) (node (node (node (lf 10134560903) (lf 3522871) (lf 1044938474622779404) (lf 10134560903)) (node (lf 15906349229) (lf 109964249595968) (lf 9003074060844199149628) (lf 15906349229)) (node (lf 128107668906121) (lf 774706001621647390) (lf 128107668906121) (lf 128107668906121)) (node (lf 7315742795) (lf 1080976068271931468) (lf 7315742795) (lf 7315742795))) (node (node (lf 113810124955787) (lf 3260777) (lf 8707709960891962720276) (lf 113810124955787)) (node (lf 33538661720085) (lf 837753103238774808) (lf 33538661720085) (lf 33538661720085)) (node (lf 12396716465226540220488) (lf 86869740879902) (lf 12396716465226540220488) (lf 12396716465226540220488)) (node (lf 62129722695761) (lf 1004403882979688484) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 3959676955) (lf 9664462915) (lf 9445669804630327558180) (lf 3959676955)) (node (lf 105016045559963) (lf 102264246075450) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510288969) (lf 954857685445673004) (lf 6510288969) (lf 6510288969)) (node (lf 16443580633) (lf 1098994320709419076) (lf 16443580633) (lf 16443580633))) (node (node (lf 15503646887) (lf 819749701120606252) (lf 8707691962986127622194) (lf 15503646887)) (node (lf 8657575993) (lf 9371720692151699734552) (lf 8657575993) (lf 8657575993)) (node (lf 1892547) (lf 927843783054721082) (lf 1892547) (lf 1892547)) (node (lf 3162371) (lf 9445615746041636225032) (lf 3162371) (lf 3162371)))) (node (node (node (lf 84122371432583) (lf 3522881) (lf 9445399576558056931342) (lf 84122371432583)) (node (lf 16040583335) (lf 918844286085726280) (lf 9445669822222513602628) (lf 16040583335)) (node (lf 8634004080183119200394) (lf 86867861471262) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 68727060930661) (lf 139646433460320) (lf 68727060930661) (lf 68727060930661))) (node (node (lf 12013723795) (lf 3441009) (lf 7674593222366639472676) (lf 12013723795)) (node (lf 93696104730989123407855654) (lf 900806796556959774) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 1080978823225868432) (lf 92367298756648) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 17248952557) (lf 950360687853895722) (lf 17248952557) (lf 17248952557))) (node (node (lf 120958896783508) (lf 878304192119652376) (lf 9445534697741017825318) (lf 120958896783508)) (node (lf 1548349) (lf 927853683088670796) (lf 1548349) (lf 1548349)) (node (lf 1810643) (lf 109955995140148) (lf 1810643) (lf 1810643)) (node (lf 8389615675) (lf 765686706262343688) (lf 8389615675) (lf 8389615675))) (node (node (lf 12416524455) (lf 1144021519279570988) (lf 9002947954557074407474) (lf 12416524455)) (node (lf 112713432342661) (lf 819738701508034584) (lf 112713432342661) (lf 112713432342661)) (node (lf 7315693605) (lf 1144016568389992506) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 738671705165299724) (lf 3195149) (lf 3195149)))))) (node (node (node (node (node (lf 548869) (lf 3211535) (lf 1062930883167813644) (lf 548869)) (node (lf 12416524453) (lf 10939269172) (lf 9445831941913494585394) (lf 12416524453)) (node (lf 8412670172896167502018) (lf 7379535382582227583000) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16443580645) (lf 109957605818432) (lf 16443580645) (lf 16443580645))) (node (node (lf 110510650499205) (lf 3260741) (lf 9445471634152094990350) (lf 110510650499205)) (node (lf 1417361) (lf 109962102308936) (lf 9003056057440805912656) (lf 1417361)) (node (lf 59928820162573) (lf 819741997895434270) (lf 59928820162573) (lf 59928820162573)) (node (lf 110016824881924623630630956) (lf 950352988990685192) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 46732801155093) (lf 3195253) (lf 6789167521225479897124) (lf 46732801155093)) (node (lf 135802102669491) (lf 1080950781652107294) (lf 135802102669491) (lf 135802102669491)) (node (lf 1728659) (lf 8855337967672552390696) (lf 1728659) (lf 1728659)) (node (lf 9445818464107210014928) (lf 950373881993625642) (lf 9445818464107210014928) (lf 9445818464107210014928))) (node (node (lf 87421577519247) (lf 927848735823216664) (lf 7231970444888118886438) (lf 87421577519247)) (node (lf 68723570860085) (lf 1080977169931173966) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056415) (lf 131948912050228) (lf 2056415) (lf 2056415)) (node (lf 16846315707) (lf 1062924286097981448) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 1335435) (lf 3326245) (lf 846767993437601804) (lf 1335435)) (node (lf 10994736881380117200906) (lf 878304194132918326) (lf 9445669815625443835960) (lf 10994736881380117200906)) (node (lf 1646665) (lf 900803496679899160) (lf 1646665) (lf 1646665)) (node (lf 15638257863) (lf 116556554731584) (lf 15638257863) (lf 15638257863))) (node (node (lf 13624270987) (lf 3375445) (lf 6567779561946705330196) (lf 13624270987)) (node (lf 92487031319405306755432466) (lf 954876383787122766) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 61028331806735) (lf 900806791725056030) (lf 61028331806735) (lf 61028331806735)) (node (lf 69826572574799) (lf 116010422517772) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10268893319) (lf 3408255) (lf 8781451909986754379812) (lf 10268893319)) (node (lf 35737953558581) (lf 94567664451628) (lf 35737953558581) (lf 35737953558581)) (node (lf 729159) (lf 819749694476828716) (lf 729159) (lf 729159)) (node (lf 13724936101522781798452) (lf 1099000916571226162) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 1351843) (lf 819744752982736926) (lf 6936804527508742930474) (lf 1351843)) (node (lf 69823350956087) (lf 6862900447727854010392) (lf 69823350956087) (lf 69823350956087)) (node (lf 14832804045) (lf 837769590544482358) (lf 14832804045) (lf 14832804045)) (node (lf 115457138711704186634616894) (lf 6567788562548890320904) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 10000343173) (lf 3195187) (lf 1153019369732063244) (lf 10000343173)) (node (lf 59926403915789) (lf 918836589504331834) (lf 9445615774628938547260) (lf 59926403915789)) (node (lf 128107132035271) (lf 9372026936926361485336) (lf 128107132035271) (lf 128107132035271)) (node (lf 15638257833) (lf 1080973869248675912) (lf 15638257833) (lf 15638257833))) (node (node (lf 9961593097067773902854) (lf 3490145) (lf 8707664924895688933396) (lf 9961593097067773902854)) (node (lf 33538661834773) (lf 13087244384) (lf 33538661834773) (lf 33538661834773)) (node (lf 1712209) (lf 918821191845249054) (lf 1712209) (lf 1712209)) (node (lf 17114718439) (lf 950352989795991572) (lf 17114718439) (lf 17114718439))) (node (node (lf 101715094462601) (lf 102265521307706) (lf 9002857874867945439268) (lf 101715094462601)) (node (lf 1531963) (lf 918834389206007862) (lf 1531963) (lf 1531963)) (node (lf 1827015) (lf 7600959372857044434988) (lf 1827015) (lf 1827015)) (node (lf 17114783927) (lf 1062972120223285308) (lf 17114783927) (lf 17114783927))) (node (node (lf 8412490009117514285188) (lf 89620801880094) (lf 9445669807928862441514) (lf 8412490009117514285188)) (node (lf 17114325151) (lf 8855193843688383250456) (lf 17114325151) (lf 17114325151)) (node (lf 876647) (lf 8855355989767643299894) (lf 876647) (lf 876647)) (node (lf 70927023841377) (lf 7010609499510527197192) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208417415) (lf 3440955) (lf 1062953972912341004) (lf 11208417415)) (node (lf 1400975) (lf 116559171977280) (lf 8560226103384309628990) (lf 1400975)) (node (lf 8560262142083443769480) (lf 774706003769131038) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 15906726091) (lf 954876377143345230) (lf 15906726091) (lf 15906726091))) (node (node (lf 13892837519) (lf 3244397) (lf 9445615752638705991700) (lf 13892837519)) (node (lf 93091568025198314593337380) (lf 954846693550620696) (lf 93091568025198314593337380) (lf 93091568025198314593337380)) (node (lf 114912858284177) (lf 774711499179786280) (lf 114912858284177) (lf 114912858284177)) (node (lf 13577380161132323209296) (lf 950373881590972452) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 10671579283) (lf 139647641436227) (lf 9003074047650059616292) (lf 10671579283)) (node (lf 103916399583387) (lf 116557896908864) (lf 103916399583387) (lf 103916399583387)) (node (lf 14564368537) (lf 1144008871808827436) (lf 14564368537) (lf 14564368537)) (node (lf 17248755897) (lf 1153037517043269712) (lf 17248755897) (lf 17248755897))) (node (node (lf 57727112241189) (lf 900814494413422636) (lf 8707709977384637136946) (lf 57727112241189)) (node (lf 1614019) (lf 918817891967991832) (lf 1614019) (lf 1614019)) (node (lf 1990851) (lf 1144016568389730362) (lf 1990851) (lf 1990851)) (node (lf 3252619) (lf 9445669789237164769288) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 548883) (lf 3178773) (lf 801730896981164044) (lf 548883)) (node (lf 128105521160357) (lf 113260637044788) (lf 8560136028093227171896) (lf 128105521160357)) (node (lf 8412670172895966150788) (lf 918817891968090136) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 15906676933) (lf 927853678659469376) (lf 15906676933) (lf 15906676933))) (node (node (lf 110511187435657) (lf 3408201) (lf 9002812826777043746830) (lf 110511187435657)) (node (lf 1974417) (lf 109962102538312) (lf 9445804936808404729936) (lf 1974417)) (node (lf 130306155323595) (lf 8855256897381701435422) (lf 130306155323595) (lf 130306155323595)) (node (lf 132507057873069) (lf 936823494854443016) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 14295408787) (lf 3449251) (lf 8560054952304818077732) (lf 14295408787)) (node (lf 135802102669479) (lf 92368640933928) (lf 135802102669479) (lf 135802102669479)) (node (lf 102762089264516544363790356) (lf 1080956277062631464) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 16846332147) (lf 1098994318964588586) (lf 16846332147) (lf 16846332147))) (node (node (lf 999903581552459918) (lf 107212585041944) (lf 8781496947082539794470) (lf 999903581552459918)) (node (lf 68723839311917) (lf 116557897236564) (lf 68723839311917) (lf 68723839311917)) (node (lf 1728667) (lf 927851479636181044) (lf 1728667) (lf 1728667)) (node (lf 70926889558077) (lf 7674512142180183867400) (lf 70926889558077) (lf 70926889558077)))) (node (node (node (lf 7158066364012550996100) (lf 3260711) (lf 846770192460890124) (lf 7158066364012550996100)) (node (lf 12550758539) (lf 954863187500105782) (lf 9003074058645175894072) (lf 12550758539)) (node (lf 57730333745221) (lf 918817893310365720) (lf 57730333745221) (lf 57730333745221)) (node (lf 9076870068535266164902) (lf 139646433230912) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1206988890263601156) (lf 3490133) (lf 7231862348601457147924) (lf 1206988890263601156)) (node (lf 133602945163411) (lf 116559172075604) (lf 133602945163411) (lf 133602945163411)) (node (lf 100949364644900102929465358) (lf 86867861569566) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 13503584177088541573198) (lf 116011630624780) (lf 13503584177088541573198) (lf 13503584177088541573198))) (node (node (lf 10671546503) (lf 3539327) (lf 7010591500505180471332) (lf 10671546503)) (node (lf 35737953558553) (lf 102264245534772) (lf 35737953558553) (lf 35737953558553)) (node (lf 974919) (lf 7527109346167288709164) (lf 974919) (lf 974919)) (node (lf 16443547861) (lf 1004407182856798264) (lf 16443547861) (lf 16443547861))) (node (node (lf 1351717) (lf 89620801388574) (lf 9002839863767970807850) (lf 1351717)) (node (lf 69823216705567) (lf 7822131139562495524888) (lf 69823216705567) (lf 69823216705567)) (node (lf 778319) (lf 9371783759039157452854) (lf 778319) (lf 778319)) (node (lf 141304358985919) (lf 9445480638052814864392) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13221666949) (lf 3391797) (lf 1062950674377408524) (lf 13221666949)) (node (lf 11611234469) (lf 102265520914490) (lf 9002947960054632546364) (lf 11611234469)) (node (lf 114912455598217) (lf 7822176178857304195102) (lf 114912455598217) (lf 114912455598217)) (node (lf 15638241449) (lf 1144024264971616328) (lf 15638241449) (lf 15638241449))) (node (node (lf 87420906365063) (lf 3195235) (lf 7010591491709087449108) (lf 87420906365063)) (node (lf 64324987412501) (lf 131954482577520) (lf 64324987412501) (lf 64324987412501)) (node (lf 53331750412361) (lf 927828391100006430) (lf 53331750412361) (lf 53331750412361)) (node (lf 62129856946281) (lf 1062965520469164052) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 828746454143238280) (lf 9664225344) (lf 8707718976887310499876) (lf 828746454143238280)) (node (lf 34638576115755) (lf 1080963975791640630) (lf 34638576115755) (lf 34638576115755)) (node (lf 1630359) (lf 9371846803936382615596) (lf 1630359) (lf 1630359)) (node (lf 16577896633) (lf 1153044112770859068) (lf 16577896633) (lf 16577896633))) (node (node (lf 10846928731713944436742) (lf 92363473453096) (lf 9445795908718429044778) (lf 10846928731713944436742)) (node (lf 70922862583869) (lf 774702703086764056) (lf 70922862583869) (lf 70922862583869)) (node (lf 1892581) (lf 1080963973644025910) (lf 1892581) (lf 1892581)) (node (lf 70927023611969) (lf 8707709954294892953608) (lf 70927023611969) (lf 70927023611969)))) (node (node (node (lf 40134926082057) (lf 3211583) (lf 1062977062656868364) (lf 40134926082057)) (node (lf 1958055) (lf 131952334995520) (lf 8707908142365311565886) (lf 1958055)) (node (lf 99740291179273090748661770) (lf 819741997224329246) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 16040943787) (lf 1080980466318442580) (lf 16040943787) (lf 16040943787))) (node (node (lf 14026940553) (lf 3211631) (lf 9003074038853966594068) (lf 14026940553)) (node (lf 34638441930803) (lf 1143997877900525592) (lf 34638441930803) (lf 34638441930803)) (node (lf 132505178579089) (lf 1144006672784982056) (lf 132505178579089) (lf 132505178579089)) (node (lf 141303419363561) (lf 1153037514090479652) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 12550627467) (lf 774708756306296856) (lf 6789167522324991524902) (lf 12550627467)) (node (lf 138001260109995) (lf 139647641436224) (lf 138001260109995) (lf 138001260109995)) (node (lf 761931) (lf 100062001020980) (lf 761931) (lf 761931)) (node (lf 1153056760913395896) (lf 1071986467847127148) (lf 1153056760913395896) (lf 1153056760913395896))) (node (node (lf 31338833158153) (lf 954870334929666092) (lf 7674701316454277955634) (lf 31338833158153)) (node (lf 46734412161093) (lf 1080947480969248792) (lf 46734412161093) (lf 46734412161093)) (node (lf 1876069) (lf 7822338323837052616762) (lf 1876069) (lf 1876069)) (node (lf 3449251) (lf 9445795890026731372552) (lf 3449251) (lf 3449251))))) (node (node (node (node (lf 1204357) (lf 3408153) (lf 882795691481792524) (lf 1204357)) (node (lf 15637749897) (lf 6442876963) (lf 9445579743632896262200) (lf 15637749897)) (node (lf 6912860231) (lf 1080947480969347096) (lf 6912860231) (lf 6912860231)) (node (lf 15369543845) (lf 112158508154944) (lf 15369543845) (lf 15369543845))) (node (node (lf 7379382255801213173892) (lf 3375437) (lf 7231970431693979353102) (lf 7379382255801213173892)) (node (lf 16174620817) (lf 927853686511222860) (lf 9445804952201567518828) (lf 16174620817)) (node (lf 130306960629957) (lf 7379535385880762466334) (lf 130306960629957) (lf 130306960629957)) (node (lf 130307497500845) (lf 1044951121154342920) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 14295408773) (lf 3391869) (lf 9445498667844487168036) (lf 14295408773)) (node (lf 135801968418983) (lf 92368641196072) (lf 135801968418983) (lf 135801968418983)) (node (lf 134705007206597) (lf 1144006672785571880) (lf 134705007206597) (lf 134705007206597)) (node (lf 9224480056519836713138) (lf 1004403883919212594) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 6509813785) (lf 1144003925751349272) (lf 8560226090190170095654) (lf 6509813785)) (node (lf 11658900734477227950124) (lf 139647641436256) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 9224371956932425629850) (lf 112158508154932) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 114852675792889672658419772) (lf 6567779555349635563528) (lf 114852675792889672658419772) (lf 114852675792889672658419772)))) (node (node (node (lf 2483101701) (lf 3195179) (lf 1062942977795899404) (lf 2483101701)) (node (lf 33538124898341) (lf 1080971125167358006) (lf 7231979464182001549372) (lf 33538124898341)) (node (lf 99135754527527676485877828) (lf 927825092565123096) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13282160193960349040680) (lf 7600977402648716738632) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 9887797121270128132100) (lf 3359067) (lf 9445471637450629873684) (lf 9887797121270128132100)) (node (lf 1089971177395601554) (lf 1080980471888609364) (lf 1089971177395601554) (lf 1089971177395601554)) (node (lf 114912858267791) (lf 7527172388865490616350) (lf 114912858267791) (lf 114912858267791)) (node (lf 132507192090831) (lf 134154579509260) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 1253401) (lf 107212585435160) (lf 9002839860469435924516) (lf 1253401)) (node (lf 31339638497305) (lf 113259361976372) (lf 31339638497305) (lf 31339638497305)) (node (lf 1777875) (lf 918828887084367916) (lf 1777875) (lf 1777875)) (node (lf 7986798647) (lf 1062965522885083192) (lf 7986798647) (lf 7986798647))) (node (node (lf 55528894341157) (lf 918841536971112478) (lf 7674692304856976687146) (lf 55528894341157)) (node (lf 105015911309471) (lf 6346436649659320827928) (lf 105015911309471) (lf 105015911309471)) (node (lf 2089183) (lf 1080963973643763766) (lf 2089183) (lf 2089183)) (node (lf 140204310388927) (lf 9445498652451324379144) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617319431) (lf 3359031) (lf 855787287454646284) (lf 2617319431)) (node (lf 130304812884139) (lf 107214866972730) (lf 9003056046445689634876) (lf 130304812884139)) (node (lf 128107668971721) (lf 774706000816341022) (lf 128107668971721) (lf 128107668971721)) (node (lf 8855486620552901755048) (lf 954875277631717452) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 113810124972175) (lf 3178857) (lf 9445561709443177447444) (lf 113810124972175)) (node (lf 31339638464533) (lf 774702708455473176) (lf 31339638464533) (lf 31339638464533)) (node (lf 62127843418185) (lf 8855392005370522796062) (lf 62127843418185) (lf 62127843418185)) (node (lf 62129856913489) (lf 950357388916310052) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 972878684850667656) (lf 113259361976387) (lf 8560226089090658467876) (lf 972878684850667656)) (node (lf 94905178124558541550600218) (lf 900822189719748666) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 6510288981) (lf 9371864818334892130348) (lf 6510288981) (lf 6510288981)) (node (lf 17248985321) (lf 950373883738456132) (lf 17248985321) (lf 17248985321))) (node (node (lf 10847144912192639614982) (lf 107213658783784) (lf 7010591508201761865778) (lf 10847144912192639614982)) (node (lf 4362575929) (lf 7822194189957278826520) (lf 4362575929) (lf 4362575929)) (node (lf 1876131) (lf 1144014369366966326) (lf 1876131) (lf 1876131)) (node (lf 70926084087873) (lf 8707718961494147710984) (lf 70926084087873) (lf 70926084087873)))) (node (node (node (lf 79791760605869319544422404) (lf 3408193) (lf 1153051255569743884) (lf 79791760605869319544422404)) (node (lf 16040419495) (lf 13087244352) (lf 9445795919713545322558) (lf 16040419495)) (node (lf 15772278987) (lf 918821190502875166) (lf 15772278987) (lf 15772278987)) (node (lf 1941613) (lf 1144030862041382996) (lf 1941613) (lf 1941613))) (node (node (lf 10134659219) (lf 3342703) (lf 6567788577942053109796) (lf 10134659219)) (node (lf 65424767508519) (lf 819742003264143390) (lf 65424767508519) (lf 65424767508519)) (node (lf 8855378520966094717072) (lf 954855485616947240) (lf 8855378520966094717072) (lf 8855378520966094717072)) (node (lf 141303419347177) (lf 1062965521677123622) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 14765211796) (lf 819744752580083736) (lf 7010564480006927826982) (lf 14765211796)) (node (lf 9224227824150619963546) (lf 1080973871396290632) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 1007643) (lf 918836583665713204) (lf 1007643) (lf 1007643)) (node (lf 2056315) (lf 1153055659186454644) (lf 2056315) (lf 2056315))) (node (node (lf 11342766245) (lf 94568939749420) (lf 9445588747533616136242) (lf 11342766245)) (node (lf 97926681115943859833552900) (lf 7379517368183718068248) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 7047258149) (lf 954865383906115642) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 828740400519954444) (lf 3293449) (lf 3293449))))) (node (node (node (node (lf 1204359) (lf 3195173) (lf 1071946878649925644) (lf 1204359)) (node (lf 10994520700901422022666) (lf 131954482479156) (lf 8707746009480191049784) (lf 10994520700901422022666)) (node (lf 15503843527) (lf 7600959361861928157208) (lf 15503843527) (lf 15503843527)) (node (lf 7047274535) (lf 1080977167783411776) (lf 7047274535) (lf 7047274535))) (node (node (lf 7379454317793767399556) (lf 3440975) (lf 9445579720543152078862) (lf 7379454317793767399556)) (node (lf 63225878470707) (lf 1080976071694614604) (lf 63225878470707) (lf 63225878470707)) (node (lf 1062970472298815690) (lf 837756398552432670) (lf 1062970472298815690) (lf 1062970472298815690)) (node (lf 1080994218401956012) (lf 116008409006092) (lf 1080994218401956012) (lf 1080994218401956012))) (node (node (lf 3691192343) (lf 3506557) (lf 7231925407792333471780) (lf 3691192343)) (node (lf 9076626847213796245654) (lf 819749699845537836) (lf 9076626847213796245654) (lf 9076626847213796245654)) (node (lf 8117540287063797563540) (lf 954857684640104492) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 64329148440629) (lf 950367285460631602) (lf 64329148440629) (lf 64329148440629))) (node (node (lf 303139) (lf 774708756708950046) (lf 6789203553321033809962) (lf 303139)) (node (lf 35738356244535) (lf 6198817661073102192664) (lf 35738356244535) (lf 35738356244535)) (node (lf 8389402717) (lf 131948912312372) (lf 8389402717) (lf 8389402717)) (node (lf 114852675792886373586534460) (lf 7674584199774221926408) (lf 114852675792886373586534460) (lf 114852675792886373586534460)))) (node (node (node (lf 4630618117) (lf 3326251) (lf 828760191729549324) (lf 4630618117)) (node (lf 59927477723179) (lf 1144021519950659638) (lf 9445588753031174275132) (lf 59927477723179)) (node (lf 99135754527527676485861384) (lf 1080947480969609240) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 13282160193960214593576) (lf 918844283468480584) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 9961593097067773902854) (lf 3375457) (lf 6789203541226405904404) (lf 9961593097067773902854)) (node (lf 31339638579237) (lf 131952334995552) (lf 31339638579237) (lf 31339638579237)) (node (lf 8191291231262545068174) (lf 8855337962174994251806) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 16175194319) (lf 950362884998135822) (lf 16175194319) (lf 16175194319))) (node (node (lf 3825410057) (lf 10939924532) (lf 7674692301558441803812) (lf 3825410057)) (node (lf 12416639145) (lf 139647641436212) (lf 12416639145) (lf 12416639145)) (node (lf 1777815) (lf 1080958476085624876) (lf 1777815) (lf 1777815)) (node (lf 2023607) (lf 1153037515432656952) (lf 2023607) (lf 2023607))) (node (node (lf 88255274414891845003001860) (lf 89620801650718) (lf 9445579735936314867754) (lf 88255274414891845003001860)) (node (lf 140200551866527) (lf 7379454317788934766616) (lf 140200551866527) (lf 140200551866527)) (node (lf 106390194929471084095537232) (lf 900819987475267638) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (node (lf 9445881518900173848766) (lf 6936804508817045258248) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 11208302727) (lf 3178809) (lf 1062952873400696844) (lf 11208302727)) (node (lf 130304812884133) (lf 112161125400640) (lf 9445795918614033694780) (lf 130304812884133)) (node (lf 8560262142083443769540) (lf 7379472335485979164702) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 7315742763) (lf 112158508318796) (lf 7315742763) (lf 7315742763))) (node (node (lf 13892706443) (lf 3309929) (lf 9002857866071852417044) (lf 13892706443)) (node (lf 64325524299813) (lf 83572547911704) (lf 64325524299813) (lf 64325524299813)) (node (lf 114912858317001) (lf 1144001175227203614) (lf 114912858317001) (lf 114912858317001)) (node (lf 70926084186193) (lf 950362886474530852) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 1302683) (lf 13087408224) (lf 8707908128071660404772) (lf 1302683)) (node (lf 138001528627387) (lf 1144016569598197818) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510288921) (lf 1080958476085887020) (lf 6510288921) (lf 6510288921)) (node (lf 16443580601) (lf 1153037516237963332) (lf 16443580601) (lf 16443580601))) (node (node (lf 8486322021408760414342) (lf 878301994438541356) (lf 9002839868166017318962) (lf 8486322021408760414342)) (node (lf 11806492703664705601592) (lf 819738698689445912) (lf 11806492703664705601592) (lf 11806492703664705601592)) (node (lf 1892515) (lf 954865381221597242) (lf 1892515) (lf 1892515)) (node (lf 3187075) (lf 8560226073697495678984) (lf 3187075) (lf 3187075)))) (node (node (node (lf 110510650499207) (lf 3547567) (lf 6567779558648170446862) (lf 110510650499207)) (node (lf 16040386703) (lf 918844288233209928) (lf 9445777908613570691140) (lf 16040386703)) (node (lf 1679437) (lf 1080950779504132126) (lf 1679437) (lf 1679437)) (node (lf 68727060930637) (lf 1144046255204171888) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 12013756563) (lf 3457393) (lf 8707610890496253411364) (lf 12013756563)) (node (lf 93696104730989123407855638) (lf 918821195066474526) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 696403) (lf 1144006672785080360) (lf 696403) (lf 696403)) (node (lf 16175177937) (lf 950362886877184042) (lf 16175177937) (lf 16175177937))) (node (node (lf 14765490324) (lf 89620398735384) (lf 6936804525309719674918) (lf 14765490324)) (node (lf 35738222026805) (lf 112159850496076) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810635) (lf 112155286831156) (lf 1810635) (lf 1810635)) (node (lf 8523833403) (lf 828737101985054728) (lf 8523833403) (lf 8523833403))) (node (node (lf 11342766217) (lf 100066497314868) (lf 9445669812326908952626) (lf 11342766217)) (node (lf 125908377215173) (lf 8855256894083166552088) (lf 125908377215173) (lf 125908377215173)) (node (lf 7852564549) (lf 1080966173472718906) (lf 7852564549) (lf 7852564549)) (node (lf 3244301) (lf 765693303332175884) (lf 3244301) (lf 3244301)))))))
set_option maxRecDepth 524288 in
private def p39267 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x23b446686cd0c3e17cc0d08e930c221a7432c86630cd217347f18fb50e161b5497387a70d6611b425652f589463e3c23f92f51fb60f8402183f6a5eb128c74883e700a2185c20685a70aca1482963c5090a163f6c483c3e700a2185c20648dd8a2e17cc2518f8f034e23643f189070e56142c96348119f56128c7c78517261a4c9c0f0820b1fbe17cc30f88110a12142c7ed83e700a2185c20684270c7623743f4886125e920467d58517034e2044963cfdb00a24b1a408d32704163f7c30f85f303c206842518f8f00864cac366863711ae23643ef87e310522044234800b02154cae2518f8f00864c9c1058fdf0c3e145c0f081a126524caa97ad2f51f814cae1f085f31102235c48283f70c6e1cac23f9330a64f128c7c78517261a3f049848fdb07c217fc021850b264e3f7c30f81eb26561cac99788290fbe220446b83f70c6e11fc36693318cfe1a7c7f0532f9f8207ac30f932d83420742995c1eb0c3e068448293298fbe20a40e853278a2e4c7e0d3860b03894c562d4852490bf244441a47298342128c7c78517261a3f0407a870d05e20a9442287df120a217c9848fdb0bfe142c394485f8a2e4c347e082f103421c342518f8f01ea0a9442287df10be078497ad2a10675128e28b81a7009a128c7f0861103954bce4158d6d9226211a251c4a31f0924262b38156894719dc0268517261a069c4848fb50396070c25192f70ba6182c30b861503ee09247ed849d1f96122497a8fc11f563ee41788d6d0e7e0c7c29f877092130904251c677009a145c9868fc1034e072c0e185d30c16185c30a81f71fb63f9424489091f96127468e82c31f7203ec94d82b90e7e0d643b8853f06411276251857f093924263c982d51a45145e0d3823504b609641278fe11f963e147da865f01464c549798fdb07ce185c0e481e103ee081c1058fab1f823f7c30f85171f1e4c7c484840d0fd64c6a484c5f107ce142428d8fe50f260b54395890712121f8c3f388d911ce18ec345842708fe102a98dc3e72636103a98fc1a301e603ec7dc834d05e2089441c890d057a2124150531b805e16ac23a849e8fd7007c20e81190ad6119a28bcfdf0be23f041f3865f1f0a3f2c11a810300760b4c98d931f1f721fac23f840b081e158c28b8467083a4b140be47eb8e22028c32f81a3016e1fec40087df0fd620d447482250d160d1c1c182b90e6235fc07f85a702f94c7e7f287931f1e00ec051865f046a3a4498f93258d1602dc991c8e9264322f4400531f87ce11fc205840f0ac64c762d48520a63700ec1f380a303460d3407a8225106a1f7c3fd880f016e042c23f8509081d4bbe9778834a6331ffc98bc90d11094bce7c2803f04b63f8424485fb07c209647e5824f1f6a4c54051865f034608d40d393170392174c30a8fe50f261a2c47188e70fbe1f9c41a8885044a0fdc1a3834d0a163ee49798f8ea62f3e1401f825b1fc2122412c824f1f6a028c11a81a703ee082c7d58fdf0c3e4c5c977c7df25dd4c5e7f08f850bf60f84051865f03463f2c41a88cd044a17341a3834d0e123ee415c80fb01fe05d298ac0a30cbe068c11a81a7002e00c4028804d1fb63e3c1f085fb091202dc3fd87ff0fbe1f9c41a8885044a0fdc1a3834d0a163ee47f293138e220ae2986c207034e4c247ed930d038a4c3e0268f8f1f0a00c400b83e1034e174c2f7860b0c2218547ef8fe11fca122428583f7110222143ef87e7105223343ff930f1f6a4c460518241016d4c3e134826704c63f8c7c68fab0cb6187402c81a10b9a075c38682ed056e3ee2986c2072617069c0e15309834e014430b81c6a60f239c982c90d10414c0e2fe804103814c0633980ab04654bfe07d92fb8e220d8415c52f7a5ee3e3c97d8fc1040e07140e185d10c2a00547f28233059e0b847dc92fd86c23f2a97dc2d305820b6c7e58fb91fca0d8430a92f98e220ae400b81caa5ef01340e181cb040e174c30a8fc11fca0b541618fcb1f724bd61b092f381f60ae2978c6690d414bbe3fd80b6a5db1f9c46885cca5d71a2441a891111c51a8e1ac82b3056a005c2e981ca8d3f1a7c2e886a2a5d3097434d52e7834601640e9481b924a206a972cf9f1f960b747c75267a4ce4a241e79248a5c34b9497084d709922e1a972d2e116ee13345b952e3835a05840b282b8a5c32df45c084d116e14b7e02b861f03a54b760788f9f1f1a3ed47c28fd50472060c57952db8156165a96cc0a70b2d224e4808892a5af033c96952d5823205da969c15f03154ae62da92b888a306840cf81a321e9110e22884430aa54b461bc92cf8f121e1c2f652cd82d200ba234c61f03a9118e234853b08c54b2e1f3851b0c26103a964c1a7258f185c0e5466d8cda19ac2cb52c582c2058c01752c38ad6055a960c8c10c7f2464454463d8c7e170431e52bf82d202b295ec91911814aee2da841908e2137c25f52b98832130a95bc7850f79228e3c28715057105661a0856d02ad053e0ac853f029d0dce441891311450dc61b9859506e14ad632f8686a567187433086aca56304ac0b38192a55f05ac0c652ad864e0e7c14e82fea557047c0838140a5530a741bf82e8a54f1b5c3699252a54b057c0c652a3873e0a748f752a19f1e04ec7e0529f809a072a94ec1a30696088294dc0fb056d3e760cf81bc9f073e7401e80371f053e7680b80331f39) (ReplayFast.packedGroup 6 0x1d94393878f1fcd4d3e1f0850b07e94d2e1d0839f18dd4a76330929ca6931f9c0de534181f606b40e18f9f033e4a6c15c82ed068e0d840e78fb510560bd410f533d83863e7c3008fe503863e7c2fb886aa673070c7cf87e7807a3e123f1c8351052088410f85c70012074a343d2c7081d0c5605181c31f3e3f540cf83150446087c32f834b26823f8218ac81d03863e7c01e819f10721f9c42483151f561a1c0e081b90c0217dc0f193391fc91a1e41c87e710920c547d588370fc620ac4718881103a070c7cf803d1faa3a4474a86871fc2197c2fe8f9d03c2078c0f38fc11fbe4cf47f282cd05c6203c7dc8f8f1fb60f9c304804f0eaa1d947f3878d0d1611fc2058443060a05141a2533d9f56070c7cf881d007a17f499e8f9ca687078c99d468783863e7c0cf86871fca4d0c7ce85c10bee07447ef82f326754d0e0e18f9f267b078c0f3933990d63f02347c5630aa51a1e0e193431f3d0c56440881d043a070c7cf803d1faa3a4474a81a90d0e3f7c31493391f720c5499e8f9d03c21a3c7ed93491fc24d2c7f282d905c63f047c7830303be4a6c03380690e264d363b48552a6973f6c0f087110df618141f08657084e0fd42848730a6930f840e18f9f103a00f47ce81e111c6220432f88d50912203c36683f31fca109c9a3c6070cad1a3e0d481c31f3e1a3c13093471fca1d7c7e082d71f1e03ec1cc9312a68f182431481a903863e7c7488e9505b20b8c7e08f8f0606077c94d828900ce1c4c9a2c4430cad1a3e0e18f9f0d1e3f949a1c2df268309747e5533f8dd6195a347c60903861a3c7cf533d83863e7c2f786010c063f947ed868f8e221cc43af851b1f820b5c7c743158c5206a40e18f9f033e3a4474a81c1037217bc2fe86010c0607847f08fe51fb61c441f385ed0d1e195c3a68443062a019c0ef53398d0e3f7c40e81c31f3e00f40cf834f267207042e2860105463f94177933b8ebe3f0299cc6871fbe070c7cf82bf059a3f0499bc75f1fc91a1e471881d03863e7c01e819f0bee3e740e081e103e23f04993825d1fc21a1c367932f84de3f8a343c65f0352070c7cf8e911d2a1a2434388d508fe3f6c9978fb906060d142b693331fca0b8c3c68f8f1fce4a6c0a287530bb6154c99ac06903bd4cce18181a90e221d3c15b801f01fa077c998c62d0aa54cbe0e18f9f05960b347c78fe52657013c96553278352070c7cf8fcb25ca0b1416f8fb91fca0c0c3bac71125351db63b6853d0ee9236e48688daa62b198c34d416d82de05b4017530f834620a441a81d30012088a3fec9130ff94c3641c87ef25cd4bf63308fe28fbb1f7400852fb8cd21a6a97cc1a105e20a8a3f0c7e100214bde3888fe4a5eb3f943c98396a5df068417981d1039e188402c8fe304f23e32975c3e10bfe142c1fb529f834e4a7a963c4970922165a422c91110890e4e1a583929d27164424f41c9834e182c0e44e8f834e07226cac3e7081d347e311865691ab197c0d180a309122352482c8351222220246ec615038b069c0e248d5a5d6088a44fd2ef0445221e07d93128fdb1fb44754871922220a2435c75f1fbd20460d380510c2e0722407c5f907c200fc24483f70e4a1a2a150c2a110511fbe3f3882c8fd317343f688d489770fa403284bb0c5610923efd2fd1f691ace32f82208cdf1a6428bc6650cce165a251c1730b2d072e0d386150e22072c00b82b685431f7c46b86368387069c28b930d1f82128c7c782a105824bdc16d81c31f723ed47f281e103ee082c38881a30c2a3eac7ef81cb0c3e005c98982b71f0a0d1c17681d10e560bde41582f5922620da150c2a103ee070e28b93091fb6069c0e2930f03850a862518f8f0a2e4c347e081a71f56068417a8fe50c2a0bdc7ea82f30d663f2c0e281cb03c2082c00a801700a23f7c7c2861f0cde074441587e3106e211c3958fb505424bec7dc42a181ea0a82395c0a3044e1964330865f1fc63f84376869a8cdf3f6c7c2834726263ee41a78fb5046619a4337828d1fc212747f184890d9e3652359c2f71faa0bd47f286150a2e069c359834706924be47dc46b38a2e3eac17b8fd50d663ed49868fc107960bcc17a8fe50c2a06847c2826904ce3f8c7c6862100b2075c414882d0fbe1f9c435887107260ecc12487a31fc23f9c33486fd0d351ca60b283748d67145c9868fc105ee3f541e58fab03420d2c7c280a3047a0e4c10f86a390be21aa217c1a703950bde17a8fe50c2a3eac0d084a31f1e145c9868fc1034e0bdc7e581cb073600c41a383591f7203d417882a1108a1f7c40792a102110bde17b842f04ca3ed2217c23d1f090bde2518517261a4a840a78bc885eb3eac0d08517261a3f040d387291f72204417682f31faa0bdc7e582f51fbe082c30581c700623e1413282731f6a3f8c330823d014602bc111842990be1fea17ac5170e523ee4176930d1f820bcc7ea82f71f96128c17a87930f1e3f847f386110dfa1a6c3348fb51f823e14950814f047a0f5c5e742f58a2e4c347e081eb0c3e17cc2518f8f11ba18ec21392c70e5624143ef882905e90bde0d386a285eb145c9868fc10be6128c7c781eb0c3e237431d8427258e1cac48587e9110e18dc17b82f505e61c647498e8f1d224bd43858fdb07c2010c217842907ee14d445a87ef113e24a498a86b31a3e1a0c7f0470b87ce014430b840a8d67)) (q (ReplayFast.packedGroup 6 0x3eac1808fd51f960bb40e18f9f033e3474488881d26722214343c6870c02204a691c60f06da0dbc33492c70d41221628c88848d1714647e5810906063eac1808fd505da070c7cf819f0c0601143458fb5046e221440e89111a3b20a441a9358910b3f2c0e188851f3d23ae0e18f9f046e067c94e9351043d1a2e08483031f560c042078519055e0bb41ca81c31f3e01143018fcb033e09a41338fe326663e34310805903ae20a4488881d037a07840788298881f14647e5810906063eac1808fd5055e0aac183830505da06b40e18f9f033e3f842fe824511d620744108911121a20a441a88e70ffe4d647c28fb525ee103c7ed849d091234dc68e8269071a3f8c32d868a881f070c7cf8f85007a3f2c7f0824505da0f9c691822f081d348e7e581c31f3e3f84122851b1fca0b7c69152f783863e7c0cf810905da14647e58fe1048a23ac40e8911106a0c0c7d583011faa20a49ac8fb504520aba96ec5c703ad103e0e18f9f033e013c0178053081e075c304861f1fbd22160cf888491d714647e581c31f3e09142fe819f1f0a00f4442c1c10d0e0b7c409d3371fbd1f7e1f0848907ed1466157834706c23ed428c81c31f3e067c7c2803d26da200410f4519855e0e569b98f8482130abc0e18f9f072a3f84084824504761f7a084c3951fc2070c7cf810926ee3f9430082af068e06b40cf8e911d2a3e1401e937910263f2c1b0835906ca0adc7da85d30bce1c4c32f80a3044a4d9c41c883f106a0b8c486887312223e3c410888511d60c540de880f03c23f6c1a2804f0ada05142a992af25ba0194017931b014e14642cb481383863e7c7c2803d072a3f8408493771fca18041578347033e4bdc3c988129a471e4c6915379872a3f840e18f9f02124ddc7f28601055e0d1c0cf836306da3f2c7da92f70cbe0704110937590be20721cac2af26ea05941ca5377835a1c4415b537582124dc60d68715056d0e5608482af03863e7c7488e95072a11fc9638fdb1f0a180c022936d26e64dc2444c8bd11114dce0e18f9f0472090c3ef5371868e070c7cf819f016e1ffc3fd890d1222208441a81c125ee3f2c1b0821f1f694db605180a11f6a099c7c64395855e0d1c1ca823504ba094c1bb8fb51f0a028c9b69326a5ef06b40e18f9f05be4bdc15b536f8c0a1a629b6c1c31f3e00f4400c83d117a2004057533d90e22072999cfe31faa070c7cf8e950df61bf41468fdf1fce4adc0f383cf0f4633fa993c1c31f3e067c13992fd04411a1e0e18f9f0bee067c34352f5835a174c15b481383822084486886d072d1a1e0e081bd264e4daa1cac109035a0adc158c5d30bc21a82084c2af03863e7c08493611f960d847da810b84723e12084c1c301f63e3c15782b101fe03cc0168017035a4ccc97283951fc204247f2860d03863e7c020819f26dd04260e18f9f0082067c30081c1104623cc409810b021214242858687026e3f6c33283450c1e10342f68569042a106c233439581f6070c99992e51f963e3c15783471f3e067c9818821121a21b497a80fb03864ccc9728f9f033e3e3c9818821121a21b44738fcb03863e7c2fe82af068e1d7c3ad8fdf1fce1b6c3c88395256a0f3c7da836b1fa94cce0e18f9f01f63e3c02082af056203fc1a3819f1d223a5499e836106ca3ed49b382e31fca4da47f086b31072243441081bd03c21d7c3b08fdf26664dae0f38faaa6d3097430687310ec216a428f8597258e199c350536783863e7c0cf81c1103a244441a8221043e19849a8c0a51fc609d47c646879d223a54284850b1fb6183c343532983fa077a485c65f01460c5442f8222855f4d8c0e18f9f033e4d9c17683031f564ce41578fdf0bee187c0f381bd26522072157d337055e4ce49b38301060e0c149b181ad03863e7c7488e950c020b7c1718fcb1f1e05cc0b880fb1f0a0ae42e985db0bc2179c38a859712163f6c1f09351084e4da423f849d08ea0fcc12e888b046621cc7da8803014602ba9b4c7191d223a541a085690aa6147420c8119002a11f29a8cfdb1f0a08547ea8e950cae1d9437886fb1fce1eec7f18fe1093a1e8c3c684891cc9242e10a8fd51d223a54221804f0816195c3b292c70de23f9c3dd8fe11fc60f543c687278f4638d2157d36706063eac1769363035a070c7cf819f055e0ae49898fe50c021c9c3f3c7e703811c9e0e18f9f033e2074488882926d2208c479890b03863e7c300870926a23f2c3b287271fce1e341cd825d1fc10abe9b383031f560c1c18282ed26c6070c7cf819f002e00b407980fb055e3e3c020936b1fca4db49b7c7310a12042c40988f310464cf40e0536d83863e7c0cf85ef0c0e07047ef881d0c3e079c994536b83863e7c020819f0c02070440e88211046244448688f310521ffc409810b0a12142c7ed840f0c124da67ef861f03ce0742207c1c31f3e067c7488e95081e103423f84431fbe079c2348009016e3e129b3d363035a070c7cf819f056a0acc2e985e70e22005c07980fb1fca3e3c300804105c6070440f8823122623cc46c881302160424284850b026e3f6c1a2840d03c208540fe84271fbe3eac9b2c61f0c754d8e11a936107363f2a9b0c1c31f3e4d7e1218f84a6bb099c7f18f8d0c424d6e02c81d6a6b30d2c110821f0b8e00240eb53578cbe1a2a9aac41d005d4d4e05180b6a6a31c240e18f9f0c02) (q (ReplayFast.packedGroup 6 0x3e7c0cf93390c1a0e4c7ef82af1f9609741ca8fb5069e0f2c7d5826f04da3f8c7c680a5044e20e441b890d1226208447785c31fce11a40f8872b8eb63f022e1c7a30daa1aaa234c1c31f3e067c08581bc8797001c7ea81091f7218341c98fdf26720abc7e5825d072a3ed41a781c31f3e067c17c81e703a220ac48988370e563e121cac0071faa04247dc81c31f3e067c133826304d219a47c68fab1fc61a6c02c82f903ce1b3437e84691fce20b43d1890d11e21aaa157c0071faa04247dc81c31f3e067c16282af046e3ed413382631f1a3eac02c82f903ce11a499e81be87274ce40e18f9f07263f2c9af82af82123ee40e18f9f058a001c7ea8349033e070440e8911105220d411082af1f6a3eac13382f926b63e321c9c6fb0c1a4ce40038fd502123ee40e18f9f033e097434d86691f6a0d3c7c282390e5620e4486882103820ace15f933a836b075c0048226800f070c7cf82651f6a042c003890d10720e4a003c2b302123ee40e18f9f104223440da826b04e63eac7f181e303ce19843108fc11fbe4cdc0cf82cd0e1a001c0e041b590920acc0848fb903863e7c0cf85c50bfa06cc7f081b51f1e03d41538347069a0c5c7e541b583863e7c3008fe50c063f6c15981b50b86067c02792cb08fe3e14051889e85670acc0848fb903863e7c0cf82651f6a0f2c7f085fd0cbe08ec1ca8775053a1f8c48688390446000c00481bd267a073a3f1c19f104220b40de8001039d1dd60e18f9f047617f40cf87e3122220749a443cb87963f2c1328fb503863e7c0cf8317068e09c41398f8d1fc602943308621261a089a1e5c2651f6a04247dc81c31f3e0b1411b839584ca3ed40e18f9f06964d4440e8f8d12220a044428fe2862f09741cd4007800e173212bc257073506ee30686a0821304247e081c31f3e06ec18b82d112160d647e5431783863e7c7c2803d062e06ec0cf8395068e0dac9b98fb5037220744888835264d0e561e583951f690f2e13281ba872b06ec18b93591f964d841a5881d122220d41c9c27325fa070c7cf819f04e2088c0528f8c862f06ec0848fc103863e7c0f182b384d63eaa0ddc2b3072a06ea157c26311d63ed20ddc2af03760c5c0848fc1035a070c7cf87751a3634641968ce4862f06ec1598fd5055e04247e081c31f3e3a5418b8d1b19ca0f2c19c81e31f962f247d5836506c604a439f826d032609bc62b87c10752349218bc2b303763f5415781091f82070c7cf8e9505b20b447f28fcb06ca0f4467381e303e23eac7ef83170eae1eec7f38d430f464cba0ddc2b3068e04247e081c31f3e067c7488e9503c20e4c7da81bb1f561f8c488881d06960b5c16c82d11f1e3f947e5933906ca0d8c0de86030bfa3f6c7f0804f258e4b2a0ddc1e107263ed4159834702123f040d681c31f3e067c1008fdf0bee07641378fe30cc2088441c890d104206ec3bac2d705b21dd47c7439385663f5415781091f82070c7cf83611f960b441e58d1a85673f5415993591f96242c0f0936106962084486886d02123f041e581c30fce086c13183931f691f9e0f082011f561f9c9ac8fca8fcf04247e082f31216070c7cf819f26c20d2c40e8911105234749778fb485670acc0848fc103863e7c0f88fdf055e3a4474a87e71fc21bec30289ce99d716ac24d49cf8d361a7c2f086670cca16ac97185968d53178434d42b383863e7c1598fb502164d9a159c1091f8214640d682af26020acc485810903863e7c4158913119e2ee495080fb110e0ae47f287090e2a1c4c30089cf03863e7c0cf8e9504c6099c1348fab1fc613043108ceb0f8217343548ceea6cf242c1578ce4856704240d6814f01f60acc0acc12902b14d762a88154a6b30abc1cd53418ada4cce39d87708fcf070c7cf85fd121604247e0819f03c63eac1368f8d2666098c7da865f014a088c41c890d10421f9a999c1c31f3e4c3e1238f84921704247e081c31f3e0b5c16c8f8f1fca221e0d68886910b1984442468b8cc2348a157d3331f5609b47c6868b1f6a02949998fab12163f2c13582ae8697070c7cf819f261d0abe11a81c31f3e067c7ea834b043e0abc41a490ba6663eac3458fb504d6242a999c68b1f6a08d40848fc103863e7c0f1933304e23e34052805926a20b5c16c82d11f1e3f947e5871126814d4602c819f26a2074c2e085c703764dd46915351833e20a441589111226207441b81bb0b86348a999c1c31f3e078c11a819f1faa0bcc4858fcb05a23474488881d261f4ce40dc490b846a070c7cf819f04ba3f844858f84a5ef018c2a947758eea3f92972c0fb253b06b41594d23814a088a442c621261d204e2b486550ee11a2e11a81091f82070c7cf819f04a2094c7e58fe11f0a0b442fe803d0382207448888290a311a1e3ab8fde8a33070c7cf826304ca3eac7ea81e325dd103e08c83158b5205ea157c911062a3e12084c51902120c0c7d583011faa0abc176840f072a1a2c7da81c31f3e067c343881d122220a4134935c8d0f070c7cf8f8f00824b940cf86868d17070c7cf8f8f00824b947e5819f046e3474488881d0d0f1a1c0e0440f8a323f2c08483031f560c047ea82ed03863e7c0cf840f0d1608d41298fb51f0a347448883148d17103c28c8fcb055e070c7cf8e911d2a1a2c7ed8d231f6a08dc74a8e91055e1464207868b1fb6348c7da81090606) (ReplayFast.packedGroup 6 0x34d495d8d38821716dc085536383ea3e927d6c54f02a122be46488ae9f473fa47d181e71f59226e492889aa6c31dac7c783ca8a3b140428e41b58a0206d29afc3fb093923fe48088fea6b714fc2a8876ea6b31cf4320876aa6a3154c3b5865108490a9e1df85b7054d4d362dc82a6a55f16e4957534990ae22fa9a1c4e525710c6e3ba887686330c642a8831aa67f0e1c3cc533b822604a42b381528b9716e42e5410b8772042a99cc08f25854cde9628176a66b021403e802ea663057442cc2ff06aa2164432c91910c94cbe27f83ef0a194c9e3bc882890af249442b482d8b5220b298ec6c3261d21be437814e916724944598534a61f1d043a285eca5fb140498e487d90fe21f2450c90111414bee2a68464a5e716e41df92aea5df157426d85bea5bb14142cb52d78c52195a965c04700fa4af6962817aa543036c0174fe589d2130a7f1c0d925753f062dc815f1f813f561ce8fc181aa063a674c2df2255216e487885a99cf243c40c4c498e7a1ce42f64b0d99ce2c34624819919d13ee649189251f710e4e1c989229f7321d41ef4fb58b7204945dbc0d525a52c366748ce7161a066c5db4b0d82be16e4092818b01aa2c327d5c7830f0217b27c7c5050f021c5a7c6c6050cad3e162db8785077e1f0274ac0d7097d148628085a70a41349628085208a3b0fe428e4d1d8b56138c238849a9a33181434d4cef88d61282672c5010a39273e46488c6922f198c3758006921716dc1e386bd0f7d027e20e8552813b0274009809e879719241e548ef8c46181499f48eb8d861b1c2f648d1820e1442455c77d07061e6244fc56d02a5221619582fe90df01f4436c08525890ece2b683b290d7057c0bd485d825e4b5a425c1690192062a28cc5190a21212643f885c855f0e3415748478ad219443b9483b917e20de4928922906b16c439a83a70f4d20b60898178905316c439a83b10f4d20862b98798902f0d143b947e78e6a0e9c2e247e38222043401747759232245a395c8ab0f32243c48d46b5853a0ba2359c43f0d0f22a448c888e8c5b0a741aa461b921e22aa2e5c3b702624aba2e2c5b10ef21f2415787a70b87245c48c89268a3322a448c881688f704940a944698c461ee21e9d2bd122d0f2e39d85b70c8217b43c186b50f710ece0948152872b1404397866d0bd90e4e4928874856704a43a3831c855f1f24154c7790f310a9e09292ae854711ec2cb42218aca1dba0dec045037907462b185a90a3d06d62d383f90a3d06ce03a882912221fc2085c78502131d1c3dd4069835218b499a400f8e7a4cc2006c5e10bca03fc15c40078c0a1a72002c0071faa04247dc81c31f3e067c0068fe5059a1804386800f068e0d3c7da826704c609a47c68fab1fc6016417c862103ae20a441589111226207442382a5000a4d8c0e0400f82123ee40068fe50e1a070c7cf8601059a001c7ea819f1d223a540858fb503663eac0d4826f04da0acc7f18f8d014a089c41c890d1092234415182a705da0bbc0078fc10b9a186c30e93291fbe01a40338755269906ce0858fb502123ee40068fe50e1a070c7cf82cd000e3f540cf82f90546212c479882f107606cc7c682751fc6198431081b48367029402c92dd044d042e0848fb9001a3f9438681c31f3e0b340038fd5033e099c13182691f1a3eac7f182f900b2188415192f303ad00360e18f9f001a0abc2f785fd0bee3f847ef86fb0216094c97d410b801a0abc0038fd502123ee40e18f9f1f6a0d3c1548f8d04da3eac08582f9107224340d9410b800e3f540848fb9069e070c7cf800d033e042c11041b38b8a17040cf882d109207440d982a28553001c7ea81091f723ed41a782a91fc6070c7cf800d055e17dc7ef819f014a089c41c88370ebe1d5c48689131f823f9c416886f0f460eca154c00d055e17040038fd502123ee40e18f9f033e09a413782751f6a3eac7c6834f05f2016405281d705ee089a006c0071faa04247dc81c31f3e067c32c85c705663eac17c800d1fc609a413a83931f6a3e347f0834f00b2029430686ed03ae20ac4898837043e095e11a869a801b04247dc80071faa198432d8fb51fc200341a3834904ae3f2a006c1c31f3e067c1598fab0b8e04247dc80071faa0be43308fb504ce3e3402c81d71056244c423882912221fec32d8fe10c1a4ce412985cb0cb20aa400686a11f0a0d2e23f80b08567098c13792fd1f690abe0038fd502123ee415782b305f20bbc7d58fc104de3f8c30e886a8567001c7ea81091f72070c7cf819f05663f8c134826f04ea3ed47d58f8d069e187c02c80a51fbe089c41c890d105a4d0c0e742b38b92001c7ea81091f72070c7cf819f0c4218747d58fdf04c609b47da8f8d069e02941138839121a212415982a2855f0abc7f0839306963f8a1c9c0071faa04247dc81c31f3e067c134826f04ea3ed47d58f8d07960be402c88390fde075a1a5c2af1fc2001c7ea81091f72070c7cf819f0726244c40f883707963ed413382631f1a3eac02c82f903ae20b448688f1072a3f9c0e18f9f261e098c7d5872b02123ee40e18f9f057e078c1a543cb833e0d3c11d86b28767001c7ea81091f720bbc28c83d31f6a0d3c1d94393855e3f840038fd511de0e4c7f383958f461b4435543938d0e23641578fe10d9e070c7cf875b0c6e07c47e042af800e3f540848fb90386)))) (q (q (ReplayFast.packedGroup 6 0x16c43d341858b6606123d4c5b10f511e962d887a4896316bc25844ab8b5e12aa257c5af095d06fe0cf81be8373067c0dc486990fe21a242ac87f10a915e646485788023243400847f5921a1fd245ac91311691f8648987e09107244c441481f9226207a45ec91311c9210e48088428a6b243c29a4851921e21423f2c9190fc9226648c8898909f246442748419232210244ac9251129218e492886290e721cc47b48bb90e62382445c8731115202e45e880a8fef22f43fb486191e621822e6c9110b991f7648887dc917324444764805922220122e6c8cd0b9922de46985cc916b233c2e64579917615e244ac8b70af11f9645c85788a6b22d429a446f912a11ba008c7e500214bbe30f81d583420752975c5ad25dd4b4e38880fd060a0ada28ec5630b4e147295bc15f256304940c647ab8b621eaa234c5b708d14aae2b69380a53715ac9c443b386820eca0e8c50103a1488e02192ea8d17068c345485d8b7221727cfc5b925a53e3e0d69312976f16dc95b48a3835a228a203c3e7080d10361f3840c8e2f141438b41018a0e04020e3c1a7038d077e0d481de8a4b1404292451f8a02147a291c5010a4511f61f5847c88130f9c204440b87ce102a25fc5b5097d10961f48424846706ac11944c18b6a130225ec5b50979130e2da84c2898b16d426247c18b6e1f023dcc5b70f711ef62db87bc9247070c7cf42b9835a0ae215dc1ad05750ade0d682b6856b06b415a48c7835a4a6a0c8c5b90321062e2dc818a831b16e40c647bb8b6e1eea3dfc5b70f7d22a63a08f8e912306ac98048198b724ac22ddc02f0fc6048c0a84519811e03c406580d10fc64f142c992c507fa126a21ecd3f09a64d9c06c8d38831f2f3c5868d3d087a065c62e8b23031e20642dd88911a4e0cc428c4891a752224228ccb0d115234d403785b91a4e146429f8bb68a3335043e1855f0f8e4e6c6a18d3b0e7613fc3b78d1b0e324aac08385189033063c5e78d3d032e31745918b0d1032231a468c5690ca21dc2463c5b910ba057c5e78b0d11a2248c4238d3500de231a491c5b90aa22eda468c5b911a2488c69348d18fb2350c6a087791a7a167c0af855f0b5a047c4688925102a22fc48a85bf124634d403784d52791248e3ec8d4302be34f42af86512756248c036814126db040c0bb49238ad2131c69e8d410b3e119c2a6939f06fa05ea0c7cd3d1a7e063c3e88d40831f2f3c586818f10330cdc68d418f9a7a2f3c0cb8c5d161a4a94693818f1a6a01bc40c48c79f8a026c023804b274a4f149b69220831f34f40cb8c5d16464a946938d3f26fa057c2af85ad0ad24dfc91384ed1a6e16742df88bf118e249446489231206063c6a1873b0ee618c49e38d40a6ff34f40cb8c5d254a349c9bf8818a54b16e4911c13107824a9240ccd3d032e3174591811f1a8234f469f937d02be157c2d6859f0b7e230c48788190282040c9e28d370d3e19fc91180ef1f854dfe69e8b23032e317469f937d0abe16b403693cb1a6e16742df88c1118e2464464889912064dfc6a0418f8b724e0c69580d50776063a9bfcd3d00da4f2c69b859d0ad234fc9be815f0fb64dfc2a793bd0c624f1a9e5c4ed01aa03c29e3cd3f1a6e19fc374524f82be3f5609883c1032716e40c948a98f8615a432887730e7622466a187c71a8114c62dc92a4887b34f45e78d41087a1f1c6a1819718ba4ea41a2443d9a7a2f3c0cb8c5d16464f1c69d88a91a6a10f426a8d370b56493a21ecb0d179e0c946a0859f02be4f1c69d843d1a7e01bc2af85ad0b7e230c48788911faa10fe27484ef1a7234dc20983ef087110f6037855f0b5a136c31992ef1186243c4488819087e10f41f78531279334dc0a0810327894f1e2d4924e915334f45e78b23032e317445484f11faa4eac927c15f02f60e6c2e583449fab057c6a0859f179e157c2d685bf117e24947ea83450b96346c695839b070e49427eacd410eb61f646a1877911a2349c2e58d1b1a560e6c3928387249d234649185b90e6a3f543d348a989fe2f3c69e819718ba2c8c6a0859f0abe16b469f937d0b7e230448c88a91a361c9446853c58b5605da9e1cd3f1a8243ac2768d370d3e19fc87853c189b219fc94653bda77e34e4233846509da0fb49de8d36a77f10642738466a6fb134c9be9366a77b19fc236848aa777007c08c53b988e2127a9dbc19718b94ed6328876aa76703549d8c16b07764ebe2dc818ea75316dc9d453ad8b6e278c4f287770efa165c69592f3077e04ac0c780a7005d4eae2bf85ab1d2a34dc2658d38a75304c41e292a4a74f041c68d44698e8a11a29d2c5a9022e05da9d1c55102a54e862da84190aa54e7e3e187a10ef21f6c3cc86510e321dc29cec2db05c644b29cdc56513c627943e387d11a8634fc39d876f0ee61cb41e5484b8b72212a9ccc44b0aa523f647e8890a72f22bc48f53958e4a346a067c0c9019e00ba9c9c4f1011e05449c8c54f08cd4e3e2679378a71b21f41ef538b921e22429c4c125011e05429c3c4c91aa54e1649285b112461e9a9c1c77f0b620eb439a87a6a7031cfc1a0877299df1b84255867719dd3a562dc841909ce3a529bfc5b9078e06329bec0d71a7104262dc83c502114dee44d888c8a1f13fc2875379882610f247ec90f11f94dd63b986270aa54dce39d876ea6db34dc1f78d3aa6cf136426d84d31a6e) (q (ReplayFast.packedGroup 6 0x35043e38d430e764e549f28d3709aa0fbc28688a7113634e43dc85810b2a1e141cd81789a731a9435d8d392817104c9b353f98ada194c1a1877296470fec69e93f916463502a04c59b0aae13541f793cea807034c0174b23820634d469d859b0aae0244a0185110c7e23042d684c7099e13545918d391a6e0444a03c5ab1a3a11c4a02c40d0c1e127aa01d3951a75500606d80e1005d4fe61fd8d351a7a34ec2cd85571a824f9469b84d507de16b4460863f27f1197632e8894a7ff1f6439d8772a7fb0d0c046814ea7f70494425885d0fc54e7639d87b89a7f34f41fd8d351a7e35043e88d3b0b364bac460863f0aae4fe41f7939d1a6d4fe69ca850ca73b34ec2cd85571a824e749f242ad855a1c5a9fbc7351fc94fd632785eca7e715b41a18154a7e3185c6ca443d824a3e7a1fdc0911a7a10f41fd808f16454fbe2be8178a7db15440ab53eb914223129f4c12502ad4f9e265936687f734ec2cd85571a820fec9f3939d0c7e23049f48d37012215ac69d859b0aae2794328846708c61fac2a7854d0a82151c20c841b265634e49a884cb0f8616b29f3d3e727d313c459153e7812215ac0a8854f0ca2119a1fdc09113c6279427585ab0ad64f94328810d0222119c23187eb005e4b142a0854708360fec23a817b0b2e4b3c1cd443d9a7634f421e8b22a7cb16ac9ed45bb824e16ea9dec41909f11466331869c887b10f469f8d410fa20244047856b0b36155c4f189e50b5a230444c863f273a14640a8814f1a6e1a7c2a7867f277a346c3af87650e4a4a629cec1032739146627685ab0a314f8e1e2818c8d670fbc2d086b30a1d02460488b22a7c314349efd3970f294f7647f86e4a7b705dc0bf816507354f662a8818ca7af1cec3ed53d5809e05da9e9c5a3020e1c9428853d182621d1c1e2831ca787164425043ff8ac61cbc1ff8ce4a76f02ec0c953a7877e4e4e3c287ba813f018c04f538988ca4df62a68772a66f15d43d246b7845e0dda23bc4770d6e12f27c8c047012d19f633e879498bb106425f4bcf88ea126a480c413095922d631b88b511b123de0258408902b183434d468788e6165a0c7c13311ed02460c78297012110fe960850c81232f3c69e80911a7e4df49db411d8b564cda048cbcf1a7a065c62e89011f2203ac7cf81311a4e057c9d7811d031e024403693a71a6a34f42af8d4127a2167c69b86871a764f4c21f84f28d0f35041ce815f0abe0c5468d839b06560efc0a08d43102a1de43e38735270910fe1f7843f0d0e143a7c8d3a7179e34f40cb8c5d02be21742dc855f1202063c4f189e51a824f447c893931a7614042d48117021e0c54017839b01924ebc1af82970b2e11e49c453939a6e34f49e98297271334dc69c846d1a7a167c69f84f30fa215a432a85ad117e230444d8899277a153c20893931f3d3e465e789011a7a065c62e93a727a234dc6a0859f0abe063c9d58d3b27a634e49e1813f1f2213c421f8d35111e0fbc9c44f919a6e350469f869f0cfe3e429e9c59f09ce13a469a8d3f07de1f449e7d3cf0a1d4f0e25282971a6e350469e8d3f0d3e13cc33f87d12786434c3ad939521dd4f466a0859f0abe278c4f284ef1a7e1f442d688c10c7e4f449ce8d3aa7a3057c2d5817b278a21742dc8501022e043c1cd802f08ea03242cb835f275d4e9e5e78d3d032e317408193ab274d4f3e31f88c10b594f360af8176a79703e40c55303825600ba7f2c7790f4d10fe278843f1a69047608d811d1f3e3172480cfe5179e278c4f28d3d260634ec0cb8c5d10ba057c9d593a5021e00bc68d884b065624029e4c61308154f1e05d80f0a75b11c425e53a7a74e34ea9cdc46d09594b7e2fb8f9c9fcb34f45e7819718ba057c96f855f031e35042cf93031a760c541cd85cb1a4e047c9d581031fca050467388c30b5a084c3e1939aa757057c9cfc5a902ed04060958100a607063c14b8d3d179e4c0c6a0859f0abe34fc3e885ad118218fc9ced3950a214c0e9d38bcea5bf01b45e78d3d0abe063c09c819718ba3f9642e815f1a7a278c4f28d410b3e4b7c2d688c11fca1dd469d85010b524e9418a837d26060a5c69b8d3d1a82167c69f869f0cfe4a343cd93ad0fb54c0e0af93a510ba4f14078810f019200ba96fcd410fa20a5c69f4fe5917e230444d863f0a1e0fb496f8fe51a6e34d42d58d1d09364c0c0788d3908d64e4e05d84aca71318fc28753818c12102a9bfc1d906414b2602892c8a6cf11b425553298aea1e6a98dcce52627013c20553038822104c69c80d7260311c425f52e983b20c6296fc3ed07de3f9469a52a9891e165a7f2c65508c5348e4129321017133be39f8770924b106422f4919808e012c28f4913826624460308552921f100c672490d8c1a183c3b5854d08bd24060988d2691ef04b401748f38b5e33ba476c04f26350e5639683948fd7004c3f548e58ad64e4a1e5c7d90795235612088d491c30c9c95448d385c24e72467c5b51fc906f630181bc919b068469147df8bf61f7a464c1a9265121fe33292e88b7f07b496f42a5833e4c0a0e7c1a1039d06960d282a483a706840e941d78342075a111c1a30445087e0d1821e844b068c11242278346089a1f9c3e107e50fd61f083f487e30f841f843f787c20fda0e0c19f038112b62d784ac8a2313fc288450d89fe1432289c4ff0a2516b62d685be8f4f) (ReplayFast.packedGroup 6 0x542a45cc8b911ad549641287f700e1548e03a95218fee2092a8fc6572a3b176434e551b8a9216dc29c87db0e021dc2a8cc2170e060a62a8bc5b70dfa1f6aa8ac6fb053139fe73f87cf1cf1544e214868aaa2353dc0e0550d832e2602a7cc5b70b7253e4a8694f32a1f379c65a550da9f216dc2dc8c871b76369e1d78da691ab17ec46a550b8c52017c0ef550981461a8e32f8222872f08943518396aa0f1984a1455058cb61a22959c4a72565540e0238098aa03015403854ff884e13ca99ed33d29c553f62ae8e04a9f316e4a7c94fb87520e9c1d18c84a9f316dc2dc94f91b5e0e8464954f98b6e16e41cf83a5194953dea2680aea9eb16dc3ed54f387620eb464a54f1830602f2a77c05729b9379e1d58de6a9db09ac18f54eb8fae1f343e98e7ca9d3015c0ea54e7903a21c499654e58cc2088aa71c05929b953862659384a9bf04fc03854dd8c42074aa6dc6cd29791a4634885eca9b3016430f81d2a9af18e445d8832837300f40dc54d58ada1dca17ec2d305ae451a17dc2fd0a660beaa69c5690ada026aa68c1430269533e01f83f3263202c2a66c0371f394c1e2fe94cb260e1a22a39c61d0bee51cca65c03d1f395326227870aa98f222c3fc50bfa98e42fc16e9118a98f0b1c16290a8a98b104c26784aca987065c0cc8c129cab530c86891330596476a721ce431c7a133c72a54c3a986431416b9120a9870afc16090b0a983530416b82c12249530689a82cb23b938de26c8e36a97f13342688e3a9c6f134c26d8e369c87132c26a8e42a97b198c34c53c18fa24f0295fc05d0286529235cc6b9083e12f2201c5a708e2138434984030931037606e92bea9771154304804b081952e62a7844b02a152de302860d0ed552d62ae84cf0b5952ce2ae892b8b3e16b2450c4d30d4e22843d285290a5e16b49f584aa914324ac49688a1139e12ac29385aca963159c042811502a152be089939ea95b157426d9384a5f31c3497c54ab8096182422a840a84ab0954a4b54a98226147aa53c8ff118945e688e818320fd3eee2158e3c9f4f3eec0f981e71f4d3eee8bc81e51f755296023809aa947153429e84e708bd46de8db913f0472416a8dbc23d046e4062884d1b72066090c8865037a06e4424817823b202544261209108a06f417c8a182392375407680e823d0486444280ed037046e4072a50d4a12946470411e9066a94708fc1249030a94348ec8d9824120ad2f1e5e3819718a540160208045007a4012a4fc4db09aa2a82a4ed065047246fa884c2472211526e16690f2a343487415f9152a0870824985502ba056468411d8239208546868928241201d40ae8d09105048e40aaa4cd499293644a416d90a6a9370b6416b90c8a933477c85f82e32231525e30881c495c72bac26c8ae2a92b1ef43df87451f55524e2ce85aca923167426c85aca91f167426a85ac81c7038c06e802ea91b0134028851ea91716a467254898b3e16746cb548782ca05eaa42c57509554a8615a87150e261eea097d467275614c40af93af022e04bc95054838b02160c1bb5481883212e4233547f89f606d427c456388f200ba0dac563036905fe2d4811702fd033ea3380cea8fb0e246d0547ba58a0c52067c0cf259b519c0c893af025e4b32987d30f0f7d51e606580d1005d05d60ba858302fd51de3be8798a8eb3eac98ec7bb263a1ef2a39c63928e322ec413546f82be05e62d58178a8db134c9c2546b82d64ebaa34c53f0a9e1192a33c16702560632a32c73505fd518e16482fea7e74fcc1f9410182ce0402a30c15f02f1517e31c807528bb1fdc46f545b897213e2a2cc89b099611b4257545784520dc2981c12f260551563be867f0f35514e0b0847d0b2d51460b081788af315e448f48538a22214c174544fa52247fc166915ca89b4c143ff544b8d0a1e6aa24c8530d6904d607b8134a777004c9dd5447809a511630a842ea88700540128118a883013c6ca483b8f5620ec2d6543f8b42144222bc457088e154aa1ec6270c4a154aa1dc59b0a211ace26b86b2a85b0a745a64ce9a85a50ec67491eca8770b241669148a85b45b4a169262a8731cd49c2d3850b5950de07d8118a86b0fbc2875433a72e0aa2a18c713118d50be38888c6a85b0b14903542b84520ddaa08c5ab02f52126424892e90a722bc42946b5870e1ad2200c16528210746200811703a150a642f8222a84f1af43df5385a70a22faa12c5690ca2117a976c015012d11be976846ea84712e427d542187d6165aa0fc6bd176d50761f6849aa8371aec25e54198e4a4cfaa0bc6231f5550567d587b8a827198c2f6533f8efa4cfaa08c78506e9503e32a8772a81b08c41bb53ff8b56165a9f9c88b104d1b16329876c8d831b1436085eca7cb183c20553db8eb6053a9cac4250aa5350e3be88948a6b1cd429a89289a830b64811486986aa21a449043fb88ea1282048c3fb0122044c2d493da9a7f1e143e04d3d883212f269dc12902ad34ae09381509a4f020409393f29a37023c0a743fb87f63502591c46d1129278e39c871687f70fec0818b230f8634fc69e8d3b0b36155c3e38d430e764e5428888b110aa278c4f2c6bd0f71278e04889e513c6346c2b687850f0234ac1e5838725564ffc69383250d6934e629e855102a134de2c9849e9a6b184c20643fb96461f0c69f83fb1a6a34f469d859b0aae))) (q (ReplayFast.packedGroup 6 0x56562d39594ace70594a0856718d7a591225ac4b50aa559be3649644acdb16943cd857509154e6e265939a9ad30e841d28d68acd70e34ae35669a20256d4089804b029d599eae082989b4f0ec46d3566587062cbab31c91902a959863a383b91a7d594e3078406ab2f15ac08981d12b2e44041f39652acbf0c6c1ef565d873205d2b2dc41909ce5682b2cc3b52b7d595e9aa8464acab0df41ef5653a58a52baa25c5a5071e512ab28c3c92c9f47dc87282cb22a519ce3f787fe88fb19cc23e564da59e165ab25d2410912416aa0fc3bd283d4d561f49354ab9f0e3cae756498cee15c2b23c7fd0fe537de1f78df6ac8b1d1c1e187c0ac871d1c1e19426ac83013c9f2563f820e1caaaf0c5a52bc158f61d483a51ba558ee2df8057036558e63fb8074ac571604b155637832a3612b1ac4e7257158ceb198de1075237f2b19c3a1075e38bab18c19517f958be0ca8c08ac5b45b487982cb240d58ae2ca817cac5354b40485627832a30fab12c1951885588e90a82dd226d42fe85f912d23aa0b2c866562190d24cfab0fc1951c595876a348150ac03173cb0055738bce178c1f59572ac370fac23c87e2ac3304a4190561784a61a7ab0acef11da20b2c79553f180a24fc2b09c409009e05d2b08c04d1d1d583e34186e8abe30134af8560d8ba2174c3c5560b81f60ae2b04c41d0d1d581e3348232a70311349c0560582ca1e141bb56038c1e199c34c56018bb21a62affc77d0e5557f63c99292abf7016c04a55f984b61a7aafbc1db06415306a6090d321660afc86345398a72165aafac5d30bc21a626a1c5b31a8557ce2659492abe318442175403819a500aaf7c22d06ed57b634283910ae157ae30a8e8eabd30ae467455e78b52165aaf2c5b508321a3aaf0c77d2bc1578e26a8b44abc30e24a2555dfa7f64a6aaeec4cb1c3d576e06b8f9ea77b11949de8462abb31de49c255d78c1e5102aeac1ff2ba7017c04c443f89aa0fbc21f85acaba31304262841909f94b6e2db878525b60ddaae7c6850ae1573626a8b76ab971c64ac9c5672b25572629e853f2a99563648c8150a9f705941cc817a9b5f0e941d08dae994b53ecac68ca4ab8f0f7c18d8570ab8b20dc41455c3821e045c01755c1877a1e14adfc165073250aaadec16302f556ee1f485030aa5514e012850728a556e634186e4ab6f09bc13587c0ab6b44042b393c92b2516ee29f85ba81a303440ed95a2ab6741ec1669046ab634884918848920a956be132826306414e8e29e93a2ab5b049c03555ab8b0216540bb55a982c611e405655a7835a06a418f55a58a86141415c831e9f5b14ec7d655a3883a01aaac6c3a12b19568623384612b3f18246ca559d83322c22581cb0303322e32acdcb3b03322bd2432c4d9099a2e1203dc92710ca0d5203cc079000201ea51eca3f147a1f8a6a1c15d1a8552c6880959329624f22accc129011a0cf40ab537f87861d1c094833d26fd26a64d389a9005d565e093808302a156560898176ab27044c97e559187764aba62ec4e718b9563e3a38741056d50d62d09434ab1b0e7c1d18c92aabb2b540cc8ae8a60f091c98348a18f962282a2ac5a528a91ace2ac86b2921b181448655198cd25572a79c0ef2a31390e1d394f29c6f38dc72154bf89a652fa97cc2c325f10bf616d82fca97314eca5c55838b6e560aaa7c59b2a9d552e309954aa7eb1de49fa54d180ba534206ec47901b9410e0249042979f16ac5e753e382624f8a9e9c55b27a506f60cf81bc8fbf00fc3ef52ff835a4bfaa42c6a7290a1ea22b1c4c3098210842b1558ba5d6136c46288ff0dd11a3e280868eab13133c20984aaab0f05ac0c55585824a055c4259334ab07140c1f4856d0e76154aac0c77f114155fe1c19454aafb157c2ad8ab2954755f455182d505be44d2551d21124ba0b648a149eb93d627e45518683159d55f6917916705a24972abdc171206d55e60468656a9170f9c1f585ab09de126a395c7250e5614424fac565291527ae4f5867f0d0a27d24f5caa10d0227aaabbc5ab2ae152a63928a1ca20316a4a544fe98eea0aa27d1cfe91f4607b40f99100aaeb13b4ab555738f16165aab8c3e707d61282ab7c4ed09354666a4c90d5057e42d28b0c209038d3fa67f4919903ca4582ab6c4f12ad546dea3492c2a21346dc8845563835e40dc122901c952f1d1cab14a83952e132c26a8a82952f2a5c2678a7ea953159ca54556b87ce0fa4047856b08c150961f383e92849556eaad87d70fa229dc2f655698aca559e2d4851eaacb15b428183e90e7e558e0948552aac3065c4d8555f82620c82aaec2530d39556e2f68a6d0fa62b1aaacc1250aa5555e1ac82b8aaab1cfc3df555394c20fbc53448fd89a24de447e86e8aaa31f649ce54bda97a1a6433287b8aa9f155c2d653df8b464f7c28844e589ca2492aa6c1d9076a0c82aa5c51b08194fd63e4883486a70ef49c9435186a615dc1a8479f8c8e4fd23cbc6230cd617b22b8c7970ae21e7aaa4c6810dc9551e0ec831eaa8b08e47564cb5830632d2aa1ce2d2a8332cc0cb8c18aa7f065c5de553d881a126aa9dc1ad03560de2a9cc6750bd916fe0d085beaa6f51c431b553583362e7aa99c19b174154c60ca8c66aa5f3c4c11c8ebaaa5b06540cc8bd8aa571bdc3b84d679ac21f3c6b355298ca61f6aa93c60b042201240e3550b840a) (q (ReplayFast.packedGroup 6 0xfcabc7c2350d395e3636984a709b95e2e29f830d00cd39b670f8e690f9e39b2bc4c5d90cad5e1e3ea8d5eaf0b09640e255158146089632f8224a67b18a4033c06903be019c2a942a585c60a928f5d33d037d432612e9514a06f007400a8098a03b05240ba42c5a3d6407481b82df058a43228f5d1eb2f0a451c167911aaf0b0b1c1709128a3d7429c85582c9216940de80e90c1059a437a80ec2e305ba0b2c8f5500da06e4074124823f20195e0e2de8b68af031b4ca82577f8c020b8c02081beaa4300e4a908074aefb029434580c1101620f2bbdc5f7037d5de60f181beaeef074c0048222aeeb04c499b97738b2a064abb8c7c92e0d57fe2d195feadff20dc44d86a70962060cb7f574f8c7e5d3abb7c0e7249d5db6132902aa963159cacb8d2b29615dae5b18aff03322dfabb4d76905ae0b2c8f05769a1ae0afc8655767ab362cc2bb2d3bd09f950b65ad942d16755d8eaae8adeaec35d84bb190b7058e44aabb1c2dd058a432abb0d14921c20b2c8f6575f9fa610cc923575d8ad213f2badd29d25ca03f40a8530789124c1abacc3872e215486a9081bcaeaf2044747860b08c9531e2fa843300f2531c1f95755923e273caa749ff940227fca005689834e5a24747575380920722ac6c567022a5632ba8c71105695d3e9b69434ae9b057409083ab03095d2e02a9749806601d2ba3c5f50b7e5d161f98883105519c63388232a3bf5d1489491eb05a2477aba2d745228e0afc90a5745857a0b1489b56ed829e055c08885450a96049cb7654218b72057ca105743870a0a740d8911aae835c0c79450af822205d2258c89b106e12c280bc56d0edd401680290af1ffa010c80b50af807600fc85750a9a1520b3c89b573f82be4eba492c70f2c1a1cc226fc4df12492c8e2d7859d16455cf639a87cf27095cee879923505ae45b2b9cc5012e7157969d095e52e73141439853378e8e1f02258c4b1095e14bc99b57378a9e062ab9ac7850f715cce2f082b8881f05942075731806617c424490d588660fca10fc0a5043d433686690d505be42a2b97c73b0fb24fe2b96c5a32e571c94b94c72b0a521712b90cdb70fa236e2ad3ca292aff04a439f957ea5771f1c6dc4281a576593413f8281064155fe1a095a69cef19343228faa9c1b38343e787d51ced383671387c71c5136beb9087c70faa3832487c72f0aca243a652cdaf194950ee3e9957e921b15a448647438aae50ea35cc5570d710ab63a182acac071244b0154358ab250d29a8d35926a152b63e594aca8f705fca3d55818f965602abfc5a52afd5a86b50849a88e711cc33a57278e221cc29bec53b26f95c96a5d804b081a184c3b84e759cea1f5c71357238f9e2b42b90ce0b0f9e393ab8fc335065636e2b8ec6a52e370ef469f57198d7a5542b8bc4d32a915c562838118ab1718ccac556f587225bd2b89c7252d095c462cf85570e553fa67f488c0ae1f182c94f570d86b20c82b85c60d0e615c263ca82d50f355c1e3bc879aae0b1a9425557038a0e141415b57018d925b7a9afc4ed26bd5bfe3d5852f29095bf63ec873b26e61dac3298344adf708bc05656f9adf238d43e88e32adf31f2c3e38e30adef107c25f56d1a57609d4b2653ebada24fac70456d189b65b42b7ac6810f3514862b28520916f1944231464b8e361c8445b46438c96190ab38c7852ce15bce29f83228c87190c2f656f188ea02b2a10c50328415bbe2cf879aaddb4b142cb56e3adc62d82b75c4a1093a11c427d56e9a22e45a41209022adcf133c5b2554782520cf4aa356e5870a3792b71c4db16d55b862cf82a8aa9b0cf4aa656df81b2138c23884c0ad2b0f4c3cd46b98b361432270c77d0d025a52201c5010b6a11c427086b908055b76202851eadb749443c9928cadb31a9437256d78a9a01aab6ac63907e65afe44188d8ac9b11c426f8d3c8807100cb2652dd8bda4b3c96e541b89d2506a9f5c4db2d7d465e9f594b49fbf3f7c8ab81e5232d5b4e1e195b706415b462698e02ad9f164c0bb56cd883e154ab65c28701215b260d89138ad8f044c0a755dd89b257729f6c53d27d91ade0b686b7005d5b161f681030a1d5b0e26d84d91c015b06a458a72ad7f133c70f56bd8c1e3652b5dc197181954ee0b2953a9bcf369c6f38dba8a4b4c2c40881170a49552e027954aad7321cc41956b78a3e4f2469256b591364f9ab59c04d2615501e2719406ad4f03e407d96a69b5f0ea46d756b1a94e1b9a068c07f02660342b57c1ad03560dc2b56c04d2bd55aae0ca8c22ad5309c43e046bf81b21afc46756a78e8e0ee469f832304ee0deab52c413099210e2b51c60f0c1a3392b50c60f0d354c062719300ad3f065c607553d8bb21a6a437c5ab278a053c4378593010a175ca9e486f90de4f12728c4cf1ca150764e788af0b5a1434263941cad3b168c395569b8b2605eab4cc5e50d355a5e40884a0ad0b0e44b42569587121e6ab1fc5a32c7d5a4e27683f909354bde03292f6ad23132c6ee568f8dfa1a7ab46c56b09da119a6fbc037037d37ce6f58df71be55016a02849aad174c8c34456898baa00bab43c47109c6127ab42c6810ae1502e264940aad0707643a383c306415a060b2882cacff0fe4880567d832a3102695d4af0ace044c880816302c2101401793351a5559ee34095c6acf305949e2567787f2118ab3ac5a31155) (ReplayFast.packedGroup 6 0x1f543e48d6317b20f1ca98582b878e065463546eb8c0a1bac34d4fbb890a3eeac14c35905694b9e02c92e7304f02f44058830b04b17d421586d707e65afeb5f8634b047198c37688148d3b198c376869c8543187c0f580590541608630e863911ae21c42df480d901a0302c0fc6d30c42129c06086ad101b21cc406581d8ace33929d1d3a329a9606e6c287c91b454d3e0f6934eb033007c15c54d7917618ea9a7c61f086600e42fd97470b7e1a0ca6b404380864d3ab2ac0570c3e07b40ea55b580ba051c04a52d784024b5aaa6c3650735001e37d8006aa07187c150516180924582a70c04b27c952262f0860d07361cc42d481650a2d50e62a6876aa71300cc24290d4801b0d8c0065361890a2dc29a3c76b0e7e1ce415b50c9842a4322927c63b28ba01da7c8c207292d3756103876c9b3b5afc31e4b3f91b620e259bc08d14052cd69fd81748127024c10d4b2f82525532573d5b50811288e2b49388942b3e440bb4a13af92540a508c0d5249d283e981855294171cfc2b692ab268e1dba501c56d165d28060928f9f15ce0444086893f143a2864a00493faf4e24fa4ffc1252b0524fe49f8ae7144a288c9fd8b3e927f2b9c0868111024a3e7c49f8a0714125002258c4b12a9d25063bf9438927f283c50089ff098e282c49f8a032ad6250249fc1251f3e035449f4a0395ce0434088812528023e7a4ffcae7021a04440928f9f256e27fc5738113142a284c9fd8b3893ff1f3caa788bf106e0e7495283bb13fe280c9c18a049407166c2ab87a1166a50043bf8a02941f2b9c9a68a0e94032b9c9a68a01141f284450793fb166d2cbe1a1815694032804bd38b2e9b1b1cec9b04b2f944236243e78da494431f1c3ea8d8a94032b9c0898b2f296a22fc41b92b7073a16e4bd38d8d144a28849fb9565140136362ae8ae702262cbca5a81251f3e02ec45f889b099e53142ba97a7021a044495b839d166b4a94a0089ff14465cf45034b338ada283639d87d916961daa505ca0d1416132c6c6980d16652cbe2cd8d9c95cf2b9c0928f9f2f4e035459f4ae7824a4d347cf80d5166e04947cf80d5166237546e79489024a3e7c06a92b707760ecc1ce815f02ee16a43e78b2d165e2b9c59a87350efe155ca704dd5824a227c19283b3256e36146ea8d6f073a0eec6bc9383125e21f4b2a8174b02703547cf534d824a039c7cf4dd59b421f246c24dcf82be4f126cec59f1b39373631f86b89b8f01b42b681509b8304947cf8271256d36de39d93929ae31dac3b7879f0689323e39d93a697ff50f432b4b4f8e5a1cbc4754a35946a3752395c5a30ab21caa51acdcf146a35c251bc3bb269928d6c098db7146a28dc2cf81990336323c5ff8b4f02be577cc0694af1b82371c6e6855d0e4a10fac0bc77d09fe15e4a0c5815850e0e6ac09cdb70faa373ac08c5690ee5603e091889e8b7716ec0ab580d8b56057c9fd8176b01734acacb95b4b01315a423354fb8b5653eac03c5ab2d361282c02c5530896055a86ac5f521a9600e0b58785077e0ddabbbc6210cc25ddac00c87110be4b9c2e388ccafff151c29d854f0a8250f410b844b0cad5ff610a8656a1fb5ff487e81ed1fbd5ff60d781f31fbd0a8615081d29f0700e47c157fb96961c1abfcc3c701ce1f042c88595098a153c0c95529844254a43b857f796d21f1c5b757f58e7e0d042b692ab0ede181cb9357f3ab0629eabf8c4f90a3a13eabf7c2bf24055f9e2db87852fce165abf6d7ed19020e0c63857ed86fe0e3465157eb8cbe028c05b97e98852088abf3c3bd0f0a150cb818d3f04d20deabf2c50505715f8e10b814eafc30eacb1057df82520c840ab81532fbb017ca8157db82065a72becc7252c415f5e0888176afab05940bb57d3848e348cbd557d18012222c3fc8072af9f4c6405b57cd8866533a54bc5b7152d5f2e0af89b1135e4b12be4c12712215f1e0ef8147001d5f160509510af871224a675511848e17f4a88553d8b9e54f26fbc6011bed1896312943d08865f062b2840caf7f5efc95392490d9e492abdfd24d24aa1b7492d5585a42e45240f19190a79704940ab958501d24f2ab11c6f1169557f60898174a52b57f494a50cd83de07a487c48d3a19a234cb11511985be4462bdec2c923bd5eeebdd82c305b2446abddd12d059a4752bdcc20b263d57be017816d2bdd5ede2b68343281d5ed601a85f30866142c1fa97b3ad7e18eabd7c1492f5d5e161039784af63096482157af808e084c07495faaf5b0d8415c57ab8bfa091ca6547a5913620dc9b3852f0f492e3e094831c971b173c31487310ee12d9e1e9949296b3221c1d94b3995ce2d9a03dc29d00f64e0a573cb03171a2e3c0cd8ae7024a4a94ac88b3916b15ea6084859527c51a1e34385ec9723081404c4b4b87961e04aa84b39971a066c5738b3916962e3419387d5073e0e0cbd48b9110d33ee49fb47998efa21a43cc56218efa0a741c39620af532c0cbd3c3c7256d204e1a18812896312c445f57a5871a5e8e19383de876f0edc95b57a1826214c21bac3bb06e95e7e093808325850e4e1c99382ad6f2464b5b579d8c0a1db2bcdc13103192c8e2659493164622fabccc78507354c3698688ccaf2f017c22d809d2a06227c094950aaf2b1cec3df55398a0614142c5858d2a715be6b7c8e2b1c5e1f1471657938c121032bc8c483085a))))) (q (q (q (ReplayFast.packedGroup 6 0x28ec8808ab29477169427f83ef0ab2350c44b88a709161e3428649a58b4a05741f39101134a2aca512c5a507ce50ec48a91011a8613fc55949a5b02e2872297c4ad153a14bc560948b12bd14be25683e71042263c8808ab3132a1e2c0ae83a1068e178c2f385eb0bba1754aad89a5146628742978ac6934b1b342b689590bc6179c281802d07d2177454b956506821cfc56586cb0d4e0ae450e8f392a8e0ccc4eb4995895a20844c785b9068e27fc281815f132a2a744ccc5ab2ae526562dc956513fe28cc50e837f07ce44045598acb0b422b1c4c5c7250fcd25a619683de8f1712b44e0452f8b465f62256c959095a14bc3c5819913911e2e2cf87d507ce066449e9101137a1e2c48f89cf296a553c4da84c72ad51e2e1f39101137a50644d2452f895a20840cc896c895b20844ac8a65095a27fc4ca89ff0b7214bc4bc813130e62a9c2b4898b1306133cbaa89748a5f167c4ff852f13161e2c4608775283225d23c5d4b52a9e260c26384d3284a2642297c3e70aca27d42d487190a3e25d408188ab11c2215449044ad94ca20841a389590bc6179c51d877d0b3e1e2c4b489990746057ca1085a90b56262c4c28557099611b4af9973d270a22fc4bc852f0782226c25649698b3e1df42dc856d024a56ec4b488bf118220dc3ba8a3f270661d455e9419144925a62cf94b5152a15b42dc81252b761ccc2cf83832a9e131c4b483a30b8a1c9449f4a95824a0f9c7cf910101aa2ce24b4c9692ad62a5251dca650b7220841a385e30bce2b4c4ca878b2aca28ec9c1892d139e2aa42cc942095532564a5a8a911556131c2698aa92ad62e62555c3e72a9e440455c4a658faa208453289ff132929963e78821133204947cf80d512d120860cd8ac70bce17ac2ea88210bc61774532955b15821f0c3e48d3315952aa64ac84cf098e50945484a65904229943ea8195138129960ca89c8904320840ca8aa89043208455589591042179c1a385e314ca1e2ca1085a92afa16ac2cc838303362acc54e84ff2ee22b0455685af0a6a104c544895f19d713c4a1244ad895a04c49db4aad83364a945194535823e14d49c14aab83362b2a51fc7330e7e28fc1d187a6904306544108aa983362702516c73b121520864108a650efa066c4c38a1c92171f6448548219042066c55948218b6e1cec2b29871145a040c1f383eb0a06057c4fa85a90b2e1c643bb882114cb066c56348219042066c51948218706066c197839f143a1ad414e884d10a2218c48d882106a928b61f39566930f156c1c6963e92b325644c38a2d14c92a9e2b2873f2b7528b60cd8aa8937305941e44959955229944ac8aad2b0604944dc4959955615b45328959145a1cfcc3889b892b31de41f39101154e166c2ab8a6507d60e9cb9e84c712b233acc3649b9833226e289bd49923320b04165913684230844ba9587587ce4402c39c73f30e316e409895bab0df040c1d9586d898e55ac541586b8b1a161c2a9538f8aba4e3ac34c1d905311ac6808902d0476413a357c6af0b8e1ac2c33c25911b96196439883eb03f196cc0f58638a2e34626fbc2d91bed4e462f9843300854b0e961856b2721618630a9726b0bf093c8b0585d841a57aabaac59f2eaa5062237c25b2f711056209841508dd616e01f80b6b0b357ac3b5537b88260fbc23696a526f612b2c2bc7250e85615639288528343068431087e8ada7057ca0847a58d4e1e92258c4d30d4e12c2424c3ad0e6a21249c14d61927e2f225edc46708c60ff49aa46b7aa761ada594c73f0ca60cfc3b94849909222124fbcd6113ee2f6c0cd8090910b047c14e888493ef27dc5944c6b82264eaa4fbc09113ee5b4c9d98c6aada706646b04b35809e4e024fcc7472da527de6b0839b13ee27e40cc8b3518d5614e2b292fcaee3133433f87792ee21a9c3d289148af315e4a2a5851824a03540c5584f878e3f029d8c0e72761613613a82732e7d612ea469444b087221c18f4859824221626b3c5a330852cce5998d66b08f049c0ab58398e7a19043b95623820605d29ecc8572559359605080ae96674f640488d6513ee27e4b1193d9308e02443e1873b16665354c1c58498c0e505ac23d3d91ac11d063a082b4a1ab00e486a54498e4a041c9e9832b2891611639d85691cee1dcac21c5590a2160ee8668fa8b05b52bc39856298b5654b6276849ea82f1cecbca94170f754f66c2193d916661f0c4f889f32a5a1af4a98c73b169653529ecd84327b254b66b28090a7b34f64a13d62918cd4f663e18d338d7a0f1c48593d90f792cce3e195311ace1cec1a98d330122359435e96431216509c4f2839d0eee1e04c1d87d50706319c0ae952d13e627c41e58d29161a0c94599839b056a348446e829d223647941aa81e7305960ee39d890b30763582699cd670e761f0c1a98d311a66610e3ea8090b08316540c6583f820656aac1ec58d273960ee0cc8c6ab073066c5ed58378b2a60d62c0817ab067011c08c5831809e1022c17d3810ed5100e2d3840290b30a740ae838710b14f662ca93d8b05b219c42d82fa8a4b237429257878e6a04841d2837f0efe4cc614e9330aa630244a988d65af0e35843eb8d64af0f1f4cbc355318f86359ca98982b8d7a5e526b3c0911ace1f543e48d62a70f60ac2679386b057352c2658d44aa630d0c048953117b6359cc158090aa63) (q (ReplayFast.packedGroup 6 0x73aa54c543064a15140e683212e0514e629b853889bb079401b82d7027a5494bbc437387e60dcc26e54998ffa02c2a45c62129c65ae43565485832a01c2a36c4a728b7538c418880b0181509616c97eea84312247ab541d8c1a5ce2a0cc4871eb54ffe28095e6a6c30bf41ac852ea65f156499751df96e213645ba50df8a9a1edc25e48d391a641a493e8487250142d6216936091a7234c946848520ed234e241848920d90bf646990b505fa42ac16c90de90432084bdd91de90435ef441053f3add613f285ac8d305fa0b4416a90b4a7bb109c9f242f78cc253bc17b8222a76f0164050981e87eb10cc1fa53a79b3e06c468753518dea516a96dc5512f1547ee01e9510a33300f4be2513780725d1a88cc039298d29460228a50a15300cca80500d864e5e1a7c2c5fb2f2110fe2ce843e9597141c5654df783de37da4d2c59d13491bae33186ea9f070974b474f39860260a26d3c06d1f05010e2ff80429a670124c2e447d815611f2487c5a7121d33ae2569350965f155ca0e4b2381ee5a9a571c7d32a912b4e0b792da95971514ad24ab98f8e5b82556c5a328312a0e2c9959494f7169cb494a658752369a52cc73d0c5253520eec1dd06410ab63c382ac94a704f403b4a518c064fcc0de4a4da52645a40f98fee9467289ca2697aa944f00f424380b281ff0d8c07f8f8e801b00343364a1d85960b3c8b649d78b4e5b724e6c5b90b2e15140c649c589962e1a4dec5e10ba21cc24d8cae315d126b68b490f1059648124cec5fd2999264658e8b170f8e2c6a4c7c0bd100a1fea4c5c6c92ff1261e1f383e908be03ac232497d9f0a154497949598d4e1f343d5494b8b46262a256c94b095a29444be8acb077a252c2568a5112fa2b2c536873b12b236dc69f87c30fb21a945608ac70f0a16dc1f5850302ca2994adf8597153a27cc2d484cd156656e447d87752952573a4bec94b14da252c4be89c1095a29444d68ac7143a0ea41f38987156644044c849878ef21f244c3899d131d26b64e083e7146606544c7895f22022a0c5598a9d134a2874563898b871a262a4cec73f076a559459783411e5e275c1998a1c92fb252c4af894b095a4ecc528494b9296267425689ad136203540cd843d12f926c62568a42935b252c9d9899d933a294c4d689b1033229824d8c99d14a626b42568a4d133a294c4e289bd0e7625644d6971b0d4a27344d8867f0bce17ac2ea85e30bba556c26583e703324404534954f27ba23124e6c19914ed27164e289ac937b26b44de89c5833229ca4dec5e30bba256426589ad07ce179c2f585d52ab6065c0cc898114f64404b7f8a69136f22fcaa749b1833254324d6c9b712b226c44de89ad139926f651389c4935b26f425689ad13931cecb8d49bd8bce17ac2ea85e30bba2714aad8959136e132c25689ad07ce1a943658785077a27240cd896d220256fc4de89a12a9e529cb8b4a53851e252a526c1991485291639d87d92e69289e45089c8936b15a4232494b92a212b44a58a27127922862ce846d0ef222824cec99d136a24f44a849b5936a2674513ca37126e25424ffc73b0fb20d4a4dac99d095a252a4ceca83095a26744be819b1485267654184ad12b2290c2f385eb0baa178c2ee948b14a6556caba8a45099e0f9c8808a4d2a9e22fc41b889b0826267451389b514b227fc0cc89ac936b0e9ca42499d8bce17ac2ea85e30bba522c529955b2aea291426783e722022934aa788bf0b3615b428183e930e62a5c4ce96ff14b126761f383eb0ada55d4ab281592b3226d42bd806d133a157426794b50936230c277938b138a2aae319937895531cec1a94aa7906e4fd254ac73b0fb24e9a541c5e30baa522cabb94fb0d3529963c285b707d6140c0b293fe947f2304af94a3b841e584249bc19b126d26160cd89849457049499c4991832a263a2d7c19b132115e63be85af08da15e2512d16920ee08e48e7493d833224f24ccc3c52ee904261e2810902625dca485c7d92c8510fe2ab843e8a5f44dca4c82c3059a42a2256c9990a5e12b44ac801b0bc6179c2f585dd0baa008c536898112a229ec5128a5d099e242cb6095772ab619dc53b877d0b3e52cc46087750f360df40cb97cb2821242e2568a6d0a5e2604ab08a250e764ea448584ad14560d1c01685e7057629dc530895914da297426785e30baa29cc34c84f30cfe47ec14e8a08944b14bc256898114da157c4ac85e30bce17ac2ee85d519d629ccaad84d314ee167c2d688c10eea28945309455070e2822512c3e707d616acab749998a5e12b41a3877f14da26044a8855f147626c45088a2b0e6a0eb44d88a6d0f42256400d85e30bce17ac2ee85d500465f2c4cc8a610b3a28945398ceb1506167451f9384933316e42818998947f1f1c53b4a3b8a5e12b44c0819714d92896aad946c934b16945634995aac64032410d1df0f164464bdd478ba3be0b54bdd44a382e2128a297c52f095a2542297c4ad12b229dc53683e70bc6179c2f585dd0baa14bc530957514ba133c88096c114d2556cbaa8a088a5f11b453684cb07ce178c2f385eb0bba17548808a690a5e1f1caad97f314e60494ab689b114762972297c3e7220229a42ab84ff09961df4591975502ba24fc4d8442988521a8a256c9950f1612b441089590b5e0f9c4c7852f08da2b1c4af8a25158255b454484c9134a) (ReplayFast.packedGroup 6 0x4c8403b8235039a3c1c38d8f0d143601d402a80571d7a09fc7794a1b8dea109c7528a1b08fe02cc0508ebd01da508a50dce8708663c1421388d78a0260c40dc471b9d0e00dc2fb81f30cf220943fb882711760734783881d10e2187446b871b1e161b3c31b48d780ea01543258ebc839b10d403a805500ae073475e48238eca3c4238fc6050df2195a38dc501084e10cc78284932ca519ee01b858f0a8a19e440e882510e21fdc3258ebd031601545789485161d19e603b823500163bf47ce86010bee3c3c3af8f088c9709d41368f0d29de3bca31ac6232659173603b858d0a86079477995b704de09ac7868f030f462e6c3688f0b04ba3bfc1e78b6e8a07140428383d5829260ca03bc3d52826002c77e858f0b16140c283857d0eca3c2450d86351e1601dc2e68f070dba19e432581e703e63bcc74381a900be012c0178ea5093e02b424380e9164919e631a94ba8c97180433d45cd8c6a3c2c1ea87051d4a091c0058efd07aa1d9478487db196a18d478585cd2826163c2c685050a0e02444fb8b0d0f260cfc77f839b056e3bec1bd8199059a0efc62b40778c6a3c2c0058efd07aa1d947848a1b282618040cf8f05008a192c38287db196a01dc33c86830cf754dc736464b9e0a0f847858f090b1614042a0857d0a6e3c1c22f84990856120c71f8d4507e638e433d88890c9518d60058efd07aa1d947848a1b28261804a6386fd0fb61a7c65a847f0c6a3c1433c8f0708565ecc1f9467980163bf450d94130c021c6c444882511be5dfc31d8ec7084e10cc33c8e868e37488c86a83f31d8e3a1c2138679842603bc32cc149013918d61ea86fd196a1a7ca638a1b282618042c685430c1e124c34d8f070cc63c343e086d70c6e236440f81bf05be0b3477f95111df517360058efd07aa1d947848a1b282618040cf85010b9a1bf43ed869f196a18d433c871b0c1e124c34d8f070cb2198c45a86d71e191c6e0058efd07aa1d9478485cd0dfa1f6c65a94130a021c6c38f8d0d0e4a33b238fcf051e12504c0058efd0a0a141c2a0853704260cfc7438465056e10cc6c882cd1df51c6e7828f090a8214dc68882131d0e11942198e488cf3140438d8e710e3e368231ac8d7158917360058efd07aa1d947848a1b28263c2c411871b0cf2173431a4a1b8c3e1874779826f1e1919e633c865b0cf63c343798d5e8e37140438e871b1b351736a098601033e14042e688d795621c9450d463580163bf41ea87651e12504c300858b0a0215f440e88d71cda079c0f98ef31d0e09bc78686cf0c6a109c65a87db0e0a3c1c2158f050096501447b4e6daf563a9265ac58d0a86079cadb8ef290473c2ca5489f687ab504c7888b332a4a208c1ea94ba90471c6429b85431e221dac9ac86fb0c923c2c3c686f12a7229d4b918ac287ab531ca9288231dfe3c44a09871900163bf42c785430a8a14dc3b594b721923f8c7868e6d01de03b47438ebd0316555c78187a307aa32d2aabd4130c02002c77e85051e7209ac77d8ef3059a07948f54e6d9e1a002c77e94130e3214dc2a18f112a4a1dac10a858b0a823c1c25e86d91cda129c75e826d01d209c47798e871e0607941ea85bd19f13f8e33186230d3a5ff47f186caaa4b16342a195018f7609cc3dc5137886644da411cf1110462ccaa09cf0f283a504ca5dcf0b2953091c75254139e1e002ca098efc80ef3c140228f0900163bf404885410a6e2c347ce821303fa209474384651de61fdc21980571a96066c03b541396661d6c788532d8a0a140c30294129ac3150c29b8772908b1c0c3b9482384863a920dcc58f0afa05da07ac5430a6e1dc2005c1b901ea3c2c0058ef3064a16342a185370ede1dc437b95b70fb517260cd81991ac2315a07ac0f51d4a466475e800b039b09b477941b99d4a03d40058ef3283a3c2c8cc826d1d7903d628282d105ae0b6415f8eff1d8e3c3c77d95112c163c0ca0e8f0b1d4a091c1cc83d10121002e19281cd001603d416882bf29522b2c77f83591df503d60f18501037220943fb80f50c0618042fb8f051e1e3c24a5d8ea51d0e00f402b807500e2109c09e954b1d8d03d60f1800b0372207443888452a02208c43080f506fa06962c7857d02f503d677f95111df60bc407a85c9265903d617885010a0e069407a8ec7008e046409b833aaa2314142839556aa0306e4a808f05008a20943fb81e329be3a1aa86c58b0a0215f4a865501904a1fdc75288271176002c0f185012a02544474394bb089e23dc78484930c3e3c2c31b86cf04e63c32a88c03d03c6537e02b94deaa033a9401e81e32a02012c0278e871d8e137602b84dcaa03209c45d88250fee162c280857d2a023c2430f863b084e5436a028408aa031404a5d97931d0e109c02b8074837354042f786012e723c3a005c1e3039a0c942a1854506423c0c17994a9001620ac40f950d0c0617f430085f71e0a3c2c7878f091d4a06e411a86fb146a1a7c37584931e1a1d5c78386d91e215436005882b103e150c1928545039a0c84a549501aef2531e01e8ea48017150c1928545039a0c84a548f0305e6078c280800b108a2074a6392ef03aa3c242e09779008a00dc78294bb1d0d531e0f185010002015cbbc977b1d0e180c78494bb1e09073e02c81cea9530afcb818efa80173c0c17981e3265a3c0c17981e30b9252a477d81a50016))) (q (ReplayFast.packedGroup 6 0x30ec7598cd69c8f391c1f78e6e8c8756ec2a982c91d2e03b42c5857d093603a4230858f0a0e190c74c8e8d086a3d6472982c709aa132426b8e69157e18d425e4e5381da162c2be849b1ca63b9274cc0ed0b1615f424d84851d323b9670a8e5d033238dc06b8cc89d3303b42c5857d0936394e26d94bf01b2394a74bc0ed0b1615f424d80e908c2163c2838eb11d023abc21686429c7f38f46a286811c7d190e53e86431c8e2a1c70394bf1c82035ca018cbd032a5f5c61146439c6e136406b8e09033232fa164c5530afa03b4074858b2b760b24230849b0c863a5c7588e811d6a3abc2418ee49d2f61ac2a982c901d203b423086430b1615f424d8297052a56ec74b8b331dd216f41638e131c763c3c7ad842d1d313c3e59987c30482002c13c87b91e1b39843e48e5e9dd315f4076858f1ec6091c77396b302ed3a5e16388d70e023a5c7ab8e911ec210cc53e4e979d2e3a347ac843514f93a5e7728e97085629f2772c42d14fb380471d8a7d0336066460e8cb71d674fec0a848d7858e3d7c74d8f671ee600fc7c2842d1116380471d88030ff2066c03980090161190e076857d052e0a5436680e90b1e1bf437682670df6002c3218611038e01340bb46438b1615f424d86431d623a047578ea11d723acc21685bd03e63412321c643166608e47428ee71dca10b424285bd1c75190e7af8eef1d363d9c7ba8f6b047210b40f994728593154c2be80ed01d2163c2c585012b7661ac164849f0df6183c23393d508190b2614a8297261203a407688d70c860b24133800b1e1a090411c8ee88c87162c28285010de21bec3048267080e365433a80190c85235e14a8297261203b40748b33161a235c233826d0e021802786ce811d6a3a8411d8b33161a3ae40f987011d653c2e019963a9e1315942a94f078c16082c32b4f058ad21182781d1c520d608e48ac4eff895a51d4365425f8c22097c94f4b678fa22d9a77ec7810f0623ac9874efb85fa582c4104ef99fa23f4c3c68fce9de755fc5184ed5a2720b048954b6789b22d9ca2a467b8cf63ea2763c67f1c553af611c96ca9d4b0a746da4e878aca32d4397876a9cdb5a542d64dad86561ad26bbc3d30f2935a629f8b2d26b532d6304860719c930f62ca85810aca08843b98623072928e6abf8a38986b0b5c88e4bc3802e02625cdd34b1ad231c245cc63711721aaa596c6070ee52b2e30a8faa8cf719ec8c5462ba66a0542212c62b08492b162ad885295630e841d28dac839301340e44a53ad421a7a50dc86310e9208e1a082b28cf707cc87c46798a0e5f92325c32707060a748ea42c7858e50847b146019df23bbc0f28e9a8be75a2c05c45cd9d9e3dc42858f5a85ab162c280857d27e2241c226849e859314042a085372d7a594c0258466858f1214a0c41c18c0207020eac20f0391072e0ab81188017002c76a85050a0e072c12c8eff03aa07dc10382911de63bf416382b915963bec15e82f116590b1e16a8e8700163b540ea81f71de6015c1058f0903960784752803304b63c2c12c858f0b1a1414280850706f20adc17692ef105620c444187f72e6201d47828427120d07560058ed5039609642c7858d0a0a141c0ea82c705720adc1808376858f002c76a81cb04b23bfc77d82c70b1a163c1bc825b1e163a942c5857d10223c1425084891aee35fc2be858b102212841c18d96858f002c76a82c705923b1cb568f0e83ab002c76a81cb04b63c2c12c8eff1dfa075478787930b9a0f5c67e45cd80163b540e5825b1dfa0b5474381a703d207d47798f090c52182c137953883ab002c76a81cb04b2163c2be96ad02f9072e0058ed50b9a237416a8e8700163b542e694471d8e00d40f081f7040e082c7798efd1e12015c30f85f31e0a10cc52987f110e2075417682f103963bea2f9c00b25923b522e6c00b1daa150c29b8f0f0b9a17cc103820b0ee117ce00596b31da917360058ed50b1e15f42e68efd0be63c24305978502f917ce763800b1daa173477e820726123c1428582d50a8a14dc0a885410a6e0b5431884651d0e3c142198501027230822e6c2d51d0e3b1c01a800b1daa14042a28537064a04f40aa85cd03c207dc1058ef31e12015c30f85f32f6a3c144838427249d173616a8e87027a002c76a81a70b1a162c28085410a864c24782850b178607a40fa8ef31e12182c136862904de56dc33c8f0d098a30f461d86a718690b560058ed52086002c76a82090cf65ab478785cd1dfa162c280857d04b2096c77f8f0b05aa1e4c3258f0b1d4a162c2be8f05094212246cb467b80163b542c7857d0cf617340058ed50a8614dc8b095270e3718543b845cd80163b54821800b1daa17342c7857d0cf709640be464ba7e2241c227849e8b9b012428085070292046224cc04b2d7907362fb81e70c3e18e203bc58f27dd002e0058efd00ee140c0dc40778b1615042be85371d0e073433d8f0700ee173430286091e1612647828461090610b45b845cd839a3a1c32581e51de618a40d480770b9a19e637d86f12a71192e03b867b1e0e3a1c3258ebd00aa15042c584bf00163bf40e68215006e19e458a8b17104a133cb1c467b9d0e0734381800b1dfa085403b85cd0cf501de14380768b9b3a1c0058efd039a1734411464b9d0e00dc1368ef303ca19e440e88710c9507367848e87006e07cc33c88250fee) (q (ReplayFast.packedGroup 6 0x14fc2a8876a89cb19442b484e4aa4b54943e487cf1ba154966eb87d51ba554761938fb8971f1cfc5c75505874e0e8c5a054eb824e01f40ab54c78c66583aa5fcc9707de3262a15c16b077650aa1c9c39312d10f061e0979aa86750cc28854bb8c0a4b5a34bd4eb0d2d39fe39f812906825fd418e46979cfe1f543e48e7a8d231a5c34854a98e8e0f14aaf4f73878e262ca3384ad1ee5262e1e3898b01ce15440c854398a7a14fca1c47bf8f7e1ef42a89772a90b0efc0b5837aa8eb2c3459991e087970d04256856d0fb21cec2db86510ebe0f2c6c68505253a4e5600f81232729518e30e9824a8bf2fb41938bfca847508c5fe5439b0821eea49bc93712bd508e1968bc491d71b2425688eaa8433eac9ce5419865a0c9c67653d9853a2384429884d0a5614a49ec541399460e7c6484a1b864e286a9f7c5b7255655fcab283c330922af29dac5690ed54c0606b93008ac313442b05387a76a4e1a9dfc7d70faa31129dac7d70faa33829c3ccdd0fa6336a6ffc7d70faa37fa997ca350fae1f4c6e8532d89b21b9a994c4d90dc939d633f86e29cdb1b24b8d44af8dca23e447d889b0eea4ca42574e5b8ad6023cb2d4e598d0627da72bc73b296e52f2728d5d109f138e63b687390e6138462cf877d070e39b250dc39f06fe0a741ef8a1b06a92af61a0873f202d2aee55e8abb005d37be0479578819711d40b780cb2df5370e3528ae28e37182c38d4cc5898a12b2616c73b0f812a6e73a87d50fa2389254cce11265e38449968cc5270e396c72b87cf1b861cd472c859f033630b459c92b7073a04949c38e5b276a37bc3bf8e5715362a6471c95df2bb639449c25371875e05743bf9370a76b384459c932d276633129c3d387198a4cb47085387b09e2ce29b8c38700f538e654d8a990aba157c71c95df185939467288e38a69704a41a095ae9d67023c759532f96722844662932d8332395a837d06f265a4504124901aa65b0914123905ca0df41bc8af824324a52aae3bc873502420ec4414892712521dd442d87950f365c24a3145618ac201bc555447d86d20d9c23e8596812f0064010856d0ad2025a987c2b705894bbe0d681a70589493e0f3917ea3c33f4c8a481f324b13f0e832925f048246fa678c04701e12ef61208fc297772ef419a832717752ef6678832b177936963e787d51b49433e7068e229ca733fc3e38cf8902f433c89782cb23ad13a606b84e9052e1bc43798f9f0a7e15440988125102d1ac672991ad0d6208e489a48cf8336265a274c0d709d2130446785932e6d47162c18378a383159c0a496b69d033a048f0912b05b2481a740ce8122720b3491a50d780ae187ca2f4fe38afe160c0564fd187d20fac25e84ac9eeb14eca1c4d518b424cba6a3d3871ab6354426a8d469ee750049664f6b8f9652427b3c0492a4e51143b64f65b096339276ad7691daa42da7b1c73f06413b5e1618ed69ec35cec7afcf5f05b20b6c85b4f5fa1ae0b8c89c4f59853a47da61acf59186a430a7acc2bf058242b20fdc1fb263d3d5e024930a8e8b1b1c3a2971a9e671cecc084f118fa25d52787c8c10c7e588c3a14b1986e24dc41bb4b13963213645894ef58e761eea774c53f0a613b9e2e785d9261d3b96042814e8f6b16443da84c490df21bc08894069dbf169c1fd4ed38816148a759c56b277d3a8e15a97510e26405a74dc0cf1d33057c9d2477b8b3e1f44b7a465d8ef619743cd4e97874e5cf2748c12529613a363c2837a9d0b411c895823923493a0615f82c322d928ce1238a329ccf399c740910b04824052740c247047640c2733d067229e08e48e04e538d62090412391069c8f15a439d87d92769309633f87d30ae12f06bb18a9f953e066c0ca8b04953f2da40cb8afa93ab1b3ca8246018bf600fc1f942c98aa6162c280857d2b7603b407482c90c02275475093f11782127a4eac9d5153e013c0dc4a9f8b1e15f4612817693ab03a474080ed1d62141c0a88157009e5434233826d042a3a8c0f287651d7216f44ea94788c030b242a9857d01da03a42c7858b0a022a7c23f849f04ce002c5e081b9009e54342138467184a04dc0ab860104ba05ea300c26d01d21d943008e851d3608e45994601814600cc3008c3ba9321fca300c03300f201cc3008057166608e47694c258a025c525e0c25b120e4c241058466956b17dc0f98f9c953f0b242a9857d01da03a42c793d50a025684a864a7d80ae079403a48d7847208f476f46438b9e547231ac1ed1e150b2607480ed0aa6190c7488f572b760b2474b858b0afa126c230863514fa10cc7b088d71c2a2a7c72e819b033230c47598cc891af03a40768e9104da3bd47ab803f0b1615f424d8461156a3d946128f630da2235c5e081e104165f4c7734bc19d221d940ab8f33027e07a45e04c2584da3bd4133800b184a3b9c12d8f070bb2001a612c0a303ca08e417b4ab58c463c1c77381e52fa63d8c302869d0522195a31ac0e901da154c3218e911eae56ec1648e970b1615f424d84610a0261ac1638ab5184a18d413a858b097a3d9472086a72d52392a31ac58b0a0210cc1f78f61155e18d425e8f651cce1a9cb548e72984b099c00580ed0b1e15f4612858f0afa05ec0bb825d04be024411c8ee6984b1f5c7b38f8302f52ad67238ab507de2a2c704819b033230947598cbe956b389455a819b0332) (ReplayFast.packedGroup 6 0x497c11a80a304c20894385883d248e4c84244985a839f0bcc0e740dfad6605f2063c0c70902172c06f80c709020eec95b828d06620eec95b828d0671037e06384810b96120406393b31e9655f40b283bb01ce08a440c8b18818f1204063828f01bd19d6a2f832f0ce90cc66da8c1519f20cc4aab4873890e1214b7c46adad6605d2072c267213d037e0b28f4d1e9e507c5e080df0d5a48fcb57963302524d2c39f83410ada4aacab280e48d5b0a24366834704e209cc132826b213e49848df9191014a19843108227107e21cc35684a716fe2c9c92886ff24be1a145ca40e586ee4dd432492ce81bf32bca0f8cdf051a31445098c8d2abe0cb41ef8875106e4fd466e40c7a3be12047a582292b8255f40b28bc11bce48fcb579483018e037c072826d138258cc09483411ec527064e087e302f9031e7a58de72b7e16441148165247e46fcae0957d094a08d41a3909f2ba2029410f826f107a46444058059018e58cc4168e7eac6758f471783b11b69379e7a58229237e55f4252823504e209cc135909f24c2464402c977c8f7f0f1c35e87be8903379c1478481254a58cc2408de72d5209c491f940f16d15aa6146843d16d20ce619c9556ac6712045168de6853308d414c4bf9a48e2fe48325557868a485a6f3cde723be55f26f3c4811bce477e1438f4a9bcf2e4cbb7898b2aae49445b4815f01ce10f40c5853f16fe379c26b91deac43135c5bf55579316057c27e80e7087a5dbcb10975d1bcd503eaab96a91bf9379e9d7818b073a1544a078de72c65503e192940f06715aa61cf8dd2ac6730245fe8c431f733ee49c1562181ce10f4bb78de11b6a305471788491b0955f65c984f924a221945bf4de796b62e5c5a6884916752ca60f2919089031204b108b29051e284e7a68f4f14262f02594d57d1bce32ba509c56d0e7e4aac1d98159165219445095621b06e5c62752cea51bc1379e1e48de7247d52fea5f8c9cac3f52748a455a5847241929d0c26f23211206b0f848127423374b6096fb24bd4e86240961f1e9a337c6578cdd193e336c66396dd1e961de4ad296c107462454667925f247e20dcb0083c90f4e04a4399856d06824e841428a0a890358ccb0f96a9090241940ba810302260444b10873b0ada5bec92f848709124944923932b305d588672f8df11b262a640ae83a10efa168cb4e87250ab2588471d8dc5011e0562b54d6fb2d52497ab7dc56d1cad58ceb0f9633247e0f240948f4d1e9e15b439f83b3157a4aac1a09375110e579caa38a0a9e971a7c72c925e89033d2c7098e2b1c5a378476385a528aa497c48a873b1a8652f430790650902491ab7cd25f2ca6491ab7ac5a52e0d58e6b1c8adeadc30ebc1d48de4adbb3374a2a8cc6ad9b09bcac256c199b619fc66356a9972a2dfc33f8b929cb35aa473c8e591cbd587e5e096c12c3d5b2e0ca8c38ad830a1c34f561fa4be587cb6096a89d8f3b1c70956c1850e2f02b54d6a91abe19fc6a9561f9882587c66e46a98ba61aa2b5cd049225a08e48d356b7a09244b41239210ad531a043428e5cad4f5a8cab34c458ef25652619ca591415170e2e193f683bb1d240ee4c31986631143428c3098671a043418c32ad43450c15f91e6ad275a4cb4ac6810d06385ab49ce310d0a3852b47ce0907de3852b45d14520c208e48de5677a72e5c4ab1fc1af05c958ee24f80f108ea4cd217fc2cf05b60bfa1aec35d06c60c72b1ccb0f00de2d82ab1c5292ac62452addc2111fa5110622085528f6f16e41f483eb095a56ec06b84c50f6e0642a02c01528092fe6244925e97ef2fdc1f78bf883430684419540588ea5012ad2c5a52b4921661d588589b1b1f646c6407b8efe01ea2b1cfd10ac54d2e39f934a93ab17c44ea43f58bea0fd2519c0a11465289e1238a26a6a303b49a8478b864a1e2a959c6d725654b6e2a292daac1f1a5cb7c54858f0a521255ac0371569180624486009ad315446b44f9184b63e427c2c0391f09275e2b389d6a6d350749b4441587ca1052998c3ab2661579e2b59804971b176c5c646258b9e1892597c59b165d56be3eb9716ab4b1f24bb855a183da6082a98c7d92a6121663be88589b1b3f44bfd43ad8fb23632102c2052f2d01ee1d6807a96471e145914a278142289a973c0a525cd43f603690fcab2b156cb1f548b894e522a96ec16f08ea4b72ac1c2ad1ce1508e25d8190a63b040431551978b6a1d24b6644b7896e154a480d19708da2402315c125109618aa98dc3e907d6331277ecefd2639486e1fc849c9da7148476951d7888a0262897d21b225e0b348eb4675866a35ba239c67508e615fc98d8d249203132448043398672508a278c65109e155f61e48ca5247d275e08a89d69baf0e946eb4e7191d65c6a706d57d1c1a1f247384b998fae1f545cc490f8d7655422d3c501121e169c343d2cf0d0d55ae275956aaa531cfc2b2833f2a5119be28096a30cdd55f67068e729cc755f43eb87d51cc555f672e87d31cbd55e64ca8b32aaef2a6c73787d31ce155d625f84ac86730cbc19c8cf2aae719fc994556f8fa63682ab6cdf90fa637eaab5c6512ced559e28b869aa6f71564264937aaac720dc7f25479895a51e2278c08f09e26022ab0c35b06c20c72aafc3a707523232a0cd41919e60ccc6b75557874e0e8c6d5463d8c7a517403c5189a49244fc0f39188aa73)))) (q (q (ReplayFast.packedGroup 6 0x4524832974b0d1607943ee40c788ae491c05f842720ca497c385844f2956120406382091021031e92c925f24a21b748329149039a46440638104839b079c0e694712f55031e123803d0be228cc06381e70fbb4e84930470ba4be02fc22b924720ca1c2c3ee88f7846a4b223eec457248e419405f870b1fa6109c3ee9251089a49642f888f7213e4d4493086cf2b4246440fb881091ef115c923861700a2419401980bf084e35943ff87f52e96078474747dd88ae491c83280bf0e16185c0288fd30066109c24380b90ffe1fd474781e103ee5d2402b91908e1745241238fd30066109c3859251089a49648f08ab5104a4c846b2909f26a2498436794728e17452412385fd1fa600cc7a68f4f090e031c05c92610ffe4c147ce81e123c20794b66862323224b6c3aa844288af1c2c22b87dd24be2246308881984b645823eec70b08ae02fc213906509022064928845b24b21f74444c23520851f76300888911d217ec3ee89d5014249849a8909e9033206411a82412a4e46fc92c8267213e21ce05085189033180444488e90bf61f74bc080a3014249848df8279213d1c2e83280bf08ae1c2c92f914901ca206411a8239237e19a400392590a32494437f96169033419405f84570e16497c07291490c0600fc21387dd090a494437f845b24b2585c8df881924c221cc84f88010d1521ce43981e704da4642439c661037a50a440e4819a6a209bc84f919103ce600440e81bc8fbb00fcbe783f28e17452401f842709021804123888b100602e222bc0bf08ae1c2c3ee86ff2bf11f7612d83ed2f72118a385c4571fa6419401f80bf084e497c2fd84890c02222444588df10061fe405c8235048246fc13191910e1649640f6861f2e9618e484f86cf04f24982385c60b04161bd60e385f3809a05d222bcfd320ca00fc05f84272292180c2f9925f01ca190c92886ff0662039422b92590d8b53dc55a445781ca3d347a780af0ffe4c14a6681e103ca07bc8c892170c524b6c3aa84568c871214a6745f3a2923f4c01f84890c02091c528888b03ca200c8c88d65020b09b484f40eb81d60262060c9c109b2573205fd065017e030408286fb0dfe039492c925129c21464923410581821b3405f906524be041492880ef0e061bd427a925924c2196c32191490be6491c0258ae72792027410986c48c870824024809900c2016c26285ff8afe5a6a2f9d065260e07c40f0921707ef407404e4105a4be131c40c8105052a03a484f80a107ee4964383826f23221464923870b2292079c5194519885614621fbc6f12956549c9309247229200fc2fd8247018d041640c925f020a49645b8842b248e1c2c0258ae72292027412382931649041640c86f129564984923803f0bf6031c11a82472a4e4522063c0b926465e02060c0bf20ca031c08292511c6e2064060925f1382039407481752bf2011c8a493e5248e180ca67842b24b2085c30288ef2ffe130a082c0ef09f9030605f9065018e121c4e080e902ea427c05080c124b21b747dd92470e1623dc989932b229216a408785d3163247ea060c0c7090e2704074909f0142085ca559247007e17ec95f8f9f0162533c3ff84db262e33241fb81992d1d02fe83280bf0182497c14781048a3312141f8c5f5299d04167e986ff24a21bec92c843516e21214923870b23c20a3458840c18d9a3f4c06092510e061bd40829260867317c424497cc820b496430e85f11fa60414923870b2292478412395371339041630e85f108665afcb9840c1890e03045b88295052e35146808247048245248df8263232207b4bdc92588183121c3668033086a10b492c92470de21c2c93091490cb6091c2fe85f2817f3f4c83280bf01824964082925109fa03b40ba909f00aa0ce4b209246867357e47e984331fa6452419c9521066308d434f4105a0ca02fc07280c124b23f4c082848510e60cc49234105886a00cc71e80b10dae1ffc9309305262e4e24923870b0c1e452428c82351569039605180a101ca46fa060cfd300661814a8c92d7237e46440518057020a494427e84f301da129484f80c1100e1ff46b282350472190c7839148820b1814a8c91bf018e041426c84d5090a2ddc923870b22920ce411c8d0705223532082cfd30c0a4b5c8c880572a3246fc05181a3006602c43ff87fb262e1fd408292472ca60cc60bf93e4820b3f4c1f0842d07e21f741f9807500e604142ff833921c2498c12d9446817f3f4c83280c724be284c198925109e603b42528175213e224405f8489248e1c2cb09932b262645242d4810f0ba6466458cd4872bd102fe92c80a11fa6015401980c701621ffc3fd93170fea201486a80bf248e065c38591e1215122460638a1301da427c27984a51122122459a9246912302847e98055006602c43fd880501810cc692f84870662496436e84351c790cc60638e37098e497c1988b19046a091c1209149237e3c1c13388912ded2c66243803301721ffc98293171f0a491c385860922924b5c2fe8b2929950cc692f8487018e0d1c1988e3f09b610b46aa9247048e1c2c8a44331a4be121c0198235066202e412787ff22924c1498b85fd29963e140f292472322182496b4a1389fa494424389c19702136c5b84819890e121492f94e1248d1206243848924a2113c92343399fa645248f081e50c0a4b5c8c84331a37e) (q (ReplayFast.packedGroup 6 0x51c4a65467b9cca19ea355d09b1ff2091c84043f1848e415a1b7cfbb0d9a099c132826305120a341478b3320de3b9c30f913f03ce450c8a290812276196c02c87a30d5623c43f781d705da0be488d836f07e202e21b7cb4b0f7a00941b7513faf2a2642773d13f23192c96592826b1dce077a732d1df03ce07b47cc4d9d9b5e39943e48e4a80df36740378daf16e9345e6888d170f9e33f28efd1411f9a07948c54f098a023c228ccd2431f9207b48c35191a31643e40f8917e89eb13144da84f4a2c337344604f4b9aaa0fbc7064b4ba83e19c43de480d890a4912357c7030d9a3eec0d5826704ca098c1448b331696496c925905f213648ec8c680a1094e01643d1880d0d5d2d2e7e886cd16963d2a89fd027048e43e27ddc2612af13d8e9258f4ba27e091c82d4b4b9e962d2c05c4f4b9e9e121ca55906120263e047fc90270cb63d2a7a7d64b090e120c82c4f4b83ca522a731ce631c290ce605083389e1b187c31b4e659b5e392271fc489204d088639682209c7b4e1c6584e3797262e645b54e1986862f026f3d2c9300d36765778aed0f8e2ba26aaca5107de433a507c5b9141d35369818f9e83274c0c0c94d45afee2db2021d31700850dbe1b787150575345667d8d0f0faa3452509ca7313ab2b3c3ea8ac08173284c4ea40b5816a000c05c4d23aa5a552a683c73f068934069ce8cc58b2a50425c0c60b0b5655c40d3939d2842191c5c04825841e20925c8c811300d2e062d585912d2d2dc6090933096534eec04a4b258786555258cc53b0a7a18bca0a4b11ac1e29f6c1b939c94a336bc7034a139e1a1f543e78e6493ab385c70c87c71c252096b08817490333e047e784891f9119ce04c809d0ada5f22237c53b0ed50fce42f977687e31a145ce42a58b7a38aa0dec61d0c42462a072c3e919890116213840a800f0a944ea80451122096c7e997b924b2001c0f693a0800f0a944ea804504b65ee492c88911fa6001c23f906501ca00cc137919100ae06f42499251086a02c4b238074837b001c23f89d5008a096c44897b907e24962022c2a513aa001c23f9149037a07842378fd304de46440f3925911de109c22a92470ce6011430183f3237e222c401906504722062237d14903ca4e820ded14913aa0a94003847f08de3f4c33991bf20ca00f411c88190ffe4c147ce81bd0bee491c92c821708aa23ba237d149054a2754376800708fe01b401b846f2322015c50991bf20ca08e440c88250ffe49643fa86050c465d2421394df2ffa485a509c9d5054a094c133909f20ca1bac50949d5854a001c92f906508fe09d4134909f237e028412086a3107a4c8405a48e98cbe0904986467384d20a92237c26f054b001c23f9261054a23a44488fd308de49644ea919103da419407280330ce653ba362c0330d8927562379259054a23a4448825b000e11fc0fb930907e34194923975f01ca0fc2237c2a508de23a68a488e913aa427c133949c93ab45244ea925914a246440f39261000e11fca71882b0ffa4194072803d016129468a488e904c65272519c0a92821284e92c800708fe3f4c8f08481086a5d7c249925093ab23a48a489d529392716301804503ca015c216974529b923a68a489c511d246fa4e0c819289a532a474d2610cc2001c23f88e8904b001c23f8ab5138220924e2d149138a49642fb926104ce427c131919103ce538c415881f299641924e2d14924c2001c23f89d5138923a683280e511d1270699089c093ab0a9437d914913aa19a468c49d5854a4984003847f046a094c4e2d065237e039433088e9afd22062152c2a5138a08d482188e8938b0a9411a926124be27144ea91bf048241924eacfd3000e11fc13191912f7249640f690650066099c84f80a10d89271615288e9a4be45243eec24720c90a96930925f000e11fc152925913aa238c473885f262e1f744748fd3138a46fca7280a320c92716104985f049e185430b9263248e488cb5990e091d34984003847f13aa23a499088e310e227142df9190938b001c23f8263237e419405180b7806602da3eed261000e11fc4ea88e9264245243ee91bf1383419440cc03d26a51f76003847f13aa239c982914904c646440f397ab20c90a9692f82a52b764194003847f00661f74105824f263d0a9692f800708fe4524832803d054a1f76bf591be854b4524003926124be1f747e99065007a085c23f82632322099c84f80a1276e02dc92887ff01de116c982809d2f5656143af814924c60a9487047dda29217f4930803720ca1f748c8826d04c6427c8df95131ac91f7601b800708fe079469194cc8e1708d437546c5a9c619ce33980b08d3b08d498540eb80b603aa24cc1492949120601980a118765d2a22bcd9d21a90c3e01b86c4839b17ecbe14105861e154a063c05f172102fe4e28b80800f115c92380c70c1e001c40c8457248e031c3079065229202fc11a823925e246fa05fc457248e001ca559259018e12642d4804b07ce17dc832803d01ca02bc3ff93051f3a079c8c881a900be4af2003c457248e001c063825b2591001e22b9247018e02fc8328fd30c1e109c08291491fa608d411c869d237e498433482672a32001c84f86cd24b247842fb861d2e96517431c4105a0ca03948a48033015e1ffc3fd93050fea217c55a9259020a427c1368a7d2321041637d9519237e) (ReplayFast.packedGroup 6 0x1bc37d8d00817f02fc5c94ebf851e3402152c2a51c2517662ec86a09a0334048ef80969d7b3b84aa28f009c6f017c2b697c69a0309bc04b4b99a11a08e484046c79d7e3e02152c2a509aa132c70143f580720fd2323c53b0a9a52da04bcd010e3e38dc5cc80df1d7a025c03786630d921b1c4758273050e16042c88fb30c8e294a71bc06f012e0a1c3754b9985161c7e71b909d17321c7a7dfc73b27693ece33181a70c223bfa7ccc0fd253906460c88bc09f2349247e58f4f886649025e3cbc71a1d3b0604e95fb0ad2012c22f4ebf9f6608e47cc4ebd9a02583a734d1b904724502729c0491d1d340603786ed012d29f63e38a7493731594396876a8deb057c4dc430b87d20facaba409794fa025cb074255ab222f0204bc28d00de025c12a830a8cb30074976430b851a1bd468b809704ce1964185462588aa012c32b950d257e189237ac06f0c0a025c33486fb04a61a6a357c0491f7d194632986510131025e03780970dea096c30885b7307a4e742c085952ace1bec37f8fd11f221aba37ac6f5051a583a20fc4bd21be107ca0a46f580de025c12d86110de90a9670384c91c39025e152806f012e0a5c148960f1a021a7a04bc09704e25e5473440938686024a70cc54502a9235e00c802b023111be237862e81cb002c46b8eaa812f0a0c98d82a51ca601bc73483c706de039470c80969cd3583c729c28d05492c663e48b94812f1cec10d8b290ee6025c58c4b298c1a5e7245cd14120ba08e48dc46d9a27646cc11c90568b7b011c59442a58b7a0a9413891988b7b0a94138919100de1bec33d88192f5e05d2185ce5321110a9603782831172037c152908921023d3c0f181e71f16424484c87550c0a5ffc75f8ec10ed2154c0a3830a854b22e41528ebd0cf620648c780ef2312129c36c85bd1cd205d4b1a84c300c2126275ec2a511724c6c0378605050e0dbcb07924d0d351c7e3e98b94854b22e41528e370fa61f5c5ca42a591721c7c33d918f23f603bc8c486d905491c7e45c91fb0e3e45148de8ebd20c11c7e03788b90c0a47ec143922316664784884869f0d3613b42ec871ea49b1764a1051e18db24782911c6052dbe58d4a8f51fb96d642765b487d116d922e603786fb23f64224846909d2102426431086610bee079c45c87a11a2d22e636688b8a3f70a3c32c8b0f162e1f5458d4659851e01bc37f86fb2312463c25388190cf616f45c28175268619628c7d18f24aa079c8a251e1894e387a482c9050c013efea6998589d2761949594e638aa25b5a4cec99d00ae548a1eec3dd2f05394602e89108ebb0124af546738e9a1d743394d378eaa1da4ada8673a73219ca68ac0572e912e0698b92229427160474948eb8e76540236fc58127851b562c18d368c8f03bc33d436f9f7e1b7a06fce631a2901be36a806f000e583c06f8a1314f9037e03780072c1e1cec06f827311d5037e1b7806f000e191c06f9795273a2e041388e509f774cbcb908db486170c2c1a24e639cc61f4c3eb8d109cc733e43e88cfc972316acb43436f800e01bc8f0836e962309bc1359794959715a404e48ebb06e1eea406c60b1a3d13d67d98fcf04823e021b7c6d511d60dbc1058207052220321b7c6d51722001c0378d1511d61b54731881106de03bc0ba81c909e9284e39d8273050e0a2c56587ba91d723ac36a800700de583c39d8a13034e09cc77e87bb0c2e185430585810b2212843b58e632eba0dba36ac0071f7609a436a48eb800e01bc58846d5800e3eec132979500de583a323c6d524a61b4492a40e58c9e191c2f383eb11d60392323c6470c9e505c13994208dab1b5436d925a9ca3164472851e184de477e1359199af2a583a89fd1a7242208ec8964fbf9f7e1f4c3eb8ac29f7f29ac3e88a74959b535c41947078e0e60ec8bf47078e0e0794866912c8e0f3e640f18fbe8dbf2b3455f87d514dd037e06f924d0da2492a06fc6d90dbe496a037c0df0e0e07dc037470781be001c1318fba81bf037c383406f972201ba06fc06f0b560a2414693090942164c06f4d9d8b563672383c0071f7601bc146828f04d2099489f870709d6464433d83f710314646bca8d16a27f16ac3818d9dad36127a528cd9d14a1115e21984568d5f069c35750cf8b722f0240cd1911032483c0f19140a1833dcc5e05043945a2f027a7d08103ca4222773cee7248610d47e4406f851a0a24356806e9dcf10ac2168fcc80df001c03782691f75394e84c81e72101345e68b8e530faa1f246894e3f9b5e446c16090aa9b5f0afc16b90c09aab03dc0a2811892271cfc2c3858d012a02742b48912903346440f581e7225920363b6944702e913d68cc91df1c7e46321b7cf4f2496203482f406f86de1b340038289051a0a3c984913f01724784383899100de098c1339043233220648ef918b231a409c19c908880df2ccc05c8991261247ec82188191dce09b413594a109ea2f040379469032113d605c92ab220215b40348e0d09ea11941f785910b2635546d78377281d3b9e8ef8ee69c1b383486751fba48a416412091b4a3c31c0ca9386511e9e2064925905f216a49128efd199103207b4929848920b91ef63de80a9306944fe144828d15964e72773d171231a409c46a918695975accb1546af8e764e743b6937d0c5e2b2a1b7c0070d5e0dba732c56d068923c630f85f70c6e))) (q (ReplayFast.packedGroup 6 0x356c25084ef0cee357c31988fc80d305d4089886f021a04440818b2713e227cc2b680690252056439f959900da023c9658b0d1a9615ec2be85ab0ab2154c6a9841107de50d44568893087610e43188633098e351c9558d5f28061bcc2b1406982ea044c43781111a422c9c4f889f31a5201a40a4808f259602346a585ab161a27dc6a98ae706520fbc905838d012101a6694856d18ce05d40818d21164e1004698975b053a0244193837f1e323c6c8ea8dad05160514b598069161910066948175022621bc0868d2102ca50444fb872501220e941c6894b26d6358c6ae840126ee48f29b5c11310de1c945998327071a485c93183432d661d7ca3a4d5d873a27dc3928b331ab2358c3ec80911cb20c9cb354d5993ee252c0484d49929627da632c15d2fc12f5e1c6886893df243c6ad49ed961a11fc5998d5f1cb218cc26b86e88d1f167caec41d183a24d54347490190ba51ea437cd5d012221bc0cd8bd690df2ce44378c65087a02ec4f789ed1666577cc0680d71a922a649cb89011ab121be0cc809089c7138c4374453888a114c2a94f0d83d63c3287ec62111d13f7e0cc89389edb044ca304e9d9de23db40f98e9c8e931d242ed8321063e0d64b05492381de3eb2315d0fd1fbe4dac49142a58c560a92a2fcf89204607cc83852c9aa5e3bc27fdcffb1fe609248414ffb848a090c7fd41158ace045286fc5b71ef65a8c2ca90df0d353d969648f64a8bb0d8413b8318a8b309a4133931aa8a345b494c824720f5045608a966298671cfc0948c3330862af2a26c55f12551b8626687a50d4e23e437054338e5a0ab2a14c0d928f1429e25684e71fa10b4e1f38d1d095903060608b752c422e4a168d0bf05a20b4c15e90a6a82b159c408948d2bd660721bbc16506ed503e6cf8e6f1fda37e2a06c77d2eb15006abf8932a7cb588ca1a4f4b9e9652429edcebd2ac62d9a9ecc4d92a9d4f0e59d937116b54ede59c93b582065c427d7d1831f5e07bc8814d778cfe35dca484519814614629d0c82125ca0bf271cce390ee5486e1f483e708bd020604098469acf1c946b344eb89d6486a9ccc1e31f493fae8b1922b03de3faa390c56d0e421db43b7932d84224fb25ffd32d17fd14ee29d854f02ad4e5e2ce859b15314e562d4886aa7130a741c391eca6eb60dc77a4fed8efa3fb2870d2e528a24a727f6c3872b292dc63bf873516e136b602f91ed25ca43823c8c1031b590aae3c88fec810f41dc3c9907a80ff021c03f818f005e0aac19140258052007400a802526a54d6615b8820a6a75abcaf75343910e3e3c5e181548d97198c3654bc3803e2f0a390d6ad0eba053a33ec7210cf94cc6a2c88bea65f1354a59462badce2d820b3c1670c554cb63a893989f4f4bac26d86332d6101a63a987650aa601a47d3912321ee07b47cb530baa9e4b043a14167824a16e40b3810103160ad406b85db0e264c2a991c55730a929f653e8a789e97231447f92ec9b5f0efc6b2c97d1e96600a3d2c4cd0f4923c60f388f08c8710b432144b18f9612c2168c2d11b5d2e3e0198d6493731ce44dc464186822e3a110c73904410f2e32083ca88e7174423952dd804e4b72989c37f27b130f62c38c3ca61b1f5c996530b8a0e4e5286bc1ed21ad4c1ea0e948894170d045054b8d8e7a2e32980c79f0ee14bc607384ad28011e263c4940ca5db1f44ab9405f8f86017a96dc4d516c14b3e9528bc0a57b065466351e183324782933c0d72602153cac3524d833254ca920d5931605488e81e8247222d47ee576819b16d92e260738b88a3c3066c5d351df8ada11ea8e5c55729f946f60d681ab290a290221bc7d12365105620a8436a367553ca539548a33315943b55191abb6153c980518f83362ed23f2c4ff0b461f928c4d5931c4515e62d28578a2833a545ea50df8cc64cda7eec2130ee518b60ae862c9d7b1f1475e4ca59fba3e242448fee8f3b1e749cb93d2911f1c642e2488d8e7e04a41a0831e8adf2234447889b0c7e15bc2554a65994a29922b7c56f0a214276b2f8aaca0af1a043428cc8942b1dfc1ab465982be19640118a148cb3057c50a86590026008402d8d4c9f97011ca1b4fb3865236e27d8cd892e3e306260dcc1b1f23362c1958dba8a6b16c429a4ac5a7a635f2186c5a30e4a2b120efc1df061910a605184289f0f2124598421b84c6086a532ca652a1e36ea721ce431c693dfe65983b11b713df60518429015d3dee28096a69c875b846594a6594ca390a7a7c97d077e52147a5c27928d5390e7218c869dcf4a945e5489991321dd4b364ebf8e4a571a75ec67f2de938de9fa83a72a393406ac9811327b52ef61de8e8c97170e9c1d48c90964b0e747e04b118b4a1f9a4c8c5a3286522467bf8bbd1f6117667bd8f8704763df20efc1df047608e4839430da39640e4123911283bf4594120901e812f13645b14007800e017e04b826d00bd02e67a580b883873b9c7c8406f8b9e176202fc09704de06a40e181ff2636017c592960f05122ccc037889104c63ecc75f8ebd03be3f2a0e1c09704de098c1358fb31d7e01bc68086ff051a0a245998b1113220c3498484631a8a294477392671e9e070a186c8b922121b1c36c968b03e610d43d1908116f6129c9a18b8a820b0c3408241df80be4aac2b681df0b9e60e49ac97391c6d3f2e04a804702e93d2e7a58a509f67) (q (ReplayFast.packedGroup 6 0x1afc539955b04c20b4c5308a6d095a006c1f58509020e502452e895f8ad23174074965a92a317742f585e70baa178c35f8a732ab609841698a6114da12b42da83e7003600b4ab29101056e396c5348a0914ba554ca04843f02060b8c16782db02ea447cbc291d8926f066c4d285dd0bd6179c2ea85e32ab624dc97588cb10fa0df44ba8261095a06644b695db01ae5cfc098839d2f4625e249bc5dd0bd6179c2ea85e32ab6098425683eb12a252442af8199126e260a4a8c8c511fe24f40cd8982927b0984256856909ce429c90d86a50c624c3249bce9512d916be35f8a730b5e2b0235fc26107d21afc25648938aba523a437c59f09e312b42da83e707d627d438c87950ae21ddc3be93ff02ca290c4378a0484c3098449b895084c3254413084f090df0dfc1c68a568f6f516404845c98ada4d74a6a44f1927a257a277c3db00bd098600d802d0bd64bc421e417f9bbe37641f78dda819f060c973409184c22654034c06909e221bc2ab859b02fe033c0488b2b1126172427792b7078a2c7c19383bf16420a741bf89f707361c94b11885289e305fc27780cf1656224c95b83bf02be0e6c41644ef82fe13bc579417f89e21edc0348091033205fc1cd88fd82ca52ba3dbc0690f6e493404847b7812213c4067806903364e545ee897112de0e6c1df8e9a89e301a44fb859f0b922ccc43785570e4a02440cd8199071a268447e84f11742057c9d48bcb0f6e040c9e28bd312fa0e6c5e694612eaa15fc265914092fb01a459983bf12fa51ac35280bb01ae2f5499895f28f6f172419380690332066c5d085572626214c5e6829b1e9d13c647e886f13ee17243928069012206642cf808f0f6e267c4ee816509e24f14276810d0222277ea1480f089e301a42cf886f0b921c943db81990aae2ccc63084f1020604443a18e5b0c7e28fc63144f180d206642cf85c90e4a1edc047819b13420e342ab8b331f5a05dc2bf89df0b5a23043ba8c2509e231a24efc06909b2132c634941b18c527760348091033227dc2cf886f0b921c9447e87b716660e6c62d877d2c465d623dbc56b00d2066c0cc89a10b92049415393a90f6e4a6c51595df02060c944f0931313b923f643789f70b921c940348091033606644d08b3313be279c62f8bd113d210f4153980d01ae23f469649df90de27dc2e4872500d202440cd819913420e34599843f13be2e845e9815f278a5044081839b0e861cac4be9267114e15d43528bd5113656224efcb3313ee1724437872500d210fc048819b033226842cf89df0b5627b44f78165278a5f5c08194070e86318c31f88c1296927be2d58069012206644fb85c90e4a2ccc1cd8c5b0bfe2ab4597891e93db057c153839b2821277e2e480691666318421e82a701ae23f469749a1819e01a459989fd13f62f74636980d2bbe355c21f8d4e8b9302442e4806889c70cfc271417fa72a05fc4d0899f301515ee0bf980a819f02442bd886f00d2066c0cc89ed019e277a4f6c57b10de27b44b8896f17422b5c2e5839b120127b62bd886f220204a41f389ed133e52c457949ed8af621bc2d485cb07363db24efcc59179627744ef8e91163d033e59983a713ee4fd4493892f0eea21f406797a51791033e034859f0af621bcac98719055e033a2bdc069012215ec4f689ef0b96066c5e58d49179127be4f684ef012254cc03449ed93ee27b42778c5713da13bc3bc809100d22ccc1c6894b2e2261bc62c49ed946e15ea47ecd472ea9224e048806903362b5a2bdc4ef012201a40cd857b18b62f347da8b208af70244034819b09de15ec5d08bc913ee252c773457b8efe01a42778b330af6315c4498c590766040cbac89f6912702441bf83a30efe2ccca8e88348af702445008d4901220dfc0af877f00d2155c59989f72d3a040c1d99851163d13be048819900d1138e15695c9260110ee2ab859b1aed10e61c692168803519c978973e86a75184bed8a00819f280462b406980d2509c690806917b22c9c4f889f31666033c2e58d3113ee3fb41cd890110dd033e6908d29019e3a6443783531ab2358a1a9c9f706a634840348bd9019e3a6443781070ab634a41958b331fda168c3928d3110a60efc1be8d6486a72c9c6948d21053a4ecc69840cf93e62c9c4f880cf1a52613c1ce806917b234841958b331ac627dc9fb892f10fa02441c683de80d32c9c4f889f300d2057cc0695df27f610f409294af1aa6352c05d80d710de356c6e3937a80d310e403484011a52319c6908165295e02444fb886f074a0c9c4a587251ac61cec4ff8353077a396434f92750eb64862034c069080234a46338d21164e27c44f98d2b10de10e404889f7074a252c3928d630e7605942d597d70ada032c1a9828b077a5c6c2dd8b0d04de1d6c3b291951fb207b4938406980d22c9c4f889f3010a01f421d811d0fc6032c1cd443b964e023c6a589f113e60214c05886f0ab2023403684011a5234846a983ef087202444fb894b0e4a358c6a88785115a224c47f96a513de27b221cc39b00d110060348b2713e227cc094815907661cfc1a094b100da023c042807d020604344378d4b0fc615642008d5307de50d445688932d4a356ca0195a92ac20e6a200c9f113e62c9c09494b110de05640478d4b0ab20ecc03e87e30ada566458683410e7e5c94034817300da2ccc2718475179e) (ReplayFast.packedGroup 6 0x1c944c88a3c8e4706742e587228f6f04dc08987b7145d21b6162839b05120dc22f1c1a7035a58b2015c19d0332178c1b8802b1396194e39d87d92b562792015c2c5033a066c27083710d9a209c0d581a7035206b401593a90fb2521476a839b046a21b44bb834512f6194c14e9047240244ac478917c90db00ac39d83710fb216e42f480190bae008409293ab0ada5cbc39881511c8e02649e684e90afa33aa015c19d0bc6057c0cd82fb09c2209c0158019004e00844cb896527564a6c9e28abb15262a943f4c725087d178e2f1819d03360664abf9401142225aa3dbd57f1311178e17d82c506fa13844138e370bc51d2e1d388688bc706740cd8199005600640138021128626a47da897685f71d2c4c982fb14aa06740cc8a37138d0bee1a382c507360bec1b842c58fd20b1452a84e106e2209c0ce87b71472178a3dbc37f034e06a40d68327053a47b48ba911b23aa1f643b28ad123ca21240f3899306862762162c2c502061fa42708371104e06740cc82d102be1edc089886d1496251c2ab985709d2504431f8a49147e291a436c19d104e13843f482c503320b443db811302061df4bac8fb516711ede0ce882709c21fa4162819905a2057c18a87b685a326ac436886e858b138441381a7035a0b14168486d8efa040c089975913751fa6a9d8581290d1d2e0cd819c8c97564c59c44e1833a13843f4437186e2067432587e88e6f53ec034464b89c20dc60ce864b06e2251c0cd897b1f6a1d2a1b8c19d06e2059449b896503324ecc4e54371833a059449b87db0e6e209c0cc886d071a167c0158019004e008449c8371076a26a40cd894b0fce25acae589ba86e3270c2f281ab034e175c0d68371073201a434d828b0d02266c49ec1b122d121b61dd92b71f82066c49947378c96067452a886d0e6d24de0d581ad177921b61dd8fc112c1192e0ce864b10da057c0cd899330a22582442c1312bb521b6325819d033621b4c2797a7126521b6325819d104e24dc0cd886d070624f41938fb9110924f6325819d033624f44bb8a11126524f632581252afe604c4a1486d873a0e7c1d1886d256e265a436c86d2f4e25da49bc4e10c9724dc3254931832e0672325c19d10de24c40d481ad0c960e741cf89a70e8e04a4191464b938e0d1cbf689a3104e00ac00c8027035a008449c893d2afe26a44a898150c952546010802700560064abf89a90eb60d0cac9899b137625a418d8aac927b24e44d18827138e0d1c0158019004e06b4010957f135260549c44931868e209c0ce802b0032009c0d680210fb624c449b89a3033625acabf89a907923d6249bc199033924c61d083a3139522160cd89971f6a2592437c19b12d5209e0ce87cf0faa2b441b78a2d033a1f5439b47e98332268a3a5c19913551cde0cc89c68e47066c4bb45eb83da3e522f1c19b132513860ce8a01033625ca17dc29512c106762f58a6b143221bc4df819d145a0dba0cec1ad035617ac5358a1910de26fca428a4f158621b4518839f053a1df43a585e31262067450d83df0ae621d443b887910ae218c427877519ce0bec1a88aad11561e6c55787190e3a1c8c32f85a90aca564c692898d2dfa040c08f8885157e0b94294873709c205043f481e5104e5332437c1ab035a21bc52781651779226690282cd22d121be561874b068e21bc02f836f07360a544ad486f82ba1df40ca898d14363bca436c747035206b41e28131064520d63c2953a85a3069c0d682d1217d1ede2f485d70e62235c97746bf864e2f5a2f5ca6b159217ac35f474b871a2b0a35fcac9143229ac2f18ac3071a1f243bc83df10ea20dc41a8a311de626340ca895b142226fa2f1c3270bc628c22f5c3a9074e0e8c4df8a310b96293a2f3ca1d293642da162d7610eb60b12168c1a7035a0b4471f45e3866a55fc4c645dd871a2c422ead231057e45a21f5c3eb1b3d13c6093874b0eb65f240ab43eb9b0e13c41f545afab8201a2278ca0118fe06646c344ad8206008a1f5c19b17dd0fa60cd8ba287cf108406995ac879b006c2b694eb029e21b40bb43938d660fec6c9430b87020e4a169c05f247d0986121910e805b36245008c8103323682014c39900d1008eb2e80688037178c2f385eb0bba175435f886f0036556c4ea401b80360c2c1e683e904c20b4c35f8a99156e2a142ae893c80370c2c437826105a60f9c880898507ce44042ea826105a61afc2f1869907d61edc130801b005a00a42ea8023085e0a44b4443eb861621bc49b85ae87d3098425683e707d60fa42738c5d01d23c12185c3cd12a21a9413082d30d7e2b0454e8ab3158e26942b2867f09e2247447f86e51cea131c26b86310616261c54443cd90de2544352826105a61afc1f385e30baa14244af896d15122b0454e84d707de1a64563867f0dca4a0447d87db11321ecc1e6926492db14244af89510d4a098416986bf0b3625b453f8aa1293e4bac7d388c513a623fc14889eb0dc925b62ab850912be1afc49e8a8d087e287c3928ace92bf098416984ad00360fac4af493d90de254435282612922136446288ff2b724bb43738069052224f4548863313b521be4378a6912da28224a8c2611fa203b498d486f8bba17ac2f385d50bc61afc539955b04c20b4c5308a6d12a226042af949111821dd453b867f10dd25b64a889810bba17ac2f385d50bc6)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x1a6e0ba95f11bcd148e29191bf207a090c88b45d78c7e4f922a5c5d72d3113ae0f5900a881f103c0f8924e881f43e40f5912c86db3d8c2758245049240621b5cfeb06d607c40f98fc486d74d8c89c40138aa214fc00987db0edd004e00985510a96151429f836b0ee218141b6839902ca34fcab3817326c10db618b801286d7004c2a8853f0ede006c33185510a7e00643d687710c0a188c37585ed07323e6438b401390420bf49d088c70f0e0dac9ad801306da50ac354436d8aa214fca95401385fa103c009811102690dae9d0882105fa103c048836d06d6004c34d81350122099c9d7469b85fa0444207469184d20242337c245049240422efcbbb06520ccc19b8bf4881f4e8417e882101f6103c17e8821118e03ec9d085df00360064093802f0bc2176c2e9854b0d221e1c2f085d30cde1a82348c01b0b564b72337c01b26a656f411682711fc5177e00d801927420bf441080fb024e00bc117809082db109c32b40638036152c2a2806302da4b64017446987220e2c67e41798b525a8c0bc94f504ba4c1c34d42d1a7d6381c70e84d11c5505e600d872d0b525a8c00c81791daa583c39d85df297a1dcc34895ab08d105e600d95692c061cb42d496a30a02006497181792c1e16dc39d85df297a0b443b983990d22228cba8812d287905e639692e30b5224dc0bc89310cdd24de3db806892633d0477882d71da1248e6f78155024604a49bb48f18c1a5c9a46bd6e316d1233eb0787db1d01229e4378edb1e760b3478a486f90de3b5c775486f857e0b64792486d9e823bc415f8f2a90cb15b43b8484ba8ce172c15b9484904f209c82982cd207d209e15f82d920891f768b6823920f51edeb518f7b0d3619a4964474ba0e2458c11c91c88e4714e43b746998d3246bc15f91a28d330b64166919e8bd300dc0f2899c8203519c1ac81008bcb3ebc2f281e9273117967e281e5227105e612e81788bc716d427c80bf1ed1177e00d953d0d36179433194208b87444c12190388a47148c11b95a48a47452411e90228a3b14748a49023049245a228ec51d0fba497a28ec245048641da275d159048641aa162d057058913862198634888b111427091dd059e48ba270c44505b60b049014445a1de431c16190d2819f187c067440b888a3c221b8c37121490bee17d911486e342cc1208ffc85f7459c120902085a3165c29c8543165a5ce2162cce10d06332a0dad12122b60b0c89940bf817e21940da84d316fd06d64328b7c833b46c4918824120a9051e9ea849c804f006c00c8d708043006c42e884b2b8500660ce8027036a26bc00c836f145a29f200cc027129a06740138a07028e25fc0da89af00420064be582c505f620dc2af8a75278a297c1b88a41070e2d9c1688a6e86e306ac0d685cb290a28a453c8b2527ed0bee53a88a727a64e7c53342c5804e008400c81b52f9626bc0ce814712fe157c53a859f11ae253416284e914c60b4445f8915296a57cc52d8a5f0a3a5044275871906fa5922168c837078228a459293f7145a29e2162ca75129a0b4445f82c5078228a2168ca6f0abe29d42cf944d25d652442698a5b14be298c2388a7a858b2c9441b93f7309e29e20dac027028e24c44bf414785f6051c013856d2b4e29d4503819d06de0b140da8a40858b0b142cf8c65267e26bc48f847b115e040c089985714cd0b1638c82c4836b25340da81650bca175c16894fb0d362e42168c027033a281c0a385e9034e175c0d682d1305a14ba0dac027033a281c53a856d028e298c17d8a6f06e226bc269836f2b4e167c2f481a70032175c0d681b50a5e395438c873128fe3194ab48d1b148259e420541b5820606d21b8c4d3087a11ec05d811314ce3c4425891bd14f1051e0a382fb804e0a3c4a64147804e281c0ce814705a2040c1b78a750bca175c08982fb14ce19dc34d85570e4a4f7ca7d877d14810bee0818a6f0226299c2ab9857129a18fc5c888c114c6134c49542d182060dbc5378a7514be13640dac11314ce06a6aa792c130ad051e0ce836f004e29bc1a1856d14ea281c2f280190bae0b440a387650ebe178c3928a67036a148c52f869927024f020a3c19d004e29d42b6834306de051c1688a6f13a217940d380190352175c17d8eb314c6134c31584ed1246297c34c84650cfe36546808a4c85f7009c4a642d194de27442cf8a5b2b161a0403482871299051e0ce802714de0d0c4e8856d14ea281c00c85df0bae00840a382d114b6195c04c8ed309b618cc0778a670e4a4a1a168c08f1299051e0a3819d06de009c53783430ada29d42f485e50bae1d6c3a7875f0e620b4404795e5036a13e452f869927810b464e880190042296c04c84db0c6603bc94442c58e4a564c533402b8b862ae2013c19d004e1c8c16880270056040c17d82c506fa1384413819d0f6e155c3929711132206643be8371073226aa168c4e1064e009c015819d05f60b141be882705a20e643a5886c85a30664168486d804e06741b88723833221ba1b8c2c5073601a4015802705f613841b88827033a17a40d385d702261cc40cc89cb137615b43ec873b1c8e5cbc522872528a223bc3b54027833a0bec162837d09c2209c0d581ad10da521401383270e461d2c4674723946e21b2013c1ad035621b4a42802b02060bec162837d09c2209c0ce802700421c8c3db83b70aae) (q (ReplayFast.packedGroup 6 0x28f45d9984f15d528f651c8c1681ab305c06a8bb3147306641cc40d581aa302c9d98aea81ab305c1cc87cf02be03540c5811b026228d439a93831252216c95683ea81ab03545754a31a5ca221c55e4a2f887a036c07087e3279928ae04f8abc80d359640344235846a4c52158c2350561152e11a854a8f6f08d43db4525846a1492514c23521bd289611a8f64943f515c0344025804a01a2037c23500dd287611a953c943308d47bd4a0f846a2d2a356c2350d59245e11a8916941b08d472c46a9846a1aa2504c2352acd281e11a8f56940b08d4b8741fb846a07ea4fec2351ecd27ee11a8d1893ef08d452949f3846a581a4f8c23530c527be11a986893db08d4b5949eb846a4c7a4f4c2352a99279e11a9306837708d40dd49e1846a608a4eec2352f71237611a88dc93b708d4bcc4671846a19c24eac2352889205611a881493a708d4af849d1846a53ca4e3c235292d26fe11a9446935f08d494f4909846a4c2212dc25b00d110be11a842e84bb0974034425984b201a2127c24f00d1094e129806884a30944034422b845601a20e2c2350389071e11a81c6852b0a540344293852601a2144c28900d11a5634a80688d4308d43504233846a08ca1cdc23507350a461488068850b0a140344229845201a2116c22d00d10a1e14380688d37017c90b44438efa057450d43998d3601a41438b92818f24e44df402187d61e843ed8e2b004239e41c6800680431e8434d80691c562afc1cc83eb1bf2583c3ed83a3004230fc4d78f551ea64adc66d900d146a04a473f873f06824aac2d4896b22020c8448481150886031a4d7cb93004230fc34d806907321e843ed89af0792270e0948b3706820ecc99c8c32935f00847da8c3e804338ac34d8069073237e43d0960f1cf20fac55f81951092503c66d8a3502be04c45c98021273d1a6e34d89d31c56589c71589d11cf60ea44ea89c713860df434d812907be21d4431873f068227646fc877f02ba0d5414d89ae93b30ed43ed921c93ab0fac34d8e2b066a0ccc61f8d0f02522cdc5c949d193a21a6c4e9d2a519b5274611a89c32f321a6c7158195187e04a41a089f8938f08d44e1869b073626263e1898893870fac4e18cdb1c56589c5c98e2b07161a6c11a828b06820ecc68793a72d660ccc89649c3a54a1a6e34d8cdb138e270c6fc49cb874e51924e3c9c70d36336c0af8a35046a38ac55f838100be2e4cc278e7b282224049c18e5d1cde249c2d087751cf23964b8349c7846a0e6c34d8cdb13870eec7e08b928d3738acb138b93146a38ac1d28235157e271c72e85ab12be39bc1f5838b13860a2c68793a712d221dc42789cb290e1a6c87097431bf1272e71583eb064e0e6c0b281771cf2040c39282ea9387270c1f549c7946a0fac4e389cb1bf223f473749cb946a38ac1458d0f065a11fc1d282350716270c73c8e591d7d271e71583a507160a2c68789c312d221dc3ba95e11cf1270e715838b0516343c19683a500be1f0c11a839b155239ec7158e792c1e21a24c4c10b2c1d1ade1da86b70d3f0ed4afb409f803215b45b5809f0b5225d448c8d00813f1f0c4588e2b0fb62dac718859f0e7616dc1f580190ada3894392869f013e0ecc9e28a3502ca31946f1409f8b561c94081810d30ae503431f861b1bc6230448d96732a9e0df426385710cee4ee424f898927d6162c053809f0fc51a7e1f58e311c4a1c9471585570f862dac70a843f1c121a7c081811130ae396c31f8a3f1c3d1a7e1f58e311c4a1c9445887c31c56167c5b58e15087e38240478159146a31946f1856d27fa346c0a8965d19f61d6c3b280690d3e51a4b4981b127e2459a4ddc5a30e4a0ea43bc97289163370465888558fb65e9c4dd87db2f4e314c3e18ce10ada272c51a885519b6270c39d88b119ae16a4680891912ea2c1a458cce107d60e3451a832d0e4a155c4588ca1073e4272458cce11cda0594ae08cd100d222c446087750ae24f1416248b1abe6271a42accdb0206044c1f58cd7071a0c9c3929857281a22c46508855160e5704175828b00d206c462949cb99b6167c1e1937f0766208c62983eb0206044c14d8333071a4c8c66b49c7a78a33224dfc96f02cd26ee1458b06935f53b432049ab8ef20e34b9649a9930e1dc24d3d1851f8e48dc91c934f247526967c49069205244dc83846998d32441488a82c3220d268e11c882687e721c41f949a183d253ba4cfc05f24bd26763428c808037006c74d457b803615ea271c01b09c5240600d89009337006c98e40e38036038a03fc01b00fd059e00d8166883f006c20f4997803652524cac01b141d264e00d8d4c8327006c0c9498d803650824c4c01b2c751a1e00d86868b4f006c2d34987803631224c2c01b1df9260e00d8c3c9303006cc22497f8036505a4bec01b2a6116ee00d85ba92f7006ca01497980362d3a4bbc01b260525d600d980a92e7006c50643ad80360eb235bc01b0d6d25c600d93ca92df006caef496d80365bb24b5c01b2961259600d8e768807006c201411d803604724afc01b1a55254600d95c2831f006c0c7479780361e5a3cfc01b0f3d251e00d947a9287006c966412f803604ba49cc01b27f51b0600d86c0926f006c99a47e380361f8a1cac01b072924c600d8faa8e5b006c962471780364b422f6c01b0bd900be00d802e8dd72894b74823b2445) (ReplayFast.packedGroup 6 0x127ca9684a1098e36441f686330ab21052359c0c916761e9c1f580c90f962fb41a0873f02520cb463e8d85128235e41d088850ada00641be959912d64ce40ac83b319da366c6c8806d2e4a040c2ac86330d660f7c6c98879148234749c584c726f236623d3c0c90f962fb44be87a71b4525f63ec93ee8f4f22141be80c91b0a0cb463e89411af20e841ef8875106e218c40d88770f962fb41a0815d0ada16cc00c877f0f4e2854acd8533043a0ecc99d94eb030a1f8c0b88d9b1b4202ec056846b0fc9250606487cb17da2504094873f068236141968c7d076a1904190836512fa0ea4adb8da292fb25f406487cb17da25041da864106ca0d04094873f06422214adb89d892fb03244b9c28f167525060648d851b4222141968c7d06fa35bc1d2894107d627fc6d193f5125e21f4acd8969051633b24a0c0c9065a31f46b78d85074a36840b28029110a1f2c5f6856d00320df434083df2b3621d443d883711fe4c9c6d1873b1cda5c6c6cc86a52a921b8c26384cd09a218c46c98d9101964f14047810d17b52216064888507d629244ff80c9065a361444283eb11870e6c14a959a910b032442ed56f1b091f2e064832d2c6e31f2196c0c9065a2cea31cc5a3055114d61488cec865b0a1c9d9839a819314d4064863912820cb231cc53501920df40c081972ece2f8c6c480290b3e18e46c58a210ef221743e58165295e39fc14787da90bb03246c48a210a6a167c01483b51b12362c3bc837d0f9735ac4e488288c73032429a81812ece00a40cb8be30c721f2c39d8165295e360c6db8d3f0fb21a941f585571b1246cc7a584d31afe5c046c047cb877a14d231cc7c3155117c63e584d32dfe26da29ac39b01920a1c59844a987360a22185d86713ba1db2149c6bd12f9032625480c903020c2c3ea85f084570a4c1a24065822e14044a8899300ca2652064c0c900320f1c09740c9940203243e788c28193060418585a90a6a17c41cd8a0102be00641be819b17e62f841d18ad910ba0a3c1f5817727b625445f3822b019117c650089728a6b28044b98da51402230c2cf80290336172c53544b1ab962ce2254c19906590f2e0cd8b3086170cb41e58a0106162f8c2f8830b14020fa46c1828f0b3613fc6b983eb309e362c31c8d7f232236042589581095214d49528d6a8c731dfca4888bf106e1e949c18d81110a35aa2f8cb310617066c2f88a0117be2f841cf8ad9309e2fcc143828b06162ee22f8ca01142217c21f4c5570abe2faa1e5c32d079600a41f48639128129b61df8fc092834ecc5984639940218e44a089730b36066c535ca0106fa2f7c9fa8ad91393249c3ba97070d020a3c1f5497383362fc24a0ca011187066c5f9463994020efc7e085f183362b621f4ca011b06066c5f543cb8b960cb600c8c7d065a0f2c1f481290be20e6c0b2873f0ada0d04ab088c30e32564c63d8af5166e53ac99c8159076631d404281030fc6502431c48c3865a0fa4094873f0be20e6c1a0956102ca0f2c63e9767068215b4094801912d62cdca75933902b20ecc63d8c75010a1f8c21f863998ee290407596f08be332040148c710efa0cb41f48129079631f42cf801906fa2bd44b58c7b0aae17c41f58b6718ee25cc46088c30eea4e2ca3b879b0e3219dc2b6834102b22e44677933900da31e4318938f18e917c614a8af487d331cc1f48c7c865b31f41968ba3033631ca196c32d079731f463987d519010cb66378c7d003231ccbb383cb12be565ca578c77065a31d40b2859d1906157426a8c71173625021e5cc73079631f463d85f107d618e4641832d19020e6cb808c7909a610dc35289c88c7318e464045f198fa31ec2cd8c7318de0df42f8871914d6320c3f38c8094d70f2c4cec9ff073517c663980190be2320431c8c830e7615b43ec939306b20eb231cc3cb18de4fd43bc89270eea512c31c8c768be30e6c1e5cc6f18fa31cc0148c8117361f540cd8ba3079631dc4b988cb10fa566c1be89690be125ce00c897318f6257cbb3497398e616ac63e8c810faa553c263959b04ba4ee463c84d3052a0faa31cc5ab18fa1f542cf837d27ea1f9c493892d0e3218fc3ba89cf2b265c1c63d86770aae553c26386d5093a5b140bb43cb98e6320463e8c6f03362e8c23f8639065a22fc5538c82865b31f463b859d00320df41968c730052320463887d503362e8c31c88c10eea51dca2a871907d61cec3ec856d0ed625cc80b86bb079518e663e8c7319021f5400c932f18ea5d9cacb829518f64f641f5432d98ee18e44ce832c8c730fac39d8c7319020e6c31c8e6d18f118e663e84d90fae5c6c3528f4b15c6149cb5a88f88be30a2c625432d98e6276c63b8c6f0fb23bd44879551073a31e43528c810be20cb41978c4b2e5e2e8a2f8cc7d0faa0df4ae383df0e3221d4723889b281631d20b4c5f10c3e07b431c40c9819205a2534c19b147d299e2fd935694c727b40bb4a61ad9e12820b4c1692de1297637d86fd0ed9295e2fa842b0c3a5b5252ac5f50866435a529d04720120b3c83d4a4b87360a52524d81b1b41291e71087251c3529163a5836b1486115c7c48fa504723eda521d1c320d208e48aa4a4192be16ac094815906820ecc99c807d280a1f8a51ecd931c2637c46638e61032a40346e283b3185d035651e8bb301aa613c62341d192ee074251fc0d5188e))) (q (ReplayFast.packedGroup 6 0x806085851101a204a41a0873f0e9207fc0ac41fb81a261bc288417981a21444c37851101a20d0408581290e7e1d2495582010332034408585110f4e03241a0802902521cfc3a492ab03f61eac1ae8399157a15b41be8d131a221a044dd8d0d022605e4878435d957a4aac3039739068204a439f874914b20d74064801906fa4fe44238d131a2234143bc872b1a1a044c88085a928660454768868727911eae19996c88f4f1cfc1a0856d0f8626249fc8847051e0ed4bef4749ae1a0c7a371c6fd0df64aaa288c10b004214443e19525283e3eea288c02101a206640858dd10dc60594064837d0a22374cb1e8b4d295e372c4dd85a302060abc9fe892128324e32371c0c90e321c94ac98dca8a23042c39d8e6d0e76042c3c28021033237440b2802901a203241be8dc90a220e7414f87c107321a943408b4d295e0a2c6e5941919e61c942d197130362246c0c18851095e0bac2668103278a3712288c0210332042c6e88165005203445a68021295e0a2c6e594190a211ace4df86ea821706640108dab01a203241be8dfb021637f43e4834107664cec08189bb1be9042e08580d1004236ac3a385b726fe0f0c9f788230b6719e41a0856d025205641d988872c1615de43285d317fd042e0108dab12fa034606885b30f860664359810b2c4a1f24b3e40d18b6615dc0cc96cb02ca00a43598181019200640ca955d18821cfc3d396250e92598473683990d4a30dc3409713123a23fc57186e3098e13342688631185e308c9e280cb0ad20344591802f008e2f6a3d3c0c90e4a0df41d489bb02064f14617868505162f1419995c68e9359c462145778b6606542bb8181051e5572359c0212c6115de0cc80212c620064359966112f214040b285a90d6616dcb30866d005206640ca8565077228a4512873f0732310434081810192006497e8117021e55742bb818309c650a45e281b1210515de2bb80288d6700a42d48199032a1594512839918821a040b281810192310c3ed83a90d661c64a9487b7127a2f12359c0c906fa14d41998bc50516557233ec7472cc225e4ac145dd8a2e183c35045b3833258ba010c19900410d563258adc80431774010802906aa37ec3e98399052a2d6a1aac5dd0f8616cc01080c9064e0e940c0837d053a057433e877d10b21f4c1aa87330732219c4f28851052a1974c1f88e08cfb008433e45dd8042177433ec287172917760648443004200a41438b5a8b67008401480c9064e060400c837d0b662dc40cc8dfb129606546fa8b5b1812564c089895f0e32177451e45b3804200a40cc8dfd1cfa05745cb85b3052a1a5a2d9c77d14360322229d19d22060b348be402183320082196c08f01e100860c08021065a19742d9839b01920c9c1d284528cbb2f0406487190e4a49022d9c32d00420e6c0b280c903022f045cb894b082b52bc581432d8b66105401083a5032a032462193f50f920cb22d9c39b13fe1054010839b02ca032419383a506fa0e643e985352f4a06543928875187220dc2d48565144a4c9c62185b70e7628641de971b0aef09a4733441580420e6c0648327074a00641be856d082a16dc4ed873b0aee5cbc1a18b37011a4ff41cc94eb0a8a048c0888173094614d43f180632c361c6423a80f1102613ca2bbc73b07360594a5780c9064e0df42888d0d133a55dc4b4887b11fe5c6c1cc86811a1a1a94aa486e3098e18cc722808f04ea03c2288c0c90e4a144229ac7d32cf514461cd845386fa2aa44ff87c32cf60e6220ac02101920c9c1d284150e4a0a3c1be83990d2e59ea20ac02107360594a5783a5019238347399327065b24bc43e97a4804300840648327074a39f41cd89db077a0cb41cc8b95072610543648e5f0662283473584cd243249a44758765051609bc077926f1a22464c0f68fd6882b2e541cd80cb0b56008473e83bd072605941d282ed003206549e28c41021a0444145893728521a7413497e701e2123c73343938e7634fa196c021133a39f214fc7d91de900865ca829f051e008214fc73501920c9c1be8121074a1f341ef887510f6206c41b88ff105225643d585770d4a061405d828b1cd63444b6f96351cbe392426b94c6819303246c2832d053e566a1abc6132e4a5ce4229429f853e0c9406487cb17da15b46c2801929d60a2ca0c81290e7e34ec99d83b3267201b46cd810302e61f8c6c8972506ae105431886490c0a0e4c1f5441581921f2c5f6829f064a0a2c6c294192676366c09493391b2215646d085a30766040c39f837d10ca535438c87c3132214446d1861b12160f0c48d83eb0c8215c4443868100510d5e06487cb17da0a7c192828b082a3614a0c933b1b3604a499c8d910ab20ecc081873f1b420df41ab886529aa1c6439897270f86264438786411b4609f4b22435781921f2c5f6829f064a3614145941906ae04a499c828f0cad10560648d850f962fb414f828b28320c94094873f063e0c841ac981486af03243e58bed053e3614145941907660c9499d81290ada2e343a4429f81920cb46c289412b360e6c29a829f07d603246c2832d1282230a14fc0c91b0a0cb41be8c7d128235e41d0815d110a1acc6b7959b0f962fb46d0877d0b66285c00c896910ea21dc43c881b10c61dd49c5974d06aa0d5ca2a80a5053e364c2d5895f1b3613fc2d187e50cfa19743cd846b0cee) (q (ReplayFast.packedGroup 6 0x88e21580b722460c94515869901461e2c12e91250dba06d4111847f09124d4488f907f0d4620e43fa84b3050e13f2259c427089e3e5c0fa974a84471e2c215825d14560c9434c80b72246449436e81b504461b6c895865f225214bc43793110ffe200c98b87ed101e447c46787ad0f62128c3b884b3091a2852111d125006600fc7cb911f01de09bc22790f709f607ac30f84b911d241fa05bc78b04ba28ac192869908564494894852f10de21cc11186cd0c4a1b4489389a3016d1b4636680a30cbe1b44a72912b107220fc3f793170fda203c88f8609089a1d8c96b90f713423e5c10b92bf17fd02de05180b7223e00fc98840b78c12113468f8217016e3e5a312c2230d9a0c94215878b04ba44944398a2b0d32028c29781b50da6449c4d180b3006600fc7cb911f042e182431249a38c46088c366832508561e2c12e912514561a6432f91290a5e21bc00c87ff10064c5c3f6880f223e1824467817102e622a4344c66d0bd9088e192842b0f1609748928a2b0d32028c32f8689044521ce297847f091221ca344d1290bf214bc41c883f262e1fb4344880f134528ae128878a934711fc439c487223e2cd40da485580420cd442a8a3e88571e2c16c82bf085621cc12891a290e70c94179878b04ba509432f80a3007a209ebf480ae81ab0cdc199832901aa28ac51a442b857e0b6419282f3048e0bbc901431986320b6415f8f2686333bb41618ed885e7209c21542ef90420974453852f02e205cc17982ef05863b648078aaf0b2229744f883312c06448c23f8a41223e06d401f887328c641fc13a912685df208412e839b0a5e05c41798eed155e1644177835b177a2a9a177d12906f6454413382ef07a242149d7826303060c6464342f3904214bc12e817105b20afc4d191a304ce099484793af23ea098c0c183d1063245ec1798c86955f208412e88a70a5e128c4ed8aa794ba233a552cf3d059a3b72550c39b06d2128a54ecee31e3a0afc7974817986a205a548d377285e603a546c5b70cda4e72544caa92c1d2a1639d89792e3529fe30a8e3894fb04049bb4a7b8686219253cc53114ef04c47cc4a758eda39943b54a2999ea33f4a068cf6932b03241be8d031a12342c6228bbe8857403c161902086e710ac01f85f5090a0dca007c145029a003a25dc4bb1329207640e94ca9223529495f891093cb15b408c4847908e0322316c0c906fa18b226aca2915e1133e0cd84d5183a133c61544d589aa132c60f49d993ca2762539d4f71f3929be88b90bd05c6474a535d2d30e2203fc79c818c944303245109740945300845874a219dde0b347bb47a78ab6288451487a68b7704443f197c90b751e76064837d0e4a168c3ce4a598fa2378225ac5b5096929267958ef1059a3de2520c495255124be0648a410ebe24ba520c0c91caa5d4452090b122b60b6c8994a41948243a416c90d094830b5c1719224944b2994b284a218192156c5128a21174e2ebc5da9755176128f65128a21174e2ebc5da940d176128860cd8a20944b32cc5128ba894530324510819b1966289664a8fed195928860648cdd19aa3fb464f455b804228840cb8de11c4638b42ad810a944303246028c191826503460a4a19804254fa4a0c7470645179e2f3912b1282481a50bca65079249e48a982cd23ed28562b484f293cb27948a882cf2239279617182cb23e9276686190ad059a438a4e4d54f2986313a4dbd27922a60b8c872492f925e456c89082cf216124be49791fd059643a24bed1db22660b349124959a2ba43ac16591fe92830b8c8654937a4d6452c16691ee9217242c716492f859a0b8c862492381922da45ca8b5b15d22d345cb87c91091242e0648de1182a36d4a248e2291c34bc44c948c3a5b62da204bc885012e235a442cb6909b22daa04bc8851052593404b8e14905320a45b548858732384cb26882890f32bf426d8b0690cf20a401087ab09a62c0242ccc51004233e2423cae9172a3fb45ad482996d2134c5b24823904620a43e584cd0f9920a6aee84d31c1d208e1cc95dd1c29204e168802110260e6465f84cf19a1204e40987cd09a232f2409c4db09a632e23f2c021270d1f3666780211c391f2e66380211c251eae582802116d11e9e5d88bb309b62eaa395c26704ca5cfa34bc7050ed916ce1cc8577832e28fa288d69f1c250f7e5d7819b19a90d76b49802105890806100910f048e40d2100c23b0482406a0fdd1ab2452090482641d9a3c2327a068d1a5059a474a010c199004206040688bc0822b0c941ef40d181a20d1cc0a4021822a03441a3802107360a1c5a6411581a20d1c0ec8b59022a0f0c1a0873f202e1f6c1a0873f202e1c0443241db8dee1f6a0ecc115068204a439f94ec82f319e42b68f8f057215dc80b411581a20d1c320867902520d0439f83210ada0e840ee81d902f2076c9f78abd255628c4bfa86970e5e055449185a9022a3d5433941db82f204a41a0873f0642076432080d1068e1f6c2db85b282f304a41a0873f064207640ed80d1068e190400c83b302b21f8c443828f11a240da085c0c906fa57fa068c10b0a220344094834102f21e144fc417981a214440858029068204a439f95610ada05e43ed820103f60d7438d81c486bb0d0437186b083f7080408580d10a2206643d3834101920df41998d131a2207ec4dd933b1a19) (ReplayFast.packedGroup 6 0x72e18f81cb04351e4e7578eab1d4e295c1a68df28397013453185010a0e151429b81ca863f086c5318209063d089605193110ff6200c42f87ed044a299c1a687931e490c7eb56821101e9086e2be858f13ce162c2be850105aa241c2508a2b14c6086c2a18545063e140416a890700ee03244ee8aaf1e623aa47458ec91e6a1224219810718392abe557832b15662ac47534ab385820bc47624ab18a020b544838f1f1d123c84244843318392abe28082d5120e2abc558810705822fdc78f4ab18a020b544838ecb1d9a3a0c24484331b792abe28082d5120e3abc74f810717ed298e0d2820704b215f42c78a62951b2a347a282411d552a9e47b8258942b3adc1248f7085ab28542808aa711ee15f412e82d51022014430b858f0a0a141c2a185370e621dc41a192d4954f285428093f10b1e5042546c23f047a3ad2538cf5d0f263d0a52bceab0f263ada056c0ad005d295674f8eb7059e3a9a50ac58f0afa2854bd8817a942b285402685410a6e11941059756942b150429b8a1508ca2774515c25900ed28562c7857d13cf5ec40be48d584161dca432c865047a235211bc2371d41090e50a910b0486279a50ac6d9047a279a507ca0f047208f48554a0fa172090c85249e78db240c411b901490433bbc778859685fb0bf407d88210f8d170eb4585c3047a08dc80f49cda61e1f1a4e0c7692ab20d1217ec2fd0f8d11c6298854f02be16ac23893ad0f5a27324d4c9cf1255250e3f1856d0101038ea3380e312852196432904893475e7c3f14997a29e419c121923a917b1b7436b88bc92e74844120904881f3141c07c92c692e3131c05f92b90181243e5898b1689a3243c26884db1b31243e6c884d31b1d236e85788da91db19a412b41c78be6071a474c66913f5239e50e8f8c91c748440f5918c8343196c0d0442b8a8a1504283842a91b75e7c46c48b9917205d2439cb9910e523662d5847a9173184402681c690df19bcb5b42619172098411e886e91ab441c8168243234d22f6839925b0486459227bc4f725c20db2439cff51fe608dc7fc486f846e406a337c66f209e090c89a4865a05a08dc808426184c240d2355cffb0d55215615882b690971a740e2801725e920fea3e8d78901f274c0ba47c7851e25cc1e5c3cb2ecd1aee0cc8d788c8f2fb40ca8c7c879728041e54381871e0e046bd43cb87962b6220fc90f0b221f6435d8d8d097a191c20f43d987b2017a0d0c1a103ad1e3e3c18a8c8f171b5c52b473d9562504a38ec239138111be39e846e8db700644d441478b56051a21dc7d108751b4e3e88f4a8da30efc42543cd80320f32347c7c70d1d1b1601c8a548d3f04cc34f4699811e5a3234bc9e704b90f9e03e83e68c7b16a47b64637902a09720ddc1bb04b90c1e1839430810b021403e847b8e5a05ea0d6c1ad0e2217b20b3c96f127211ec092853113360c040ba835902cd189600c88ec8433086469b45f98d7a283a20fc41f132d158e193931281ab0fbc06a42a3854617b229ec581238913263bc838d2e5512ce37e8090885701ac01743dda27e0f74883824523590f7611b823f22690aae77c83dd05563fc21eec78f0f263fba19bd2b91786158a19ad24724a2419485a8fd2844f1984052822685e73c8c1608ece85df36ec0108c9285430df406482a105e60c9c7d88c1b18260bbc60a42f386fa2fec6018bfd18020bbe2cd8fe92a9d0a8619583352e3e3e446228db2844714f4b79421b8a6e38620facadb15de252c576414b841a281a06ac4c924f902de39f886481370d6c1348392802702dc06a842b016e004c0fa814b064a14bc023821b0ad215949dd828b0135086e00981f501d210ac05b814b0446086c8bc4223864a0a8419a8333064e2e7c1118ba485430c945d4832b066e321c6268223842e33ba0a5c0e9064a14bc00c814b011a25c410d911d0c8245e411183d11899088e1998329190d086e19282ef2ed907d605b81f517820356192872b01a907d63c583250a5e05cc21591290032564c5178b390e4a0c9421580b705de088c815826522f22c22009c42b05423e5c3c5813f016e004c56f8bc1064e2b6c2e5839a802710ac19281f5036a0a847cb83dd225602dc437853b27da15b40ac88650aa61c04009821b2056099c83f42a183ea088c07841f5816e088c2158f9703ea0a3c192852f027e41fc17980a100660bbc892902b054242a43f987fd016211fc43986830912448c51f911f02222b9c213863c854307a413190f683eb3e5c83f82a103ea086e19282f301420bbc14c91252056098c13481e110e643dc362912683eb0c940fa821b05310a8619287030d2d088e05b826703eb0c9406ac2ef205502de19282f3085644a43c5825d224a17e41928a2b0d32028c05b91230446449c367861d05421b4487b81f501aa12cc0da41f584ba449432f81a30bf218dc46c88bd256a1e3438e912b116a215453840d58f16097489283250a5e03540fa86251f2d1b46a728b3f1e1918960ff97dd089e235488f42a18f16097489286cf2252028c2fc8325096606d43828e810f1a0a8495a44b3814617e424397810543541c4714223885644a405b91230f16097451583250d3244942fc82230d9a1bcc740878d09664ad2111c42b225202dc891878b04ba44942fc8223054209d483f44b391ce236c78684b285430a84259c26f21ed)))) (q (q (ReplayFast.packedGroup 6 0x89c44897b1057a40b411f9048857b090412491a6844f0abc15e86b1058e089c120916f04da0ce48454227a04a40b40fb823f2092032446e89ed038a1a7482990010ba6005c167939104da40fc440826f1fee0ae442f9051068e089a163c2af269e0af635882bd048209248d48aa7234d0af6358904b205a2a9c11f897282d320cc45d882b110610cc86a868302d10abe35891ad209e08f490897b1154e224490f8433055e48bcc3381e103ee3c2c8c042af847a4844553921f0bea032438c82af13da071434e90d3088a174c00b93910572212c440834705da21c442f9655230209b41379093044e48b2157c43303c207dc8c0821b8c3e18ec21988df0fee34520fac3912dc9072e10388d48373085c7ee4185870635d20a0c1411c160e1c6ec4141871a0dfc6f5411f823e2bbc8218aed15be2ba43ea811f15de24cc51f8bc113160f1c572812f09a62ce4aa788c511fe050456e85af07261a94ad7414189a62bb456f87d52eaa2b6208fcadf15da01ec574411b8e4a18e206dd3a9178101ee1e5807b01b6066456a815f00561e840fa83151671036e03d8199254a2b5203dc77902fe01ec06d811b044a24fa08dc38d127d036e03d877902fe5d9c1c6822480f706642cf807b15ee4fd449387752ece0454157407b805618f459c8557256e0e7409285b90b3e1de40bf8a01071a04544a58353157217142be85ab0ada247c3998b47139e154ca4995f32bc610645a4406d8b1e3944396402b80f600ac2e580da805700ac0dc806d1686066c56d406d81b600ac064837d02fe046c56f8b6d188a2ce49d5817f00562b7c064837d00f606e45b68c45167200a43bc832b023e05ac00c8103022e01b49fb839d080101b62cf855f124e24a4496877519ce273cb77877b02821a145b5806d16c6100cab58b65296a2d8208dc1b9005603240bf819b074e1afc57640db81b600ac0dc8afb03362b5206dc02b037200840cb8ade805701ec06d802b146e2c22015c1b901920df40bf8779044a06e41be80c9022a00ac2cf87e701b601ec51b8af68057036c03d81b901920df40bf8afb16da0edc95b811516860e7401540db837203241be817f00422db408a8ab9122a036c41b93271685045638c87250c95036e0108b6d0ef206e4064837d02fe089203dc1b901920df40bf85b104360af43bf80db075e057403d8b510b3e065c56d811b122a247c40d8837139e3f943d485330a5214b435281851256225405d84a7098e11ac2608b4881b7086c06d811515b606e40cd8b42822b086c06d8af7022a31ac59c4115837205fc06d821b16a20af42cf811b15ee4adc1ce877f124221f4064812506fa5c44081889f022a2d0a06dc2bd01920df40bf8849270601ec49385730eea036c56a8b09023703241be81cb28ed036e6e082bd02fe4e0c494885b124e1dd41be80c900f615cc14e8849043600643d08adf15da07d419389cb28ee2ce408d87191f3e038406d895130a50af615e8add058e0b2457c42c784362d041d882c685934adc1ce82c796ba0af410d8b41037203241be817f27ee249c3ba8ab90e321c941aa42bd8372066c5aa421b8372086c5aa82bd03362b7215ec21b037203241be817f16ba1de4112421ba54a086c0dc877f01920df40bf82bd15f6065c1128ade857b1dfc0dc80c906fa05fc010819b15aa08961a083b326764eda10dcb6d00424a9458441b9972a05fc06481b916d21eac2e58b4d074e1afa0dcc39b172a1e840bf80c906fa00a45b48b5b074606e45a689230e6a252c03d8b390ae6223cac941b9a54a1eaa0bfc17f0f9e2c620bfc7a11a8903d607a895d0332253a07ac95d129e03d40bf8949146e24ea0bfc94f12ba258c3ea859f127606e449a817f113a24fc3ba88ab03972ab4258417f8396259c4b1894f02fe255c4ae893b07c60f9421e80bb2736531449f895512a659fc59c92a5129625120e5c93b03725e9c49a41b98372253a0bfc17f129d06e60cd895c82ff24ec4ae934d01eb066c49a40778a020b544838a6300ee03d40dc858b0afa128454c817f0b0a15042a185450a6e13f427982c9098a072c3118f068397151429b85410a86161416a8501120e03d403b858b0afa128454c817f14c606e427e82c909e613140d385051ac21c6c36087da837314042c5857d09422a640bf85430a6e1c14422417f858e3abc75a84831d6103d607a81b880ef06e403b80f593a6096a03bc5010a0e05fc03b81cb01ea298c28082d5120e141428385430a8a0964bd69511056e002c190824103ee3abc74f88dd0a163ada0e5c0f50a020b5448381cb30c217320e5c5010a0e05fe0268119034a298c2a285372f62055a07aca6301ea3cdc791817f0192096417982c3137e3dc20bfc0f51e4615f42c78f4502fe002c0be82631dee298c79b824f137e2854178826904ce3dbc761862100b2075c4158d6d25f209941a48f5082ff3d147918a631e6e140416a89071eb6162c2be84a10b1e163410e834d06f20f5c0bf40f58b1615f428082d5120e1284531858f0b1a072c0fb82630016086c1bc8a8d063e5ab43c980a301ea197c7a18f1f1e6229c41a682bd072d03d60fb96ad04c6002c531803f091208947968f191e920b0c6cb8f4914c60b543c68f4d01ea18a43808f068f27140416a89070f250c7e131800b03ee01dc10dc0c904b227b4c33824114a9) (q (ReplayFast.packedGroup 6 0x1de45988b3927a61c94a04863f08762d844608b6b2926131c45b40638f0a0efc97980632e7d0a7ea378b62826b5ab400c80c90e760b1c3e086a50f761d5c3ad8759053e5a1c2db839b14da0e5c309872f26be128440980cb0b1616ec9dd8911084a0cd42a98859026a51743588e6707a22f1caa0843719ed0e5e16387c10b6e5ce433682690e8a06b47464335836256dc1348200858f16442c08d230dbd0a4e0648e2327a63052146c28d0512005408d86ac844751a411192fb064505fe1de960482fb0c04181828280df06c41cb401582360a3c144817d002a024437f910909665e0c2914015858e0a3c5e0826900de0a4c13286e32f2a0052037c29304d206ac0be811b051e0a2428e817f02360a3c1eb82930e0601bc955801482ff05fc6c68b6e8527098c133826902fa046c14782890e0a1bf4380836d05260f5c3558477066a40747d184a716c90cd6837886f081e07ac0f890ff04920eba163c11b02be0b1c37987050dfa12cc0d582671faa363400a42c78512046c0af82c704ce148c0be828f066a590c6a24335945a0052163c7bf1faa00520bec289023605f437e82c70dfe1bb4147828d05261f1c1c5805f22924984928909f0362129c58a42c784ce148c02f82c704e2090a149c5ff098105f608d828f051202440d5826904ca099c12282c70a3a1c141b682930982130c1eb857f0b2611e421087e302f90a4e08d84c71b3a046c048826705260a3cbb5811b01220994133829305121aac122828f03062c042658b04858f0f3c02f429382be3f5400a87d90f7d06de838902303ce40a2037c6ff02360b1c144401585120a341f18335036e005437e87c7068a177c337401580de0f6400a406f866a01bc14683451ad106de19a83e302360a2414687c7068a177c34d8705036e0a4a1f1c28d00de00543058615066a0f6429f8551068a1dc21ecc53104e23e7a19acdc100290bf62b689ed140e05420c5c125031609c4958401580de0bf4308828d051214942e8811b10961a744f6801507b258ac39442fd8a4a01bc08d828905fa1a4c122967314c90bf6037811b05fa098c048860d06690bf63e3852500de046c1478289051a0bf43068607048a024413483e310de0d143ad901d07e2147217ec7c700de174c08d828d05fa0d14324901d07ca19ec201847687e3017c68b83cf07221c9c7d1433580de0a3408d85d305fa19241a287c7051e0a2437e86ed0dfe183c48683f1066a14b21f8c2fd02922f0c4e643358a6e0cd41f884688a6f017c68b83f183620fc2299cf7f1c690bf617e93590f8d0f6611983d88a4b099408d8289051a1f1c29284b30a5b0f9402f961e8a4b0f2442589ed0a7a1bd40be43d987920f62285d16322aa440c7d2934f22d1108e21195ac8a0f1f1c275c38b03e912c60cd807a87e3098c1f883971f460f3c3d18b6e87e3099413183f122991116133809087e343ec0f68f9a80df0a340378345051207143e3811b051e0fc4222805f08ee06c48a4875b228e12a608a8b6c88ef0a3c1468b0e888b0a2414681c500de0fc4201c7c7051a0d1408d828f0512100c02f8b17172a06c408a91490eb6451a201c11b051e0a24146805f088a2ce423b91490362100a23bc75b2b25111602f8403036245243ad91470e4a06646e08b08880706646e08af087e31f1c1f2c28907220e2c1eec28f16d901be144828d038a1f1c037828f07ca06dc1c5839116d906de08d8289225a06c40db83f107ba1bf434d43f182361b34134826704c6484c848917f00b2522ca81865b241e1bec90843e5851a0a2408d87c7038a0a4c37f886e8527483489981b108d101be192828d05120714037811b01220064192828d0f8e177c1498289038a01bc08d828f04c60f8e1f285df026e0c941f143e587160e447d9846887c7017c28e870110322c3c58b8b1d00f62c6a1ecca65294109164cb83d90492091480a43d987e244ea1ebc091054b1cac5e0406f851a01bc0d586690df61bf459483d680df1bfc37686fb0dfa046c147828900322ca49be83e500de1a844c682a5301227f41f142a58dfe1bf437d937d02360a3c144828d1172442429183d905490f9637e86fb16520064146868d07af0f5c3e343e38a460f646a242a58d1a11dc15243d78bbe261ca6a43b790ca5ae21d7c4eb20350bc64f49368800b0274b1c800482370a3c08d82f100550e5e8b1910303da3e92177c2ef257636d21aac76b1a0e1db21a6ca5304824a6490282cf21e10d268d290bd059e474a015c02b16dd0cae0158b0a855f00644c3834114e9080615e82af040209042f590f482370a244ce811b051e0c840cd802b1b822bba190c02b00422c2a179c5a90a49046e17980210236337c178c99d0511046e01082f301920bc4199828903620df4147828d095233743e4811b191a557c434411b804233743e487790cba05945e080c906fa0ed4190829b06ca0b9c428891b2896046c15487cb1672166454185252b264cec3ad8820864319045e0431f9a7229d2179c28f05e600ac5cb42f385122a541cd42f1851e0a3458b82f104e20bcc0af92b1051e0c560cd811e85e30bccb9f82f3078e0bc2179c28f051a1352178c28d051e0b560158b1c859345ac8e8823920f10b1e35e809104ca1ef42fc42bda1fe457c0f68fa0855f406c80581ed0bb1089e8868241203107ee35881fb055e) (ReplayFast.packedGroup 6 0x32431894d10d62399c11980f10bbe0f4426384ed013e5a4c37388f91136105c17d90750472473220bc3d105b2291c8888fa1210643fc255818303d2105c973400d886e0e6c1ac839313b61d44adb89dd0e16188c1b183610eca16dc3ab800d0c9a1ac41498176889b1cb40bb423393ea045c22689de803b007400f9733046510de38087da878b0f1421b43198032032445389e306321a22189c3131f3111063e093370e8110e60198070885700fc2fd848926490c6618c842a886f04c44a0442b954a3c5a212c0c909fa03044be442387922994897429386ca0d641b086ef0d4a28143b187c3064a18c40b987db0e16399c1e884230ba632d446386d10d9227e4168812902660a4c37391cb2a8226a4481442386c228143858d1f03bf61340ef400d80320ab43a485ed0a8a0032207c5ab0941053602681d523321dac0a6811887d71f1c1f544038b52257cacb9669238234021f8c26918590f963bc867f0dc10f8e3e98438805f006401793770e7e1a7a1ecc20f13d50dee06487db2c1e179a1a6c6970c6d0d261a6834886472aa4113c7db2c1e1baa0c7cf03031e091c1134321864208e48e682e321750a4e0648e2d1c4659dc149421b8866086a190c22305c6401c11d8ffe844740ec11d9074831f4064835823b206504ce51f83990b66066c658412d864200aa037d2a5145e0d12035c17102e61d7c3ad87610192006414683d9137e0e6c54483e30dd608bc1338263025a1f8c09b81490222051403595a3084201bc21585472a9611f4285847f134a091c7f7929322324a02096c3d90eb60a341cd8a89137e1d840b9817107c61bac131822f25fe2aa43af874f01920df400c871902060dec14593b3068a0ed41918133025a063c4a883d5009e01bc1118859132a15741f280212a690f9667b8cff132233f21f1c60d0d521edc398437b8eb60a3454489bf00320a7c19f942f17820eec395812f06f61bac387970a87b30a1c14283d9259e0d121ecc285050e05cc00c8a2f09aa05cc00c8a2f028a0524088810d02260a1c12c825d051a1d7c3ad874f0ec20f64a2f8a4d07c60f942008e9d07e11006bb284a12dd611d4b2b43f18c261034b9c844087cb0f94309840d0fd618921f2c49d2ed50f8e23f848709124cacbb2927c87b30a3438f43d7845e0f3e0c78322875f1444654432ba26a21bc06481b10d62413c134826504ce098c916921921264604050805929c60b1e418880b29e10a7e14682988487090c36c400f801e108a115c75327d9037604880dd03bd08963ee91d283bf0a2c1428bc103be0084064832b26fe2bdc19383430d61077e1458bc1019208149bf806481bb0a1400c828b051a3704c26840103be09c44c980dd044a08144a68f72844b047c0cd8399170a256c3538f73172d03de5988065844a2f04102806516aa0efc112894d058e1002032c15f1686089408f8b6d16d2167c1a39449070e2ce42d4822b053e08945a18b6d16d2047ca248b39070e16a41638565040a1cec2af894d2dfa614c5b5806516ce00745b180f708f50a7e1c3871928ee246c9d588510f2108ae38f805f053e0e6c115429f8aca1404102873b129a1f0c38f8e870f1e088413ed8390bd908965a1822516aa2db41c3877d040a12a45b4859f053e5cbc587832904fa017c1d7884d0d6a040c3298204875f218c1d78afb075618b21d7d7a7040909f613e8204853f2d0c1128b5516da12a45b4859f040a1c7c13ecc652f4e2bea112c4a916d2059413e882d16720894787871f16d62da40b2882d1672155c5b6859f129a4baca488b6116c6236c39b8343053109f601482050e7612a45b48b6d044a2dac38f9685123e273c457827d0206044cc2b8b3884fb08140b28b69273e2ce42ab892b1cda20a2112c9ff040b0814952827c840b00ac5e082052bfa2ce2102c205044909f65b4829f168635145b7811f058e0ebc1dd827c875f2534200429f96de2d0c39a8d45005624fc95b863d073a2ce42cd855716da12a43bc93f70d1e249c31f877530ae14343ca810309060a7a112cb431a8a2dbc0158afb044a2ce418e8b3116da4dc45aa422596862dbc57d8b691a8a00ac5b69327124e18fc0ba810330ae2cc2102cd4516de1cfc10292a516da1de45b48bc102520d0459882250722227c5b4855702065034c2b8b550c7e1cdc4608b632a9e57cc4618b6511a24cac2724205875e2ce49528204875f0ebc08992ce875f00ac0ba4205840a0cd45e042058a1208145aa8bc10fb60ed473f420596d62bec5b7894d068e2da45e087db0be208145b24397a15e236218ed681178109f67c38b54840b05641d9812906821cfc51892ab111a0c74aa3827d04f6081419b433582220eca07bc94d17820b1c2d5802b02be05dc07b8b5501b62d0c06485b9023e2db439d839b2892097459c8501021e159447084751dbe128c24f851b0f061e04b7e80272fe21ebc07140f780c603dc97942c79782057c08f82c701b62d0c19a8b630b562cc40bb811716722db49e987252892186c5aa8a9512361cdc5b5871f2d090cd608f8bc1058e036c5a18b6d058e057c19a817501924e7c59c93d30e4a512430d8b551236323c01487c32bd90cd61638b690abe045c5988b3927a6512431f8b551182323c54a87c329222daa163c15f16d2157c0158b6f1a8a50445b1817516da040c08b8047009e))) (q (ReplayFast.packedGroup 6 0x514a34932b26810b9e39d856d27fa4f1467b83310362562c702808f02a251a448482bdab6e0af2154c0c90e4a5c4c48f89cf115e553c3a18103278a5b0c759882284970a3c0154065867a0bfc1548165005200642b6802b02ce0034064837d0f861f641cc86812d0a246c48e8851108601949a0822b064a21640d882e704960a6c10e8bbc80cb1f0c06482ff05520e64b42891f115e1a0400c802b0806388c2d1800d0eb626f40da863713aa01940818d670a26381c1f6808f236d019606483b315225302015c02b06ae388c47e802b00ca32bc17f82a9067a1f643e1800d07ba0d5c71184251b6a044c28085b70ada00640648de118ca16943e584f113ae10fe396939e884b0064030435785fe00ac154833d0fb21f0c006806507ba1d6c1cc873b0b6e32bc2b680c906fa13fc28485a3137a18dc212812902b20d5c21b8de102ba2ab448a891f1a8622bc235840f0f9615e46a887cd1c0e1064c35966e886f00a44f78748884b1f0c00682ff00560194154833d0fb20f742d1875b195e03246da8c651bc205943c28a91077a0fc45de43dd8e760aa465780c9016e564c53d8db51c46168c63296671bc10aa606487190e4a4622032c02b05fe03241be87c302be4adc635839d1c461c942d197a71c5e0aa448a883727ee0f046da402b85fe032408a87c305fe167c032802b0fb2027c21283dd118110969758b6087bb00ac3ec87c305fe167c1be87750ae251dc212406580ca370457d406581920f74176806487bb06042b68019001a0f74bb58205168616acb3f85b70fb21cec09480b7068205641d989bd06ae268c31b83fa884b0bfc04f868100522d521eec0c900ca0bfc00c800d06fa1f0c05b871900561f6404f88850cfe15c448f89cf2a9e018459c42ff96da10dc71a87db07ba10946598e2d00320034064837d0f86239420193fd0766382c7138cfd1b720ca41d881210e6a2dc46f28165278a385c21f940911264d2417f44379c5a00343ec809f16da10dc26984db1c423acc705443796da60543e1801916da100c7138e2d2a9e231447f83dd0fb2027c39d802902ca4f1470b971d2b710f7600687c307ba1f6404f8b6d0e7638b40898e270b36155c08184411c2e5244a0488bf1182382c44d863f011e3acc2878e2107da26d42088287086e4f9a220ce2d0882023c75984ed2586388423180f10686134c13688110c5633f2220c73b1c5a044c713859b0aae04440b981031c16501c26d92eb1c4222fc46088c50826226c31f88ff0a1e0fb41458cfd0c660a1c4798437ae3a0e6a1eec3dd0fb51096bd3833d851a1f6a030c1290a02044c2d491012676159c4b58a972b1a0cf40a8806123ad02de1a080b6882f378c4248e3287bf081c4f6422b811a08ac53d437184260a7a167c2cf06e2480c16590ee86e30b8c16690c6859f459c85982cf224907660ec8c9486330f7c65642fb83620b6e42c8a192a6a31320b7c16f0b2e02ac37542a3a34247da14cc5b70b7253e41e48a9c852703ec1ac958f0f75088e014800d056a1c5438986f10f71076e53283c9102d06d60888ee4813716a44ba856712325b1a009c2db1671003604d825d001a0064064870104b209443ab87652a361f6c453852f0ec622a40b8817303b60a6406d81b50446004c2ef804f0f3e5e4c336878308e506d60ed809b0eca003412c80c90eae14bc14c8bc102e605c43a887010fb606d400c864512ca0c641e387c08447032429780190446013c86041db8136096400680c90eae1d94297817302e21c043ed88a90ea21d8c453951b036a097400c9593022216ec0ed9793050e004e06493f32dd6004c11141db8c8a259415141b58136097400680190192182c303860903b605cc38087652a36229c3b1875113ea193c32682930b760fec14c93f3084a004e0608013057e06d214cc09b050d0a4e06487db02e6040c12e80290f861e9c9e885df050e088eb75842483b7181c30582228137277400680190192026c0ed86050dee1aa450e85b70eca0e6c1988757114e05560b285ab0d0d026e04d81548447003406487650a5d055600680c920561d5c0aa82c30eca1ac204dc7010736026c3ed415585f6088c11c82472399054e38082150531003621b85b70ea21d943ec800d005205543d98a7902a603ec972836302b204a410b817882a710dc3b1800d005205543d98a790eca054c1b14157982a00845d841558eca10dc0aa8157295209b44cc415782aa10dc0068029056a1c541e3844082ab003401486790ec61d4421b85b70526154c3ec876502ae0ad497285d32ffe05541b14157886e003401482930fb21d943a887630b6e0dc40ab83b3042e03ec0bc4371801a0d8e1438bc0864318249a24313823e2ce403282db8336211a149c0fd1f320c4c451933682a7054c0948f98846716ac530400d886e0e6c1ac83930eca08cc00682752e7d08ce4ed854513f25c0a006c7570eca10dc3ec839b06c20d641c9870b13ba003406481730b561ac41ae832105f60b6c1b8400d93ba10dc1cd83590fb20e4c38583610eca1d442db800d04660d8c14583d1079a579c14986b087a303242ef86b086c7599c5e08217140508ce0068437073627741ac83930e160d8c1b0875701fa0adc2e981df13b616dc2cb846b0fb20e6c1c982750ea239b4adb870b0c461a94b33865702ee27743b287c30032) (q (ReplayFast.packedGroup 6 0x388a015ce5100fd0036263849d12e10016006800500560d8a05dd513171d0036146800c80ff05cc7e5849908163392032c5f5043500361cd87db00ca0e4c352873b0f0a16dc0b280050056006400680c906fa1f0cadb82691cda1d1413a86c3177a0a6c03f810302e603ec07186770d5227847c188c70b4e138c08c829f19e2131c24785390ee20c9409986e511f6240c42789cf05ca06c405d40e3873605943ed8065072609a45de87c3001a00ac002873b0d4a1e14adb8e6d04ea01fc07d81730d8600645e08133051627b40718147023204ac027835d026a186473882ad025d051e39d8e6d0f0a16dc0b28019001a15949ff8a850ee227d41a2848d0cfa0ffc27940e393da1cec7368019031e33c440994370ad20ffc542867d068a1b6a03fc39b02ca00649cf81770b3216ac7f1835d06622f04145813301c604ac0c780f1102601fc097c34507a104ae06484c701de1b9448189cf017606c410040e3826623dc44480f1098e13cc37289b511f2240c208889b139e038c3e693670f95038e2d6954f0abe530c5d740bb9392216205bc2971781022e1d787cb0042066c5d64065851a0e6c1de87da80c71ecc37987da800b0a340024051a58e1772002c7db000a0f1cb9f40139d4a0322002c7db309e01440c487db0056006400680650b22276c12e8005002613ec27e80e31b9e013c2074013831204ac00c801328d2018c07184f92b560fe408c4063809e56aa009c25d0b220064227840f09f2038c02395aa800b1f6c03289db04ba1eb42c080510256153c29f873b0056006400680050cb23b0422f808b2b56284c08c932b07fe1dc449882030c5d0016028818900c601943ed878513b6153c0069809000a00ac3e18019025e004c08f400580560a1400240658fb601440c4873b04ea1f02031c0510312061c095854f0a7e1f6c39d802b0032131cc2780b70f82019405f80bb0b560e6c13c80630da21aa40a34065898e0064006847101c603040329480817709742638187003202fc2d58147093e029c4bb40b7898e1f6c2c887ad13b612f412e8a13017d01960458ec080a31f6c1e38530805700ac010800d0f8601446e0828d0fb622c439d8065016e33742cd80bb27fa0ecc62a81db2a9e4bac2698cc11d66334a0edc021192233741be88cb118a21f447f8969073a1cf401481651a7e4f143528ccb058a4ca205dc0212b3a337205bc0650ada00840648725016e02ec0ed8277123e08aa13bc9cf115e553c35c886710f20fb426f422b80420324b898aad00522be20edc0c90e4a00841be81db11821dd4b898aad184a00a464c41db8aae5244bb540bb81921c942b680bb03b6023c7d6822b301218fc26388c12a9d076e2ab85a301921c9428481db118218fc3ba86b92e262ab401494be83b74baca488cb6817716ac9e2859302ca0e6c12e849f0466131c1f691612a9d02de2d180c90e4a019401081db123e247449088af11fe21f405b8cbd0ab2354428687cb07da4f141198165062d02de01080b70766323205bc73b00420df458293fd011e2164ad58fad12d21a64c04839d198e131c3e080938cfe5b62032c0210192040c0b8810d00ca1c942d180bb03b6247c48d8921115e21446b38cbd10fa024c64f8563191a02dc7c7824b87861902049c02104961cec064837d0052024c6468129068210da049c73b064e5e9417582e9073a06bc0d8829b1a7e314474682770125092e064837d011e092c0ac83250686323435a82eb10b2327c0d8802883b70324b898aad0052327a05dc0c90042155cc2b940d0c7e186c460891b2a9e5244b8984d304ba00a464d8af917223262032c02106fa019466080bb0682092c58440bb804233742cd85570e760df46488b09011e3acc1258cd30686134c62a954f1182232c462863f10fa23fc287896907da0e7439e84631a7e00a427686a5058a1b92032ccdd0b361cec97588c1119618fc43e87430e3202dc53d8c9118aa3e9c4b486a5073a0e4c39e405180a21f6cbd3802100a222c43ed8019001a03243e1806503b6100c66a859f055202ec38c875b049632eca5988c10eea5a1445580291939092e0478d1b267214ec34c835681770034010801908063354154859f0e761f0c05b8c8b057a4bac4958cbb0176092a15ec0210192232c462887d11fe5e941ce839f193a00a46e18d3e8177008466a859f01920df429382bd2f4a0e741cf8c9d005234fc34086a50dca12bc47c80bb11360cb49b384ed15310af6294852b0042032443a887b10ae23fc9568c9d00525c7457142a989b6134c65d824b9d6633320edc05116061f6c2db856d00321404ac981130b5234042788919089901960108cd919ba564c08985a90eb60f34ace40519b820a3c3ec806500a20d041254051803203245819593022616a4880875b2ea2076ca0a80511a4e10fa125d33b160501961478165082900ae032839b050e00aa115c7430d72040c1f6961c80cb006401584030ada059c17f800d01920df43e1802902ca01942cf824b0fb6027c2db873b0f0a1a0415482e7021a044411597011c360af434c854126aa11d425142bd89a6167c8e58e051256104c45f88c111361dd43cd85752e0a5c6a115c09f0d021f6c2cf800d01921f0c54c8331057a472c702949111821dd4b4287190456562c67b42bd8e76023c1ab8b3705fa33dc0d882bc86af) (ReplayFast.packedGroup 6 0x181c4bf8159010223acb3382712f4e1e044c089310e62189c08987b5102613ec49740a7800a03247778f29057e3cfa037c00f01021d7400280c900de1c7c76a406f82e201bc0c5812c80df011c0a1800f010200142db873b29aa181cb9c8672801f001455e808100de00a400789ed0186052c1ec831e801f01bc0148005157a15b4053810d001e0d944638361268e0a4c02986fb0d51014e1468226801f0a340ab80a702e601bc0b28029000a2af404081370192233cb07814914422924007833113e2282423f85ef0c1e014c0d895b30e3a03441b48267053e290407840539f4a455481191631b4e10cc86a97d1299d003e00280c902ae583c5248abd1442029c4678149028a01bc014808100321baca28836904c60d6c134822f04622a84133829f13c6114c3f180f100a60f9cad1800f09e617b424685ef032206e4895915322aa45ac38682f907c218840d041b9800a032412395b28323001444c80c882af01bc098c0051551029e0378165005215b400c80050192029c098899b278a055c1d68e5706ba0b3a0abc0a7051a0dea098c081053d029e002806f005205941ac8db7256e0a3405340dd800a1baa053c0050192583c9e2833106ba45a494c82e321e101be0028abd010215b41cd80dd00de04c415a8ea30cf23e6494e85d30bb6178439c801f002e0abc0ab975b0322583c6f780a70b7208620c8c2950ca1055e040856d0b6e088c2a994b90cad04c606e80c9073601bc00285e70ada006409883ad050e1c7a098c0c901ba01bc0028abd1b8229941e489d880df03740028abd010215b400c80c9146205cc03793731d0228bc68b842301830ccc19482ee80df05cc0028abd01020064c0a806f14ea1cec517812c80df01bcc0a8005146215b406080df851a583a060c019075a1c7a037c755302a05140b88173000a28c406e839b04ba2af4040856d003203245108a49287a01bc05383ad11521e3c19085ed0c9a5bac27e80c1289d03761cd82588187001480b932d0ed902ae00280c9138e27b41a440a7800a2af41e48a650192285c51889b68103001404083432fc64e8a040c343022605c40b980050ada020404682170372150c2a4873b0186029c2cb960d06be4adc09640a78226044404080050686085c00c89430ada030c59497b101560372040c0190686250c002856d14064fb46b4935b27f25edc0e58111022610349f493ed010205cc00c8005137a1cc431b870f07f625b4055961b014e077c27987b901e204b2061c0051c71019e002825913ba22242e44013ac1e1f0cc15801307321f0c6db836f00ce04c454d80c31bc638c406f8abd25423eec1f5829d256e1c948fa83ab1961037e00980c30f860dbc0338db7073204c454d80df03ea017a06fca3f1c62378c1cc80c928925c840cb93a91c79030e00987c31b6e030c3f2805f04ee0faa061c01301be0e62033c36f00260e643e18ef50b2a36dc03383eb02ae09dc3ea805f0fca4adc06141578732055c65894af0aed055e1b7801b0e3d019e3e18ef50f02004c1cc8a9b0e62004c1cc87c31b6e0fac033827700be1f9406fd2b703364efa033c01307d61f0c30a85cf2f2a3bd43c0836f01be163439d8db70b6e378c0ab8cb1026615b495594d506864a840338fba82af38c41cc92b7147e51249d4972081bf181c3cb406781be0a741d5806722ee47c40f3911c80271f0c009937482633bd42c0873b1d0e25fc8cc40138f8636dc00987d10fae0e6c084c28716d9030e00d91fa80271cec3e182790552004c3b5856d0211004e06187c300263bd42c8840f06de184c4c2410981861f0c6db827900263bd450984c705ce0aa406497950d4a1cec8cc8fbf0ed614fc2aa81090a622e443f281570f9a38b44858e231c0e104c19f81070e4a15bc2b080de821313ec25c8190802709e415487c31dea1ddc39d8013021246643b58ee90579004e15487c31b6e030c95592b725423eec3f28de11c5a32bc0098ec7075647ca084c7c31dea042499595aa82131f0c1b7979512f20b9c3b0827905521f0c6db839b1dea1e043bb858d0e765e542db82bd045604c49de82e502120cfc489827f002e0ae41e242e584260d12115c29105c904c606484fd01820ba453b813112163eec951822a85d3508c2a942e784f20aa43e1836f01863bd43c085910eee1cecbca898329aa1db43b987310c26103ca1c82bc85531f0c1b780c31dea1e042c887770b025e5439d87970c12181c743840f05524d6c80b853105790aa63e18ef50b2236dc061979506de1e043cb8609081e19ac3cf85810e763a1c154860712ca188c064877705ca282c7dd9815256e4a8427e80c10fca24dc6f083ab195d0b963e183452f520af63f281571c5a388c763879c85531e0433589650f3e203213cc7c31b6e017c42e8277040638b213bc37f045737fcab640c38f863bd42ca8581018609740bd421b9b121f446c24203870e29620facde31c620e1c1f540c38f8636dc77a89db00be141c3e18ef513b6030a062c1f51ae60e246c440c38f863bd466283308013030c00480c4838f182c0e34201a23210cc3428c2683b713441f5418fa5c605ea0c4c7850ce1061eaa18021028d01fe064807f00420c643928147a31e337203fd5430e4a01fc18c412f825e5c9a09ac5b5096d04be07f939e825716ac19840e38192156c51e407fa986))))) (q (q (q (ReplayFast.packedGroup 6 0x9c0028014812b001412e88d3093a009c06480bf136212fc2bf851f1532041c85b90bd21e241f42148a268043014c10b800f01290036146800d004e097410b8053000a0344040842708aa12744698021002b00548e34021812e02fc01080e715fd0056051928d24fa2414351400d804e0974bd8821700a6001400a80d10102109c22a800d251a4a3c93e8601262e471c41c868b2141034622d8081801e0272029c28701020344bd880270032001496482390dd603a410b8eef0c0a1bec1a68053020a0a0c33189170c4623bcb688efe820b1bec30297ff2976542c39f845d020a1dba040c0d101465ec40138005051a05f496482390dd61d2c07480ef210e45741a6808105921b5c95984a711ea202c004800f0b65020600280e9210e09bc881861f00b202040f081eb00a644e48a98183017a20243f781d705da033e007834481030014067808122a505f606881d52f62001412e80ef22d24a4c074928d0bee428c0be929704de466c0f39801103905f6749868a81a30754bd88027000a473c789817d01a20a3c1a640d1804e001488b80c901a2474c53780fb05b246c41ea8307233105f6013800503aa473cbd880e9222e3c4c06486fb042e0d3406891d314de0b648d881df029205f41a241df8e1609720ead7b1004e19dc00286eb050d07160078acb02e106861068e52818300f4539402784a20304334839b004e0a3431b40c18736009c0d0800507360d6c1348bb70236583c395800f030e04cc5e08681051603020d0c00507360d6c1348bb704ce046c38c836706c223dcc3389bf04122774145820725d20034b07939f029e0a840d041b980320014110856504f9009e00280270eda003c0da834505160a920dac33f00cd009e0da835b000a36dc1b080c9004e0a344674027804e085403341b58052001400781b513d61db40338344836b001406541a1a4564884918909520aa0ce47e24119803217b40fe846e804f0da41b080050462003c4f187690eaa009a053c00501923b5400792a5068a0a449d580a6821f0014064904720460b2c80440a7801e00a418980c88037043c142801b039215a4213800f0052097400280c925ca0d142ef8e81014e21b4918913920aa1d3499e91830bd23f1422a92212b62038e30093190169006e00d81030ad2003c0148019000a05c44de96ad023206840718772834315344c38613136905c6007800506a9046612e8005001e006c2de804702323f2c0b98569005203244de81711e6638e43b9886d124a4d7ca298613294505c6081800f0052038e0d880e2803705cc0b8856900320014280801b13720ffc3c78fbf0bda146c20d89b508be03bc0d041b1801e4a941a241a182ee051600790cf050a0176023800f012a02742de805d2c121cec00dc1a1001e006c087825d000a0324135825904a209c41398285068a177c91592312272460c82a91b1212a48cc0f390fc821f003c087401b801e006c087d2a506c5006e01485a90aca00144dc800f0342097400c80c9056a006c93b927323ee06c436686dd24da09648a981452c9e0b341a2810f022e49e410982910a3610020d8c029001e0684064828d073228fc51a819b082d006e014801914ca006c0d881b52a0a2d4a0dac01914ca006c10241b18032299400d8205074e0e7c5af41a18512583a0c8cebd07a63daa0c5c04d03a905be35d8c7082af0f2c59d413184361f5c42e412d87220e2c718412387160e44713411d853e27741038a7f0195037e6eb8ce28197082c6ea40818516014e00280c90102014cc0a83591d02030e0028a888137174c2ed865681030a1c00783450736019e39f800f051a019c040809a8183001406482fb22d1026e4c480290b960594002809b13da619c9e2835d00fe4a6204dc9890052172c00280c9030e0b6c0998681127902060148165000a0bcc9d28323076a00641b0826307ad019e014828d13120a7c2e58165001e00144e383310b56032c9e2806700d602042b287b68103001406482db00fe06c48b6406780520cc42d586a902ca1cfc00c80050d3e2ca44a8825710fe1cc4333872280a70c2c12c400f80ce001402997f502520d04955873f001e02042b6801902b2026c880845500964d0cae9874880a7003c04080672ea200141ac8db700520a7cba8802926ee005caf5812306c21c4400c896b2e16014a05cd751285e29f2033c00f00ce0204c334067851a02e40338341001e0014064806b1b8200a4ad588eb2c1e289205cc081053e003c2b68019000a02e44cd9815155203040148165278a52bc4de81bb051a0014064835d2c1e26b2060c00f010218540e280288173003c0358067817204c4c0a80668173030c037800f0032019c06180290ada53ac04081670172037c3f140b9836a57ac00c809b000a032476a8d1b023a345c69a80b90362030489840df801e0064033809b018626f40148081036a57ac00280c902e6037c43680a7051a04b2060c0c10191051600282a3019104b6002960f0c6e1bac1b4816e8187019c2b6800f010206d4af5801902ce001406480c314ca0f24525960f0545030e0338005051a270a033c28d00cd01be1da864080cf01bc00780810ada00149f6815929aa030c033829f0c0e4fb400280c900525ce4b078299267a179416a40678102072403340c3800a0204390800500de4fb4a6a8019001e) (q (ReplayFast.packedGroup 6 0x543758053001a3fc47d2801b007a010200ac05d003e005412c401f84b200a4008801f13d900a602e801100a6001494c8029137e0962014c00d000a01747f78027239e028c014801100a64a643759169003607949408603018101760108316805300440298021004e001406492992336221c902802930ce1bac8b482bf061e48c43af92928053001406481fd03ee1752008c02904b20042020c25d001a009c0028fb71fde3294bf54011805209740088053001a009c00280c900ba01048e98ff120f6179c94c80a30bfa03040f081e5019e0c0c8ce404180520044020800f012e2f0202ec02904ba009c0029117204642dc051803b015e1fec42f805c802300841cd825d001a009c0028011217a3e4c878900900663df2008c0050192096476a80211ec23e3c0798067001a009c16b911720463e940d180a3007601dc8438055171e1ffc008828701e901de0338259001a001406482d71f4a408c01391171daa3d8403f836b00ee001406482591daa00847b08f8f01fa03fc006814f031a0d8a03bc00501923b540108f612ea20bb412e827b00ed01fe303812e80cf014c002923500520964002825d246244e42fe80c91daa009c8d8905501460034097860706d60302029c0210736014c01380050192019c8d882d904b2445a033c053001a001406480671f8a0b6412c8fa480cf097402987190042003400280c900ce09647af8e810bca4b9417680771a82415203bc0a3006602bc3ff930500ee466cbd5910280ef00cc05787ff0fea1fbc02b94e90872170409f80c12271019e12c80530e32008400280c91ebe3a04972960b06225e84007822100fd01960fe8303019d0176811950922d1014e0078041178206c4010839b05090106010981480530e6c010c05d000a009c010804100521bac029860f148618143a5860d0102174c2e7800d0192003c0da89f52776231c06788c91d0a078422982cd204601947d2405d8052010400280270dd62ca4029c0670052001401380410dd6017412b8a5d00a6019e0208005004e00a401092c90dd605cc0b286650cce145c410800b04723ae2029c05300ce033a029c0290082017401380050dd6095c37d86ed023200a4010804100ba001401392c90dd605cc0b2800d0a0a1c243c382ad0d520ac402886cd0df61bb423f8a430e960b241f085f50c3a01dc06781e103fa1144029407780520014020802700421bac158847f0d521bec3668505259205cc0b2878700a20034522405d80520014013804125921bac08d834c80a7115c45a86611f6d008602080210052009c00290bd216e08e48044041804200a40b2800d004e001447b89dd008242f47c990e721da17d48048ed100ee090405190f10c86184487586ff02562822020c02913ba23dc0068027000a26bc4df825f13da0f7c2e9819d03c207dc0208053003e0052029c00d000a03247c4907120d241ec81482c302d2595482382ed118d01067f79281252641dc032919a804301040078029000a014c010811d0a7e0952010c02900a60a7c0f08041004226f40818165004e0014064805d11e25c2ca0e81bb102a2784b0a870f08fe290496386fb12b2290c802874b0f160b2202ec029004e0372029c0410042040c0078029004e0014064805311ba019c06785df1daa44e48d888f104760caa029c041004226f40148027000a0a5c40a86eb03c20104010800f005200340138005019223dcc3089dd040e288c0ce82c1027648147de9201040247e2010c103005205940138005019200840298083020201749e285e701560a5c19840838052001414f80cb00a6008408180050192179c7b08359219254e4298405d82ca05dc2e585ab10a9014e01080410206003c014816502ee16ac198805300fe0202029c0b7138d00860208103001e00a401380050dd623dc0108233030e01fc02940218052001401386eb13ba040c0108359000a54e49574053a5321a1404540418b52040cbea402b814600cc40095148043009c00283490191007e5538027000a096412091c313ba4724b98888b0ff210cc0f081f71a2a45ca00ac00d004e00147db82411fdd0036bd8800d002a001482a8ebb004e032481182d905ae0afc83d9009208e03ec7c7801f0dd600a200fc6970c1a00841a64015802a003400280c90426007c02482110296068469985d314a605c4014981929a5007e0068015000a402475d80270192408c08782e320f61c4407f801f05e21baa00fc00d002a043c00290090192408c171907b0082084c007800520460d143af82ed060641c481481b70c3e539c96f4015801a00540358149000a032410983450e7e00acad9902304221abc00f814c80571cfc0a48503008e0c14a1b8565005500560028eba801b00340298094801b0054bd880890106003402985b900ba025e53580a680bb084c02e401b8036552a044d7b101920014044801500a63b5400681448113014c0448095801e2f02044c0830172020c07f83c081070034029808304260712041c00d000a1db2040c027000a0892010c1b92e4d005614680052f62009c37592c9001a014c14f8213069a1db2006c053001a085c14f400d80a65ec400c800504ba085c00686f10c4603440408275084e117422a844b093a178c00a80bf097e15fc2c98021012a16f41ca8ce48043014c10b80810112020c010401584ba) (ReplayFast.packedGroup 6 0x233410f85c7073e075a004c005133e000492d8009040a1ecc91d802f256e2bec0c1909b040a1ecc3d880f704fe0d04b0c402f840a036c07b4003800a000492d800904ea426c13491bb014a09bc8c68059053e078497380bd0c3e202492987ef02a6073c908400180060004017800903ee0a7a001c005231a0004004829f000a0004017803b1f9e000c925820b254e0172021c13d00c900ee000802f0012010a000c0050076019c002802f00923f3c82f800324960004004824f041246ec1f987fb016a0a3423f890e80930014024918d000a00bc127805b23750126136803b800a417c001924b000200bc352800921360284253808b231a00ec7e780552efa01fa01dc1a7009207e405b4003800a00bc004803b049e000c7e7804384120a7a001c005005e00ec131918d00ae093c0008009053e081c105921124a604fc13382651342426c91d8831009a1fdc0018070807700148dd8005008600ec7e7866100120a7c82f80330146209a02dc00500020bdc051905e80870014017803b1f9e00040048207041607dc90881bd231a04fc02b81d310621fdc08f807100f25b1c01c8427120e491201dc005005e082482f8009053e01247a28f4702ea00ec84d80eb2bf615ac22481430aa6267c38293d680770014051802f0d1620f4990805a80030014017800903c200ec84d8043053e417c12780a123761a2c41e93210002492c02dc0af016a00fc23f94c924890006345883d2642028425380af00025df2021c005005e010c02d807f849e46ea02dc0050076426c0218fcf0176417a021c1e100120a7a01dc005005e00ec7e780430c1609b48c681e9242228ec0074043800a00ec7e7925303da019a01dc26d000a417c017804303c2002414f824f2376028c925804900b60264a72883d264200ec471925308aa491401f8485016500ee00297af21ba00ec0574043800a417c00281e1005e002414f824f2376028c1368005005e0784004829f049e46ec02d80490132113c922845b24a6109c47194e51a665ebc41c925d00864372017c02f000a1112033c26d23190196a7788310fee015c038404b800a2362017c0052136450c82f809100ca00bc7e7800500aa02841328263247602548c6402f800a00bc38180912286002422d821704c602745e1809b231a04dc4e880590c4208a4132934b24760aec8f382f903ae20bc430804b24225a840f1833a8097001410b800907ed00be00280912286494c053800500964914929905f012200bc7e784332e961fc443894e300fd00be002809104c60014025924507c2450c92985f720be00f40508091033e00248c6805929c647ac415881f0fc24b7c079837124222a8c16b96a121ba3e3c023822f005d012e00292530012012c0338fcf089e084c1fb4067800a450c00481f300ce1fc43f98871103e538c55a918d03fa0a7a033c005228607cc82f8055007a01d421380090142019c8c694e3011620ac252881f0ffa2ad4146834b09ed019e00280aa809700148a192530bee417c01e8091242207c40258fcf00fe00148a1921103e217dc01e84dd23d618d486e8aa3084e552a025c0052422450c004804b089e57548c691eb05ae2a8caa590dc80cb00140d5909b20be028435280092496129c0338fcf00ca494cbdf8373248a012c04b921103e202248c681ff016f0cdc58a4097809600241098337051a2e1a032c0052136417c92580a104c6463404481e324221d940324067800a426c82f80a1000a492c03381e500fd019e002909b011201fa004c0050012025c7e7404d80aa060cc1385be80130014077924b0012013404880672136417c05080b7231a0224134925a816f001402680ab84c60242004c0050012494c02680912286029e0f3807f84c64632004c00520be01348a1803d0122019c84d80a104d2099492d923b012e3f3c077924b0306129c00488070ffa02c423f848500fd025e0028067213601340488263231a0164132923b04d2496c8a1905f014202560f282c729dd022e02c945a809b001404190dd009a0a1c145869c81130164a364083800a588a040c0050c16209203fd4ab248901de30381ac80d706640cd88b1147d019e133800520be03a47e78091050e0a2c1368909231a491427081c724a50196002899e80bb494c36288f72489014e00296d2808300146d7402b800a59ca014cde12d22376a013c0050a390086b5d8ca6803f47ec5ca401b800a13ba008c011239e092481e4015800a17ca008c23d047e41da007c00502e900367ed84891fc1001608d800d050e0014b078013001e0f1c5e0400d800a0a34061839a800b009c002805300220174006907b0d6609640068011000a014c83d8021110e411c0649023057e01ac82a400d80ba00440298027000a00a400a86eb001a007c00d91d322da028c2fe802b018207840f781e5246a467406780650612481c1a79278803f003401980050022009c02e80150dd600a408180530082474c94180a3003e10c40e64041801a004400a8005004e017437580210192221c02091c322aa47e405182bf24420c3c3af927e80830014013805d002a1bac014848901c60014008802700ba00543758021110e00340198029020603242198431003e445c8d291c9057e1d7c8d8401f8912028c32f931108561ffc3fd931710be1f7c0859514801b0014008802700ba))) (q (ReplayFast.packedGroup 6 0x5040b2827d004252bc042427d852a00820c2c01b004105060ae82ab004209f40a0818484fb0a5c3d087db052600840ae82970332066c613827d175628fc1d193db00a63072149c7a100420a4c15281fd0dea0f24a57808505510a5e010815d054200640cc82af198231ac14b42af82ba008425881ff05450a860ae82a10557060466082a982be0574010819b16f2614461342a180420574366819b010a308415083ea854b00841d383a31b510a8e0ae80210336066457081f917550a86010815d03360664570827d184e2eac2748053099e5d52149c3b3022605740108199010a0a4a0c0c19900430a3401041678e4a167c99383b10e6a2aac493868f09063732010ce0b0042329c0af80e70042329c2d58e010026057470485a923965244460863f1c0a296c5b08a111b62059c5628c0c8043057452d818100422d840b381ff1b6238141518d7d07662304081863f30ae382a0b3ce0b1c12004c0ae856d16c2059c0ff8ca71c0a0a8c6be82a111821c946ec863f0eea615cb4284ac85473824009815d1c0a553c16888d72d860a64a0342a18b3e2d840ff8e051afa1c9463242998222003a149c0190ada0a4c66040858ada00640ae81990f4212c414c816702520a34042959900461f6c2be919714150a6600c856d02ce31d465d894b19110a5e0cd8c26852b05740cc819b1982309c547856d0527059c5bc428f83323302144c1991985092e0cd815c843b06640aece0702ba37a410e8289197a0eec7e08b74843b05746f48785077a0fc40bf415d9c922dd46c88e070706017c10e8cbd02ba0e841478e4b150e065461181ff1c8a168c3928c650f3236fc14d824a843b36447038e49052636fc1468399053a0e7c193838300be1df4bd28a1b10ea21dc2b98863109e1dd499f879b06a22ab4a2a87190cee08747228e3b0a42040cb1f809085270a3c9d48e4a851f39246c88e0705262a1c5ba828f197a07e472283a31356252c7f681031b7e308c1a091de851f381cb558e0705262dd41d18a871b2240346df8341010a160c1478e488527017c1bf8d9085135aac6c88e4b14a239241448dbf068205941d4828f81ce003c99d859902061324722428982ca39244a594af1c8909ee1a08282810b02140ac402395fa32f44d9827b004632ec0ff828280471f540118cb70b5606ec0078c970206503463a40238aae1f54af988c10c7e1dd4011872518e9008ea1f96752b9e040c0118c968507066c5d5427f833630a213ecde90336301a13dce411c0609ec65c8a810336307c2b6816716e509ee0cc8e0284f3122421981768407053424480c08237080c08d4277ab3a2e52101c2df05ba43ca08dd16d02360b8485b41c98392003a0c9c165032500860108e06826315b40b341098b0216540734013ac1e017c1ed8013026204241cc8e2d077a080a084c05f07b609dc13c80c5021109e61de801284ef017c00987d1077a07d2098c13107d509ce0dd806283871744bc44005800a070a138c00517f1063e002818e84c30014356425f800a13d212ec00510e5096600285c284ab00141f14251800a0dd2124c0050cf509160028a0e84870014b0f4241800a0eda11fc005063905fe002817e847b0014130423b800a407211bc005055508ce00286aa84630014291422b800a0912113c00510dd089600288bc844700143634221800a21aa042c0050109087e002853c843700144074219800a269a10bc0050d6d084e00286908423001441a420d800a0db2104c0050bad0806002835283ff00142bd41fd800a0b4a0fcc005120107c600285fe83d7001477d41e7800a1c1a0f1c0052c09077e002938883af00146d641d5800a287a012c0050049073e002878880bf001402f41c7800a090a072c00501c907160028e68837b001483741bb800a521a0d2c005034906e60029806836f001486641b5800a5b6a0d8c0052d5d06ae0029612834f001456941a3800a44220d0c0052905067e0028946833b00146744193800a1c5a0c6c005204d061e00290f882fb0014770417b800a3ab20bbc00520b905d6002918a82e700148314171800a48f20b4c00520b1054e0029096829f001491b414d800a3f220a5c005236905260029242828b00148c34143800a495209dc00520c104be0029212825700148f4411d800a42aa08dc005229104660029144821f0014809410b800a44f2083c005227502460028090820b00148014101800a436207fc005208103f600291e481eb001478040f3800a4752075c00523c5039e002817a81c700147e340dd800a4922068c0051f99033e00292568197001490740c9800a4852061c00520b503060028f80817f001486d40bb800a422205cc0051f5102de0029098816b001484040b3800a3fe2055c00506f1029e002908c814b00148b8409d800a46e204dc005234d02660028f8a812f00148244095800a4822045c00520c90226002925080ff001492c4079800a498a033c83f07220e146fd4063800a28cc4f94011800a00447e1405d800a0dda005c0050016039411e823680b70014a084007800a001a024c00510e61b1c24084a7205e409c052808a807700141cb402f8bee079c9b24009800a57f2001c3bf03250006002800124b6267c004800300c648ea001c0050002496c13a826f04d2426c8c691bb030601640528003017a202440387ef05ea) (q (ReplayFast.packedGroup 6 0xc2588b0a8037035c00d802b16a9006e001801f051a006c4148b6b16d2003c0708bc0803703dc06b85ab003606ec5aa401b851a081400f873b01ae006c094834105022dac5b488d7001e03860898b391e222cc206bc94d040a2d8c07084c716d2035c265841f16c903865b4800315f60604070816b07662d0a070c16b16862da40818b31051a004c00d811309524c2c59c401b81b60812001c01b05da03dc00f801b01c204c4001812502060bb40af85b916b60e0c1cf8141167231ac33a942d25ca075c07980eb0f5e1ecc3ad876527fe554409589f501fa580c1cc86cf0001050608185a316761c942b1412596b60e0c02f82ed167650b41938125023e050459c98532ea2077c3ad80f28007003c0708f4f01f6040c1df839300360a9c08f832f053604c4176801f16765c0cac7838d00060c3459c40039e9e03ec10883bf0b7216a408b8565034e0744001413182620c52092c1250ada477c11d815082635e9c070c01b003e0644070819b0962047c6358b390aae167c098893f071a0c9c08a808310a504c614d8c6b1672155c0af893f071a0a74098825116bd038600d815f003e2e5c0708b391296055a0c8c01f0f921f545cb414196b63fb459d40e18b52039a00dd2a51686006c08f819b1699006e5a1801f01c22d041c1877d02be52bc00d8b4d1672155c0c88141168d06465a694af1672155c5a1801f07062d9c1468a3481c3007c2e58b4301c2066c258811f054e2d4a070c5cb1699007e00f827716d9007e0708a37003d03860c88b9d12c22db45ae877f034a047c5ca827718d610f459c859b0aae06ac5a88e9701c22e2401d84cb170506ae5b692a504ed069609b801e8323007c5b697a704ed061620c8020810b02141bf838d16b906060cb811e824f1a04093416b85da03da0a0c5ab0401035e4428b6281ab06d494840c783e2127a049c5692f810216b328b3c8097023c010402d809600b404281990336024c0298a0117cd024e63b85ab0376031a042c02d0096364c2d581bb1af236841c18006805b012c0ab801901aa00b400481f90c8d00b601680d51b3211fc02581570f8e004c0428c7d032a2fb414c8e5b1b4206ac0a0408581aa366c0168d9902ae1f1c00983eb010a576c06b88ad0a9e23fc0f884bf098a3684263809281ab00b402581570f8e004c1f581990336136406a816b2a9e230431f8181140202145f4418187d6136423f80d502d6553c4608ba318f20a6472d82090041035600c8009030100b602581570f8e004c1f584cd01aa0fb40168199033616740078019020605740b58113030307e45d1416b98f628045f5415d8aae4f3a016c0d507d611fc0ab87c7002600640ae800f03fe0a640168ae727e25104b5e867f011e18240138291149a33b206ac04b02ae1f1c00980d502ba00b40a0c141050d0576025815717da065463e8da1000e0e0c9d98d78828311fc198838f04e1049e1c7800081ab012c0cd81990f8e004c1f580d501ce16042d4812714022fc41f488a129222fcc4608c8f0eea50ec5f04127809606641f584cd0f8e004c6408c7b1142553c64188c5273a23fc35292ec81ab057c0b280c7afda001a025c7c700260fac00c8d850796012c639805303f228046bf93971b060fa4a4888c10c7e02146c080c7001e040c287874307da1c640af83eb1afe36244508d8b27c606942dc85690e7603543b593730caa111c4e040d59afe1f1c1f588d31b12395c4508d8a818f004c01084f303560352042c1f1001e3a5408194350041012e6c283cb0f8e004c00c819717c607fc14c8d83009635fc0428d811cb600840419408810b36141e58019032e2f8c0ff8d830aae1f1c00983eb009635fca4888bf0b3613fc23685f11b162aa46c48d431ae5012e6c283cb032e2f8c14c856d0032016c025858f0b1205840b1812729d602149aa85530eaa1a62042cd85032e2f8c00c83cb0532016c2ca81ff1b060faca038d810be223ac6c5404188c60082011cd3d0041000e1df81b102d612ec0014021851a00840ae802314d2008c0c88cbf010a2a2c020856d018e2dda042c1810322008c9d48cbe80830a3401180851c9a06440208cbe826316043bb82008047060401185af026206440c08c97309e04c45ab4023828206140c88131192e06040108cc100461cec7364185830204c43668021256e0efc6f58681071e00040298330828305040c08131030a01046034185849600820a0c02102ba0644141413182ba05040988b78828300843eb8141026206141cf819b15c231ac49f8b39155a0c6cbd241418262064457e413182ba06440988cc1032204c44d9802103360e0c0118bab03fe0a640a094070aae2d9c65b413180320084125815d03f2014c0988021183a3084613855707062d9a0c2c19103020614644984f030a2d120c0c15d010a2dec0428a9300420604661800f127209fa0c2c27b00420614042828902b909ee042818504f6172c6f6427b810a0614727818500420e0c137c6cd043b1f6c003418580421d1c0c8815d2752061464b9661077209ec0cd8bab04de58620c2c191275200840c2815d0fa60e0c3be827b05064cec1d98cbb276a31d20c8c21d004106169d48021051e05720a0cafd136607fc65d4085803202140ae818502820594146827d0042066c1518a3f18422f9402d8557071a064460e4085830a) (ReplayFast.packedGroup 6 0x5cc15f86630c4606b407f4059803a05a40188039006a0164213843311ce05da02cc003006200e4026c093004100de9e38002806300d400e80330002016401b820d0002024403d8f85262e229421684832f1a09a40184037803a00cc0008059012200d46d3804d000603b411980550142091c2448265006e041a03dc267046501460d994ee809b000c01a8033021e01340038765044e07bc00e8da701da08cc02a813f00e21fcc40f8df70eae05ca026c01d006606f401a800100b210cc0488263010900e6019803900a21c14026405982d2091c0854051806600e400e80050e02013602f80268073007401c4033803a013401980398dfe1bec0024033809a0074019803900f60012019c033006a01440c6801d02d20a7c0f0820b02ee16fc219861f0bea2b3201cc4c7035e013433b8033049a210447d803500a2063402b801d02d200e407680b300f605dc075843303da01d43f8805f10e2538c3724033809a00d4028803300b201ee10589c680b30074002800301da054c05b84e1017500ce01a801d13ba0154019804d0c22014404c802100f6029c02c80cb027e07a403887f110e2538c11a8142814f015421981ed29b220c43fb80710272274c0804099800600744ee8005009a024e276833080b3081c4e3404d80a200d400e800100b22774002808500f6015c026843304f2000c0bb80ed016e028404982650432060c05e89ed11ba202405f8b81019d024e4ee801d006a01440008005010a01342198177000603b405b80a104f200e403d805703c2081c065813f187601c2026c03500a200744ee800100b20014042807b02d205240268002810b02140b481450c6a0522042c00301da0214300888b0ff2024c05b80bb03da3452049c0a1039902160bb934f03190136076815301420134132814e80b327740008035003a01641468325001e06e409f89bf18624fb453d89ec80b30384130405183ee0982021c0a10146029a01ac0350446086c12f4035808600d437d88e8806b0304021826701320284068804904c6099405c80e300b2060c05e88090fde00d44e3824880930a2c0014043803a0304000820304c602e400e814d007e099413380e30132016405080378306263c058403584ce536404c401d80060a3400e40318276091c08c401d803a013c007401d803a00c401a8907043a0244132810907e100d600e80310002001c10e801911ee003c01a896f03e258a4042403581221ceca21821301fa09943e0401d8b5200c401a80ed0442003c08481bb01ce006447b957b01521cb4131801d04d20994731822b0f820f3c53240358a0208742b285b70e7600640cf92f701e100c6001804900621404146860f0662287435496030a9608d412b8493092e0fe42028665004200d4aa58515006e03940218f07042a024c0d1805101f203240b281eb03b503264bd84c0808700dc06482072666087201ac031051a0cc4202860f009200d401bc42f044500d6018828d06620fe40108405092e124c3079603143a012407a8f07008600d401b811c81eb10bc06440e5804224240e180c9834610d411e4049851a03da018c28d0c1e0124483840d080e00c40278493092e1244476804280cb1d9400340438042068c1118435143a27dc11a823d2ffa070c12c94bb0482078402180a500ca04f41228104814b029411c818c8087047402181868093012424980c8812705ec07a823902f90126146860f046a032408980e502c605944f981610b12163c307828d092e001c08a83fd08fe109c0d1822304b2152c3ed872d26aa024c39d98090eca30b497b824104d606dc02440e58c1e0a3424b8007022a23b407241158b1a161c2ca8a0881cb545c072411387fa183c21740e591ee039496340c9abae003a062c465004100ae06480c5005503f60c487da81ef183c47640f38c0a1be4276978e813b0274219814a81d705a4362817681c3024410381fa81b728a467c40c9819230ba030c0612a85035e607867f1831027e1cc806b013d032695e8e12818b066c1d74085941a0b140cc969280c3051c0ca8061188101ee05c8145086605d2002c463000a0082030c199028d00ae5d68199181d007e06284eb0701006e16f81c08007000c54f801b0006007c08f806100f6021408f80610056006c001801f169a2e5c59d894b047e2ce2042c11f00c2004c0158003003e02145828b4d27862e5a042c11f00c2006c001801f00f701ec0cc8b0a80c3004c015801b0006007c030859f0192021406b80db15ee2bd457c8115053a0e7c3cc815b00b5036e00d819900c1035e00d80c9010a0a3403080091672155c0cc8003003e2c1c57c8b6715fd032600d806103320d1c146801f00c2004c0018af5047e2ce406b891f115e020cc2b40618036000c582802b169a0e94009801f16760c9c08a806108862d6a030c28d00c20d0cb334061871a0e6412a809501921d5c3d980cb025e1b3cae34013851a004a015c02b00c21cfc00d8003003e2c1459d8bc1071a0ecc0ac81290682040c0868113167226ec5cb85b7051a0f0cb4182b32cce05e2030c01b003e1f4c14683988057006c0cc8061003600ac00f40d78036000c00f8af5160e2be41c687252e26309439b8afe80c3006c00f87d50e7e000c7ef80db03320ecc19a806102520d040ab8103021a2ce41c6940d2e222be43bb82168057)))) (q (q (ReplayFast.packedGroup 6 0x2c056802e821752b40174107a78200ba082c02f0016536a080c6a7005d03fe341802e81fb1a0401740fb8cfe00ba07cc00b1afd03de0058a9881eb002c65440f38016384a078c00b14bd03be266802e81db135c01740eb89b200ba074c633005d039e26d802e81cb1f1401740e38016385a070c00b181d037e374802e81b7002c66540d9801600bc06481268107020c0d440c3808e030a069c00b27b900161c8800481a3002c72f40498b6e0122035c06b0189033e36686ca80b31b34a7f400380b2000a018c031000503361a380da804f1b34013406f80de000a00fc347003d032e0bf800280bb017400140c98d9a0cc2034c0690005031e9d88002818707540014025804a000a060c1cf000502fe1a38e42817b06ec00140bb855a000a05cca37000502de366936e816b1b34b0b40b38d9a5802058c6cd2c0502b636695f4815716bc001407f8342000a038c7870005019e3c2800280c7059400140498d9a1f6a023c3b5000500e694a807e803b0e1c016400b814216ac0dd800b013a019a005c5ab018e00740508049051a16ac4fd8a1d0c0a199c0b6849b00e22424009800b00cd007602480a1051a011c2d58039003a198c0f889f6803b16ac14680470142012401c801d008e183c48488ed00c500e624e8909042600e4106400b8a9623b450e86a9001608c4a8b8154815308b4001408b8a662e2c04540a78602231a02bc60f00ad029616f802c813f1cb40564099850a204204bc21f000502561dc800280fb064c0014075845e000a031c259047a1b5c0d1405b8452000a02bc493008900d6b308002805306140398074800700d4001819b0052000a005c8ed001500ee2d193e08007000c0318c048067061403984c2805f0a3402340298022065c64a40038022000c64a802f190a05640018011192a00bc642801900be327401a801300fa012c01d8c9930de5022001c0350332003c08881030032017c01a80131ae6377c02b80670006376c01494090fc600cc03580950041000e007810300ae017c6ef81f1006a004c2d5805b0076000c04ac4c703523792001c6d50006126c34a809907da011c6ee84d3011900a60078103006a004c6f281a9098e00a404b800280cf007c002405780be377c01a801300fa012c01d94091bb500be017801100ae328a017c011005e00d41c68066805f00440174057833200d2017c0570032017c01740578022015c193816e80cf06646384057806a015c00881991945018e008802e80af00d400882ed00ae0664031806714ca00d4009828d008e04240078c2d02062e6c36481a909a6326a033c035033202540fe875b18e21c940b84063806a06641ce828d008e31c439285350141015e01a80110332327201ac057051a02840078a4f00ce27b401a8dfa80af0a140088de100ce001402b802e80430084acf8074808f00440318133013e011c0fa8006808f04cc04f8aa9008d000e078800280e701cc001404b8096000a050c28700050276077800281370364001409981a6000a03ec07d0005025e0668002812703a400140118022000a047c26507e1022e06f8e34810f021c045408d8b360572042c7c507c901ee21384088043119c010407588c20082039c4e7004101c622a802080db1164010406b883a0082032c5690041018e51c8399196201ac0038ce119620e341f5405f83fe000a023c399008e017c0cc8e3080bf011c3ed8399147238cc0cb8a3907d600641cc8013147e017c0018159000e07fc51a812d03ea389439b855702ce385202fc3990026000c03e808f03fe00ec0108e250fd23852023c3eb0fb632c4670838d000d00d60078005008e004c1cc868100020cc42d5805b037616240b0806304861f6c39d803500d900c60f180310772231a02cc6c12cc1015e046800280a7455c16f9286809b0c64a618c39032a388a021cfef08664a0201cc22503790046c27828d1f82004c02987db050e09941988010804f0cc4013403781f600d43b88cef286100d62b289e4806715ac010403182ca02aa017c1d923c258ba00ec1f10935001601b800301e2010c0198005006a000c00e810b006200e4017823d0866013202ac3472c1500be0178035006e00cc02180b500060a2c00280a100aa00c401c801d1b4e015c12c8065048204fc02c87f1215201cc0db84272975016602a8871100a268405e8187030609ac0e340578c0a198c0798d1e800b00c401c8059006219a400e803913f60012021c0030062010c01c805700b30cc424a827280af00dc0784043805e08e40198035008607cc0f781c500ca026a021c0310072010c23f8330808700bc01a80370066097411c801d1b4e01540218057013652643f9807500ca027202bc13f187642a201bc03700a303b400140378066099c13a825904da00bc01a801d1b4e00140d1805f048600dc0858187085a01443b281e680a3015c0284037847202940a58485138900be01b80b304da00dc059801d02d200cc0878035031a079402c8177086609d409d94ef106622ec0174059806a00cc087818d03ca015c0188037016600740b480391b4e016409d862103a620c43fb800301da01d421680c280b3181411a4037806a00740b48033021e00c401c8da7000600dc02c809303c201543018021086605dc30294bb042a063404b813f00e21fc43f98871103e538c6fb81bf0276) (q (ReplayFast.packedGroup 5 0x94c01840078006001606c80a08007001c01380110006361463980051b06564c005400581f2361407587c32a9e230410487c31b0a004463987670eca0014005c19717c5001602580f901d6553c45f855709fe16940088c730032003c0f88103021a044408f808d0d4a0fb4011804100d6360402887e308da027c6a1807480070044001800b01e603d40cb80e100960014050400b81f600340504003800e1f0c00585a9000603cc07b80e70105000e001800e801b032401c4003804e001c017833d0eca1d9c3a987c3001615f42bf85a901f600ec0068059000603240504003803200041c88387006a00540888619050a0d1405d8002806b00646aa8553026a12d42108035050a0d1408687e30152027a006c0070f86002c2d4803b01da03ec0088765067a009c01f928b24f641ac94287250866003411d804c807f032412d80ad0192040c2d48581004e00fc07480b500620a14066403f80a6037201dc04f00f5002e00880270076015407d80ed00ae388c4fa80430016045cc29400b81a6002c30b803e80af03b407d855d1c2202f202ac02700a900ee392803b01e6039cbaa81a900c64db201dc55901f60fbc01d877d0179010e4fa9853022e028402b8038807f000494582df22b100f606480fd00730e4400040078026017400380c900020e44016400780ba009c0038039015a094c016800f033a00f40c7403980024a640529168800f017400380270132096c103824f253200e49408087239e146401f80a301aa010c0368237015e1ffc01693170e4a0fd2036c23b00da0d52021c09d0085017607e80a0802f3dd406240078102001c07d8677004e02440168011002e01e4392805581ee564c015401781fa0e1c02d4007805a009c003929900f202cc05680b70c0a19a43328016800f009c04480b3015a02dc30286690cca005c003403d80aa00f200bc019070e01f402e8301118e0adc08d8017041e3a3a044c00105be0b848b4818b21e100f603f80a7012d008e0398022804f003c3ad80130ec21d3c01e8027014100f60e596ac8037027400d928d0232028200dc09d011241b4064825304b6024c8e3915d2142028c01e80af0ffe1fec982885f00361a2c948928f0c1a0412024c60f01620414011402f809200ba022c0cf005d002e005804480b300bc005805880f7002c03d402180160082015c00b0055009e0058027005d035e00580d7005d049e137802e810b021401740c9801603240174125887600ba08fc6d3005d04763d2802e823300bc0059694822b228401741138016575a05bc00b016e00ba087d6ff005d02d6017800b016902ce017800b016502c6058802e815b) (ReplayFast.packedGroup 4 0x36cc08a87350762386c08580228057000c03180e5004a1e8419e80270ef2169407d80b900521e5409289151b6a571465740298e4a00b2012c003002e004c60c80d7004a16945d4802917ea2aac5f14025818e0092014c04717c600f402d8069018601fc038818e804f04a4023834100de2af495580c103ba01da011c04b0045009600180171832305408a8c10804303147ba802726f9005e0088013004a008409b80610006005c6558115195d005e00180fb0f420cf401484c70056006c00b402b832e387200bc0030ef2169407d806508da021408e8631112e2454245879507da1c6400b402980061e8419e81971c3a03bc080928d251e02cc02240258006008409b87a101da009419e80592a863f9c09f8007244d009600180ed0f420cf400d40218f4200840018cb3067a32bc075855f2926230400d8023041232b42d4805718e5008e001806500e600a40248106804304dc0cb80610142006601e8d848007000c07180110032000c06840198006066406d4003800a000a00ac73b0b6e003c088810d0ada006408480bd0afa16ec01280a9012a025c0189377006e02b4048828503910036033808f0195000e0078003001a0382001c0f90006040c078805f0222004c07980f70352131c0738065009614ec010400d802204dc015400b815a))) (q (ReplayFast.packedGroup 3 0x19401088ff0c62037a003c003000e004c075954f118218fc2ab800f020650fc004800d067a00a471a40078006004400480bd0b5238a4713804d01f6001c00080150246360a004c7a1067a0024011801d024d002600180110f42004c011877f002e306405f8009067a38b4713859d01d6155c9c2801b0e6a05646dc4023804a02e40118cb3004a018c3d0833d004e000c3d080130046009471680eb00c652bc713954f117e155c27f80b90b6236e439a812111661044045810f1c42026c001801301d6553c46085570b4220ec3528033098a15fcba740238006018c01287a1067a009ca5787790b4a02e40158e23195a) (q (ReplayFast.packedGroup 2 0x44002800b0011000e07f8002800b00146d040078716001a005c199000d00266408005800a001e05080070192046400f8000800f0024003800b0155002600380091c5d002e00c8e2c800f001c006800f0192019c005400d801e000c00381030cee004c0758009017a0cf42d4801b022638a4aa79409118a) (ReplayFast.packedGroup 0 0x142000c0648001000e)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok39267 : (runProg 6 (evenMask 217) (s39267,get4 s39267 0) p39267).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H4_R1_H1_R1_H3_R1_H4_R1_H1_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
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
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z322 := (m.lowC 6 0 [7, 4, 2, 14, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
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
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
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
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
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
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z716 := (m.upC 13 1 [9, 29, 45] (by decide))
  have Z718 := (m.lowC 13 1 [12, 15, 9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z830 := (m.sepC 16 (by decide))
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
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z967 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z991 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z997 := (m.upC 19 0 [18, 27, 3] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1003 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z1004 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1034 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1100 := (m.upC 21 0 [20, 17, 29] (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1102 := (m.upC 21 0 [20, 17, 53] (by decide))
  have Z1103 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1104 := (m.upC 21 0 [20, 29, 53] (by decide))
  have Z1105 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1112 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1113 := (m.upC 21 0 [17, 29, 53] (by decide))
  have Z1114 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1115 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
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
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1234 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1237 := (m.upC 23 1 [22, 7, 55] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1240 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1243 := (m.upC 23 1 [21, 7, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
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
  have Z1329 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1418 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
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
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1532 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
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
  have Z1626 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1629 := (m.upC 31 0 [30, 29, 63] (by decide))
  have Z1631 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1632 := (m.upC 31 0 [30, 27, 63] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1637 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1644 := (m.upC 31 0 [27, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1694 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1697 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1753 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1801 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1840 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1851 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1864 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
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
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1955 := (m.upC 37 0 [39, 33, 53] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1959 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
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
  have Z2009 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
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
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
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
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2196 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2198 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2242 := (m.sepC 43 (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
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
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2337 := (m.upC 45 0 [44, 37, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2364 := (m.upC 45 1 [44, 37, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2660 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2687 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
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
  have Z2736 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2745 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2763 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2772 := (m.upC 53 1 [55, 49, 37] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2811 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2812 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2816 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2819 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2873 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2878 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2882 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2885 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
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
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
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
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3113 := (m.upC 60 0 [61, 52, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3151 := (m.upC 60 1 [52, 44, 28] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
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
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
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
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3460 := (m.bitC 14 0 (by decide))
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
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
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
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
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
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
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
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3843 := (m.bitC 57 1 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3955 := (m.poolC true [47] [16, 32] 1 0 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3982 := (m.poolC true [7, 14] [16] 1 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3998 := (m.poolC true [7, 25] [16] 1 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4002 := (m.poolC true [7, 26] [16] 1 0 (by decide))
  have Z4003 := (m.poolC true [7, 26] [32] 0 0 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4007 := (m.poolC true [7, 28] [32] 0 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4015 := (m.poolC true [7, 35] [32] 0 0 (by decide))
  have Z4019 := (m.poolC true [7, 37] [32] 0 0 (by decide))
  have Z4023 := (m.poolC true [7, 38] [32] 0 0 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4030 := (m.poolC true [7, 47] [16] 1 0 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4042 := (m.poolC true [7, 61] [16] 1 0 (by decide))
  have Z4043 := (m.poolC true [7, 61] [32] 0 0 (by decide))
  have Z4046 := (m.poolC true [7, 62] [16] 1 0 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4054 := (m.poolC true [11, 14] [16] 1 0 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4062 := (m.poolC true [11, 21] [16] 1 0 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4074 := (m.poolC true [11, 26] [16] 1 0 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4088 := (m.poolC true [11, 35] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4102 := (m.poolC true [11, 47] [16] 1 0 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4114 := (m.poolC true [11, 61] [16] 1 0 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4118 := (m.poolC true [11, 62] [16] 1 0 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4190 := (m.poolC true [14, 19] [16] 1 0 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4194 := (m.poolC true [14, 21] [16] 1 0 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4206 := (m.poolC true [14, 26] [16] 1 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4210 := (m.poolC true [14, 28] [16] 1 0 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4230 := (m.poolC true [14, 41] [16] 1 0 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4234 := (m.poolC true [14, 47] [16] 1 0 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4238 := (m.poolC true [14, 55] [16] 1 0 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4250 := (m.poolC true [14, 62] [16] 1 0 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4284 := (m.poolC true [19, 37] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4306 := (m.poolC true [19, 61] [16] 1 0 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4322 := (m.poolC true [21, 26] [16] 1 0 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4326 := (m.poolC true [21, 28] [16] 1 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4334 := (m.poolC true [21, 35] [16] 1 0 (by decide))
  have Z4336 := (m.poolC true [21, 35] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4346 := (m.poolC true [21, 41] [16] 1 0 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4350 := (m.poolC true [21, 47] [16] 1 0 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4362 := (m.poolC true [21, 61] [16] 1 0 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4366 := (m.poolC true [21, 62] [16] 1 0 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4422 := (m.poolC true [25, 26] [16] 1 0 (by decide))
  have Z4424 := (m.poolC true [25, 26] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4434 := (m.poolC true [25, 35] [16] 1 0 (by decide))
  have Z4436 := (m.poolC true [25, 35] [32] 0 1 (by decide))
  have Z4442 := (m.poolC true [25, 38] [16] 1 0 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4446 := (m.poolC true [25, 41] [16] 1 0 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4449 := (m.poolC true [25, 47] [16] 0 0 (by decide))
  have Z4450 := (m.poolC true [25, 47] [16] 1 0 (by decide))
  have Z4451 := (m.poolC true [25, 47] [32] 0 0 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4464 := (m.poolC true [25, 61] [32] 0 1 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4472 := (m.poolC true [26, 28] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4494 := (m.poolC true [26, 47] [16] 1 0 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4498 := (m.poolC true [26, 55] [16] 1 0 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4506 := (m.poolC true [26, 61] [16] 1 0 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4510 := (m.poolC true [26, 62] [16] 1 0 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4522 := (m.poolC true [28, 37] [16] 1 0 (by decide))
  have Z4526 := (m.poolC true [28, 38] [16] 1 0 (by decide))
  have Z4530 := (m.poolC true [28, 41] [16] 1 0 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4534 := (m.poolC true [28, 47] [16] 1 0 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4546 := (m.poolC true [28, 61] [16] 1 0 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4590 := (m.poolC true [35, 37] [16] 1 0 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4594 := (m.poolC true [35, 38] [16] 1 0 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4602 := (m.poolC true [35, 47] [16] 1 0 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4606 := (m.poolC true [35, 55] [16] 1 0 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4614 := (m.poolC true [35, 61] [16] 1 0 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4618 := (m.poolC true [35, 62] [16] 1 0 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4632 := (m.poolC true [37, 47] [32] 0 1 (by decide))
  have Z4634 := (m.poolC true [37, 55] [16] 1 0 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4646 := (m.poolC true [37, 62] [16] 1 0 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4675 := (m.poolC true [41, 47] [32] 0 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4678 := (m.poolC true [41, 55] [16] 1 0 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4690 := (m.poolC true [41, 62] [16] 1 0 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4702 := (m.poolC true [47, 61] [16] 1 0 (by decide))
  have Z4703 := (m.poolC true [47, 61] [32] 0 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4706 := (m.poolC true [47, 62] [16] 1 0 (by decide))
  have Z4708 := (m.poolC true [47, 62] [32] 0 1 (by decide))
  have Z4714 := (m.poolC true [55, 61] [16] 1 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4730 := (m.poolC true [61, 62] [16] 1 0 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4742 := (m.poolC true [7, 11, 35] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 35] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4777 := (m.poolC true [7, 14, 38] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4790 := (m.poolC true [7, 19, 35] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4808 := (m.poolC true [7, 21, 47] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4840 := (m.poolC true [7, 26, 35] [] 0 0 (by decide))
  have Z4841 := (m.poolC true [7, 26, 37] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4874 := (m.poolC true [7, 35, 61] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4887 := (m.poolC true [7, 38, 61] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4896 := (m.poolC true [7, 47, 61] [] 0 0 (by decide))
  have Z4897 := (m.poolC true [7, 47, 62] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4932 := (m.poolC true [11, 14, 47] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4940 := (m.poolC true [11, 19, 26] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4993 := (m.poolC true [11, 26, 35] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5021 := (m.poolC true [11, 35, 37] [] 0 0 (by decide))
  have Z5022 := (m.poolC true [11, 35, 38] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5049 := (m.poolC true [11, 47, 61] [] 0 0 (by decide))
  have Z5050 := (m.poolC true [11, 47, 62] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5213 := (m.poolC true [14, 21, 35] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5217 := (m.poolC true [14, 21, 47] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5249 := (m.poolC true [14, 26, 35] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5259 := (m.poolC true [14, 28, 35] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5261 := (m.poolC true [14, 28, 38] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5279 := (m.poolC true [14, 35, 41] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5298 := (m.poolC true [14, 41, 47] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5306 := (m.poolC true [14, 47, 62] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5358 := (m.poolC true [19, 26, 47] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5382 := (m.poolC true [19, 35, 37] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5410 := (m.poolC true [19, 47, 61] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5480 := (m.poolC true [21, 35, 62] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5501 := (m.poolC true [21, 47, 61] [] 0 0 (by decide))
  have Z5502 := (m.poolC true [21, 47, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5590 := (m.poolC true [25, 26, 37] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5599 := (m.poolC true [25, 28, 35] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5645 := (m.poolC true [25, 47, 61] [] 0 0 (by decide))
  have Z5646 := (m.poolC true [25, 47, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5654 := (m.poolC true [26, 28, 35] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5662 := (m.poolC true [26, 28, 62] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5672 := (m.poolC true [26, 35, 37] [] 0 0 (by decide))
  have Z5675 := (m.poolC true [26, 35, 47] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5700 := (m.poolC true [26, 47, 61] [] 0 0 (by decide))
  have Z5701 := (m.poolC true [26, 47, 62] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5723 := (m.poolC true [28, 35, 61] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5745 := (m.poolC true [28, 47, 61] [] 0 0 (by decide))
  have Z5746 := (m.poolC true [28, 47, 62] [] 0 0 (by decide))
  have Z5748 := (m.poolC true [28, 55, 61] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5794 := (m.poolC true [35, 37, 61] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5809 := (m.poolC true [35, 47, 61] [] 0 0 (by decide))
  have Z5810 := (m.poolC true [35, 47, 62] [] 0 0 (by decide))
  have Z5813 := (m.poolC true [35, 55, 62] [] 0 0 (by decide))
  have Z5816 := (m.poolC true [35, 61, 62] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5830 := (m.poolC true [37, 47, 61] [] 0 0 (by decide))
  have Z5831 := (m.poolC true [37, 47, 62] [] 0 0 (by decide))
  have Z5833 := (m.poolC true [37, 55, 61] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5845 := (m.poolC true [38, 47, 61] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z5855 := (m.poolC true [41, 47, 61] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5864 := (m.poolC true [47, 55, 61] [] 0 0 (by decide))
  have Z5865 := (m.poolC true [47, 55, 62] [] 0 0 (by decide))
  have Z5868 := (m.poolC true [47, 61, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5990 := (m.poolC false [3, 27] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6194 := (m.poolC false [9, 27] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6494 := (m.poolC false [24, 27] [40] 1 0 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6542 := (m.poolC false [27, 33] [40] 1 0 (by decide))
  have Z6546 := (m.poolC false [27, 39] [40] 1 0 (by decide))
  have Z6550 := (m.poolC false [27, 51] [40] 1 0 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6562 := (m.poolC false [27, 57] [40] 1 0 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6566 := (m.poolC false [27, 63] [40] 1 0 (by decide))
  have Z6568 := (m.poolC false [27, 63] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6626 := (m.poolC false [30, 63] [40] 1 0 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6721 := (m.poolC false [3, 5, 27] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6727 := (m.poolC false [3, 5, 53] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6760 := (m.poolC false [3, 9, 53] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 20, 27] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 27, 53] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 27, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6861 := (m.poolC false [3, 30, 57] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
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
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 27, 33] [] 0 0 (by decide))
  have Z6996 := (m.poolC false [5, 27, 51] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 27, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7080 := (m.poolC false [6, 17, 57] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 20, 27] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 27, 53] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 27, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7256 := (m.poolC false [9, 27, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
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
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7452 := (m.poolC false [17, 27, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [18, 20, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [18, 24, 57] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [18, 27, 53] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [18, 27, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7544 := (m.poolC false [18, 30, 57] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [20, 27, 33] [] 0 0 (by decide))
  have Z7592 := (m.poolC false [20, 27, 51] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [20, 27, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 27, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7706 := (m.poolC false [24, 30, 39] [] 0 0 (by decide))
  have Z7707 := (m.poolC false [24, 30, 51] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 33, 63] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [27, 29, 63] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [27, 30, 63] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [27, 33, 53] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [27, 33, 63] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7758 := (m.poolC false [27, 39, 63] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7762 := (m.poolC false [27, 51, 63] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [27, 53, 63] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [27, 54, 63] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [27, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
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
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [30, 33, 53] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7810 := (m.poolC false [30, 51, 57] [] 0 0 (by decide))
  have Z7811 := (m.poolC false [30, 51, 63] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7814 := (m.poolC false [30, 53, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7832 := (m.poolC false [33, 57, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  intro h8 h16 h70 h78 h87 h88 h90 h96 h112 h124 h126
  have u8 := negOk (f:=f) (i:=8) (fun eq => h8 ((cell (p:=z) (x:=7) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u70 := negOk (f:=f) (i:=70) (fun eq => h70 ((cell (p:=z) (x:=5) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s39267 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R Z6907 u70 70),(R u1 Z3 1)⟩,⟨(R u88 Z1022 88),(R Z4424 u90 90),Z7726,(R u88 Z1022 88)⟩,⟨Z1772,(R Z5000 u126 126),Z1772,Z1772⟩,⟨(R u49 Z2531 49),(R Z5753 u96 96),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z175,Z3632,Z7073,Z175⟩,⟨(R u87 Z1194 87),Z4594,Z7829,(R u87 Z1194 87)⟩,⟨Z1950,(R (R Z5245 u90 90) u126 126),Z1950,Z1950⟩,⟨Z2749,(R Z5954 u70 70),Z2749,Z2749⟩⟩,⟨⟨Z455,Z3830,Z7408,Z455⟩,⟨Z1387,(R Z4777 u8 8),Z1387,Z1387⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5382,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u88 Z2884 88),Z6416,(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨Z724,(R Z4084 u96 96),Z7527,Z724⟩,⟨Z1521,(R Z4879 u8 8),Z1521,Z1521⟩,⟨(R u109 Z2316 109),(R (R Z5610 u90 90) u96 96),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u109 Z3143 109),(R Z6722 u70 70),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3491,(R Z6944 u70 70),(R u65 Z26 65)⟩,⟨(R Z1064 u23 23),(R (R Z4464 u90 90) u126 126),Z7753,(R Z1064 u23 23)⟩,⟨(R u107 Z1828 107),Z5023,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u49 Z2588 49),(R (R Z5772 u96 96) u126 126),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R u1 Z195 1),Z3684,Z7162,(R u1 Z195 1)⟩,⟨Z1275,Z4636,Z1275,Z1275⟩,⟨(R Z1994 u70 70),Z5264,(R Z1994 u70 70),(R Z1994 u70 70)⟩,⟨(R Z2785 u126 126),(R Z6042 u70 70),(R Z2785 u126 126),(R Z2785 u126 126)⟩⟩,⟨⟨(R u43 Z531 43),Z3879,Z7438,(R u43 Z531 43)⟩,⟨Z1411,(R Z4802 u8 8),Z1411,Z1411⟩,⟨Z2204,(R (R Z5438 u90 90) u112 112),Z2204,Z2204⟩,⟨Z2963,Z6514,Z2963,Z2963⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4196,Z7584,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1575,Z4922,Z1575,Z1575⟩,⟨(R u45 Z2334 45),(R (R (R Z5645 u90 90) u112 112) u126 126),(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3211,Z6789,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3528,(R Z6983 u70 70),(R u1 Z43 1)⟩,⟨Z1105,(R Z4514 u96 96),Z7776,Z1105⟩,⟨Z1864,(R (R Z5049 u112 112) u126 126),Z1864,Z1864⟩,⟨(R u124 Z2659 124),(R Z5797 u112 112),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R (R Z323 u8 8) u23 23),Z3759,Z7239,(R (R Z323 u8 8) u23 23)⟩,⟨Z1310,(R Z4696 u112 112),Z1310,Z1310⟩,⟨Z2046,(R Z5283 u126 126),Z2046,Z2046⟩,⟨Z2827,Z6136,Z2827,Z2827⟩⟩,⟨⟨Z589,(R (R Z4000 u8 8) u90 90),Z7456,Z589⟩,⟨(R u124 Z1449 124),(R Z4838 u8 8),(R u124 Z1449 124),(R u124 Z1449 124)⟩,⟨(R u107 Z2232 107),(R (R Z5471 u96 96) u126 126),(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨(R u107 Z3037 107),Z6568,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z908,(R Z4236 u112 112),Z7608,Z908⟩,⟨(R u87 Z1615 87),Z4944,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u49 Z2490 49),Z5676,(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3263,Z6842,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3585,(R Z7006 u70 70),(R u65 Z118 65)⟩,⟨(R Z1146 u70 70),(R Z4560 u96 96),Z7795,(R Z1146 u70 70)⟩,⟨Z1885,Z5214,Z1885,Z1885⟩,⟨(R u49 Z2694 49),(R Z5831 u112 112),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3800,Z7264,(R u87 Z343 87)⟩,⟨Z1326,(R Z4742 u8 8),Z1326,Z1326⟩,⟨Z2078,(R Z5308 u126 126),Z2078,Z2078⟩,⟨Z2861,Z6316,Z2861,Z2861⟩⟩,⟨⟨(R u109 (R u78 Z651 78) 109),(R (R Z4042 u8 8) u126 126),Z7480,(R u109 (R u78 Z651 78) 109)⟩,⟨Z1497,(R (R Z4859 u8 8) u96 96),Z1497,Z1497⟩,⟨(R u43 Z2251 43),(R (R Z5501 u112 112) u126 126),(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u124 Z3094 124),Z6654,(R u124 Z3094 124),(R u124 Z3094 124)⟩⟩,⟨⟨Z989,Z4326,Z7696,Z989⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z4980 u90 90),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2515 113),(R (R Z5712 u96 96) u112 112),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3319,Z6870,Z3319,Z3319⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3385,(R Z6916 u70 70),(R u1 Z8 1)⟩,⟨(R u88 Z1027 88),(R (R Z4432 u90 90) u96 96),Z7733,(R u88 Z1027 88)⟩,⟨Z1779,(R Z5007 u112 112),Z1779,Z1779⟩,⟨(R u113 Z2551 113),(R Z5757 u96 96),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z182,Z3639,Z7086,Z182⟩,⟨(R u88 (R u87 Z1231 87) 88),(R Z4604 u112 112),Z7836,(R u88 (R u87 Z1231 87) 88)⟩,⟨Z1962,Z5249,Z1962,Z1962⟩,⟨Z2757,Z5986,Z2757,Z2757⟩⟩,⟨⟨(R Z480 u14 14),Z3845,Z7414,(R Z480 u14 14)⟩,⟨Z1391,(R (R Z4782 u8 8) u126 126),Z1391,Z1391⟩,⟨Z2155,(R Z5388 u126 126),Z2155,Z2155⟩,⟨Z2893,Z6430,Z2893,Z2893⟩⟩,⟨⟨Z767,Z4098,Z7533,Z767⟩,⟨Z1528,(R (R Z4887 u8 8) u126 126),Z1528,Z1528⟩,⟨(R u109 Z2321 109),(R (R (R Z5615 u90 90) u96 96) u126 126),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R u109 Z3151 109),(R Z6730 u70 70),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3498,(R Z6958 u70 70),(R u65 Z30 65)⟩,⟨(R u87 Z1070 87),(R Z4474 u96 96),Z7759,(R u87 Z1070 87)⟩,⟨Z1840,Z5028,Z1840,Z1840⟩,⟨(R u113 Z2605 113),(R Z5778 u96 96),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3708,Z7192,(R u65 Z237 65)⟩,⟨Z1280,(R Z4656 u112 112),Z1280,Z1280⟩,⟨Z2009,(R Z5269 u96 96),Z2009,Z2009⟩,⟨Z2801,(R Z6062 u70 70),Z2801,Z2801⟩⟩,⟨⟨(R u107 Z548 107),Z3883,Z7442,(R u107 Z548 107)⟩,⟨Z1415,(R (R Z4811 u8 8) u126 126),Z1415,Z1415⟩,⟨(R u43 Z2213 43),(R Z5449 u112 112),(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R Z2970 u60 60),Z6530,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z4208,Z7590,(R u113 (R u65 Z872 65) 113)⟩,⟨Z1582,(R Z4927 u96 96),Z1582,Z1582⟩,⟨(R u109 (R u78 Z2362 78) 109),Z5654,(R u109 (R u78 Z2362 78) 109),(R u109 (R u78 Z2362 78) 109)⟩,⟨Z3235,Z6797,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3557,(R Z6992 u70 70),(R u65 Z64 65)⟩,⟨Z1115,Z4526,Z7782,Z1115⟩,⟨Z1870,Z5193,Z1870,Z1870⟩,⟨(R u124 Z2665 124),(R (R Z5809 u112 112) u126 126),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z328,Z3763,Z7246,Z328⟩,⟨Z1314,(R Z4706 u112 112),Z1314,Z1314⟩,⟨Z2050,Z5288,Z2050,Z2050⟩,⟨(R u87 Z2833 87),Z6194,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z605,(R Z4007 u8 8),Z7460,Z605⟩,⟨Z1467,(R Z4842 u8 8),Z1467,Z1467⟩,⟨(R u107 Z2236 107),Z5475,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u107 Z3045 107),Z6594,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z933 u90 90),(R Z4248 u126 126),Z7626,(R Z933 u90 90)⟩,⟨(R Z1621 u96 96),(R Z4953 u90 90),(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2496 49),(R Z5688 u112 112),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3268,Z6849,Z3268,Z3268⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3596,(R Z7021 u70 70),(R u65 Z130 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R Z4568 u96 96),Z7804,(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1889,Z5218,Z1889,Z1889⟩,⟨(R u113 Z2714 113),(R Z5843 u112 112),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R u88 Z385 88),Z3816,Z7281,(R u88 Z385 88)⟩,⟨Z1330,(R (R Z4746 u8 8) u112 112),Z1330,Z1330⟩,⟨Z2085,(R Z5322 u112 112),Z2085,Z2085⟩,⟨(R Z2866 u24 24),Z6334,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4048 u8 8),Z7485,(R u109 Z659 109)⟩,⟨Z1501,(R (R (R Z4863 u8 8) u96 96) u112 112),Z1501,Z1501⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z5587 u90 90),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u124 Z3098 124),Z6672,(R u124 Z3098 124),(R u124 Z3098 124)⟩⟩,⟨⟨Z997,Z4336,Z7702,Z997⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z4984 u90 90),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2519 113),(R Z5720 u112 112),(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨Z3324,Z6875,Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3413,(R Z6936 u70 70),(R u1 Z18 1)⟩,⟨Z1031,(R Z4444 u90 90),Z7737,Z1031⟩,⟨Z1784,(R Z5014 u96 96),Z1784,Z1784⟩,⟨(R u113 Z2555 113),(R Z5762 u96 96),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z186,Z3654,Z7128,Z186⟩,⟨(R u88 Z1239 88),(R Z4616 u126 126),Z7842,(R u88 Z1239 88)⟩,⟨Z1975,(R Z5256 u126 126),Z1975,Z1975⟩,⟨Z2770,Z6006,Z2770,Z2770⟩⟩,⟨⟨(R u78 Z496 78),Z3866,Z7419,(R u78 Z496 78)⟩,⟨Z1397,(R Z4790 u8 8),Z1397,Z1397⟩,⟨Z2178,(R (R Z5410 u112 112) u126 126),Z2178,Z2178⟩,⟨(R u113 Z2928 113),Z6446,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z775 u80 80),Z4108,Z7538,(R Z775 u80 80)⟩,⟨Z1537,(R Z4893 u8 8),Z1537,Z1537⟩,⟨(R u109 Z2325 109),(R (R Z5620 u90 90) u112 112),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3173,Z6760,Z3173,Z3173⟩⟩⟩,⟨⟨⟨Z35,Z3505,(R Z6963 u70 70),Z35⟩,⟨(R u87 Z1083 87),(R Z4494 u112 112),Z7765,(R u87 Z1083 87)⟩,⟨Z1852,Z5032,Z1852,Z1852⟩,⟨Z2628,(R (R Z5784 u96 96) u126 126),Z2628,Z2628⟩⟩,⟨⟨(R (R Z269 u8 8) u14 14),Z3715,Z7196,(R (R Z269 u8 8) u14 14)⟩,⟨Z1299,(R Z4675 u112 112),Z1299,Z1299⟩,⟨Z2021,(R Z5273 u96 96),Z2021,Z2021⟩,⟨(R Z2812 u23 23),(R Z6078 u70 70),(R Z2812 u23 23),(R Z2812 u23 23)⟩⟩,⟨⟨(R u107 Z557 107),(R Z3955 u112 112),Z7446,(R u107 Z557 107)⟩,⟨Z1421,(R (R (R Z4828 u8 8) u90 90) u96 96),Z1421,Z1421⟩,⟨(R u43 Z2223 43),(R Z5459 u112 112),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R (R Z2997 u90 90) u126 126),Z6542,(R (R Z2997 u90 90) u126 126),(R (R Z2997 u90 90) u126 126)⟩⟩,⟨⟨Z894,(R Z4216 u96 96),Z7596,Z894⟩,⟨Z1591,(R Z4932 u112 112),Z1591,Z1591⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z5663 u96 96),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3242,Z6808,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3566,(R Z6998 u70 70),(R u65 Z71 65)⟩,⟨(R u88 Z1123 88),(R Z4536 u112 112),Z7786,(R u88 Z1123 88)⟩,⟨Z1877,(R Z5203 u112 112),Z1877,Z1877⟩,⟨(R u124 Z2671 124),Z5817,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R u87 Z332 87),Z3769,Z7251,(R u87 Z332 87)⟩,⟨Z1318,(R Z4730 u126 126),Z1318,Z1318⟩,⟨Z2055,Z5294,Z2055,Z2055⟩,⟨Z2842,Z6232,Z2842,Z2842⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4012 u8 8) u96 96),Z7466,(R Z613 u80 80)⟩,⟨Z1487,(R (R Z4847 u8 8) u126 126),Z1487,Z1487⟩,⟨(R u107 Z2240 107),Z5481,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 Z3083 124),Z6614,(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R Z958 u23 23),(R Z4274 u96 96),Z7631,(R Z958 u23 23)⟩,⟨(R u16 Z1631 16),Z4957,(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨(R u113 Z2507 113),(R (R Z5700 u112 112) u126 126),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3278,Z6854,Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R Z162 u8 8),Z3609,(R Z7030 u70 70),(R Z162 u8 8)⟩,⟨(R u88 (R u87 Z1182 87) 88),(R Z4575 u96 96),Z7810,(R u88 (R u87 Z1182 87) 88)⟩,⟨(R u109 Z1918 109),(R Z5236 u90 90),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R u113 Z2725 113),(R (R Z5855 u112 112) u126 126),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z401 u70 70) u80 80),Z3821,Z7289,(R (R Z401 u70 70) u80 80)⟩,⟨Z1362,(R Z4768 u8 8),Z1362,Z1362⟩,⟨Z2094,(R Z5353 u96 96),Z2094,Z2094⟩,⟨(R u88 Z2873 88),Z6348,(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u78 Z703 78),Z4064,Z7492,(R u78 Z703 78)⟩,⟨Z1513,(R Z4868 u8 8),Z1513,Z1513⟩,⟨(R u45 Z2300 45),(R Z5594 u90 90),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨(R u124 Z3102 124),Z6694,(R u124 Z3102 124),(R u124 Z3102 124)⟩⟩,⟨⟨Z1004,(R Z4350 u112 112),Z7707,Z1004⟩,⟨Z1753,(R (R Z4989 u90 90) u126 126),Z1753,Z1753⟩,⟨(R u49 Z2523 49),(R Z5727 u112 112),(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3351,Z6883,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3434,(R Z6940 u70 70),(R u65 Z22 65)⟩,⟨Z1035,(R (R Z4450 u90 90) u112 112),Z7744,Z1035⟩,⟨(R u107 Z1815 107),(R (R Z5019 u96 96) u126 126),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2574,(R Z5767 u96 96),Z2574,Z2574⟩⟩,⟨⟨Z190,Z3672,Z7140,Z190⟩,⟨(R (R u88 Z1253 88) u96 96),Z4626,Z7851,(R (R u88 Z1253 88) u96 96)⟩,⟨Z1990,Z5260,Z1990,Z1990⟩,⟨(R Z2781 u126 126),Z6014,(R Z2781 u126 126),(R Z2781 u126 126)⟩⟩,⟨⟨(R Z509 u90 90),Z3875,Z7434,(R Z509 u90 90)⟩,⟨Z1407,(R Z4795 u8 8),Z1407,Z1407⟩,⟨Z2199,(R Z5431 u90 90),Z2199,Z2199⟩,⟨Z2946,Z6498,Z2946,Z2946⟩⟩,⟨⟨(R u16 Z787 16),Z4120,Z7558,(R u16 Z787 16)⟩,⟨(R u78 Z1553 78),(R (R Z4899 u8 8) u126 126),(R u78 Z1553 78),(R u78 Z1553 78)⟩,⟨Z2329,(R (R Z5633 u90 90) u112 112),Z2329,Z2329⟩,⟨Z3181,Z6784,Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3521,(R Z6968 u70 70),(R u1 Z39 1)⟩,⟨Z1101,(R Z4506 u126 126),Z7771,Z1101⟩,⟨Z1859,(R Z5042 u112 112),Z1859,Z1859⟩,⟨Z2651,Z5790,Z2651,Z2651⟩⟩,⟨⟨(R (R Z273 u8 8) u14 14),Z3735,Z7218,(R (R Z273 u8 8) u14 14)⟩,⟨(R Z1305 u90 90),(R Z4688 u126 126),(R Z1305 u90 90),(R Z1305 u90 90)⟩,⟨Z2032,Z5278,Z2032,Z2032⟩,⟨Z2819,(R Z6098 u70 70),Z2819,Z2819⟩⟩,⟨⟨(R u16 Z576 16),(R Z3982 u8 8),Z7452,(R u16 Z576 16)⟩,⟨Z1430,(R (R Z4832 u8 8) u90 90),Z1430,Z1430⟩,⟨(R u107 Z2227 107),(R Z5466 u96 96),(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),Z6560,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨Z904,Z4228,Z7600,Z904⟩,⟨Z1611,(R Z4939 u90 90),Z1611,Z1611⟩,⟨(R u109 (R u107 Z2421 107) 109),(R (R Z5670 u96 96) u126 126),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3258,Z6833,Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3574,(R Z7002 u70 70),(R u1 Z100 1)⟩,⟨(R u88 Z1132 88),Z4552,Z7790,(R u88 Z1132 88)⟩,⟨Z1881,Z5210,Z1881,Z1881⟩,⟨Z2681,(R Z5826 u126 126),Z2681,Z2681⟩⟩,⟨⟨(R u87 Z336 87),Z3794,Z7258,(R u87 Z336 87)⟩,⟨Z1322,(R (R Z4738 u8 8) u90 90),Z1322,Z1322⟩,⟨Z2063,(R Z5301 u126 126),Z2063,Z2063⟩,⟨Z2848,Z6308,Z2848,Z2848⟩⟩,⟨⟨(R Z617 u80 80),(R Z4024 u8 8),Z7475,(R Z617 u80 80)⟩,⟨Z1493,(R Z4853 u8 8),Z1493,Z1493⟩,⟨(R u43 Z2244 43),Z5488,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u124 Z3090 124),Z6634,(R u124 Z3090 124),(R u124 Z3090 124)⟩⟩,⟨⟨(R u87 Z967 87),(R Z4306 u126 126),Z7690,(R u87 Z967 87)⟩,⟨Z1638,(R Z4961 u112 112),Z1638,Z1638⟩,⟨(R u113 Z2511 113),(R Z5708 u96 96),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R u124 Z3295 124),Z6861,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩,⟨⟨⟨(R Z166 u8 8),Z3616,(R Z7035 u70 70),(R Z166 u8 8)⟩,⟨(R u87 Z1190 87),(R Z4586 u96 96),Z7817,(R u87 Z1190 87)⟩,⟨(R u109 Z1931 109),(R Z5240 u90 90),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2736,(R (R Z5864 u112 112) u126 126),Z2736,Z2736⟩⟩,⟨⟨(R u65 Z437 65),Z3826,Z7402,(R u65 Z437 65)⟩,⟨Z1371,(R Z4773 u8 8),Z1371,Z1371⟩,⟨(R Z2099 u112 112),(R (R Z5377 u96 96) u112 112),(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2878,Z6398,Z2878,Z2878⟩⟩,⟨⟨(R (R u78 Z720 78) u80 80),Z4076,Z7517,(R (R u78 Z720 78) u80 80)⟩,⟨Z1517,(R (R Z4874 u8 8) u126 126),Z1517,Z1517⟩,⟨(R u45 Z2312 45),(R (R Z5603 u90 90) u112 112),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u45 Z3108 45),Z6712,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z1018,(R Z4364 u126 126),Z7717,Z1018⟩,⟨Z1768,Z4994,Z1768,Z1768⟩,⟨(R u49 Z2527 49),(R Z5743 u112 112),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3359,(R Z6892 u70 70),Z3359,Z3359⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R Z6908 u70 70),(R u1 Z4 1)⟩,⟨Z1023,(R Z4426 u90 90),Z7728,Z1023⟩,⟨Z1774,Z5001,Z1774,Z1774⟩,⟨(R u49 Z2532 49),(R Z5754 u96 96),(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z176,Z3633,Z7078,Z176⟩,⟨(R u87 Z1200 87),Z4596,Z7832,(R u87 Z1200 87)⟩,⟨Z1955,(R Z5246 u90 90),Z1955,Z1955⟩,⟨Z2750,Z5962,Z2750,Z2750⟩⟩,⟨⟨Z459,Z3831,Z7410,Z459⟩,⟨Z1388,(R Z4778 u8 8),Z1388,Z1388⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5384,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u88 Z2885 88),Z6418,(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨(R u16 Z732 16),Z4088,Z7530,(R u16 Z732 16)⟩,⟨Z1523,(R (R Z4881 u8 8) u126 126),Z1523,Z1523⟩,⟨(R u109 Z2317 109),(R (R Z5611 u90 90) u96 96),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u109 Z3145 109),(R Z6724 u70 70),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3493,(R Z6945 u70 70),(R u65 Z27 65)⟩,⟨(R Z1065 u23 23),(R Z4466 u90 90),Z7755,(R Z1065 u23 23)⟩,⟨(R u107 Z1830 107),(R Z5024 u112 112),(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u113 Z2602 113),(R (R Z5774 u96 96) u112 112),(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3690,Z7169,(R u1 Z200 1)⟩,⟨Z1276,(R Z4644 u126 126),Z1276,Z1276⟩,⟨(R Z1995 u70 70),(R Z5266 u126 126),(R Z1995 u70 70),(R Z1995 u70 70)⟩,⟨(R Z2786 u126 126),(R Z6046 u70 70),(R Z2786 u126 126),(R Z2786 u126 126)⟩⟩,⟨⟨(R u107 Z542 107),Z3880,Z7439,(R u107 Z542 107)⟩,⟨Z1412,(R (R Z4803 u8 8) u96 96),Z1412,Z1412⟩,⟨Z2205,(R (R Z5441 u90 90) u126 126),Z2205,Z2205⟩,⟨Z2964,Z6518,Z2964,Z2964⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z4202 u90 90),Z7586,(R u49 (R u1 Z849 1) 49)⟩,⟨Z1576,(R Z4924 u90 90),Z1576,Z1576⟩,⟨(R u45 Z2335 45),(R (R Z5646 u90 90) u112 112),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3220,Z6790,Z3220,Z3220⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3531,(R Z6988 u70 70),(R u1 Z44 1)⟩,⟨Z1112,(R Z4516 u96 96),Z7777,Z1112⟩,⟨Z1866,(R Z5050 u112 112),Z1866,Z1866⟩,⟨Z2660,Z5798,Z2660,Z2660⟩⟩,⟨⟨(R (R Z324 u8 8) u23 23),Z3760,Z7240,(R (R Z324 u8 8) u23 23)⟩,⟨Z1311,(R (R Z4702 u112 112) u126 126),Z1311,Z1311⟩,⟨Z2047,Z5284,Z2047,Z2047⟩,⟨(R u87 Z2828 87),Z6154,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z593,(R Z4002 u8 8),Z7457,Z593⟩,⟨(R u124 Z1459 124),(R (R Z4839 u8 8) u96 96),(R u124 Z1459 124),(R u124 Z1459 124)⟩,⟨(R u107 Z2233 107),(R Z5472 u96 96),(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u107 Z3041 107),Z6574,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z930 u90 90),Z4238,Z7617,(R Z930 u90 90)⟩,⟨(R u87 Z1616 87),Z4946,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u49 Z2491 49),Z5681,(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3264,Z6844,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3589,(R Z7007 u70 70),(R u65 Z125 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R Z4562 u96 96),Z7796,(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1886,Z5215,Z1886,Z1886⟩,⟨(R u113 Z2708 113),(R Z5833 u126 126),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z344,Z3810,Z7270,Z344⟩,⟨Z1327,(R Z4743 u8 8),Z1327,Z1327⟩,⟨Z2079,(R Z5312 u126 126),Z2079,Z2079⟩,⟨(R Z2862 u24 24),Z6320,(R Z2862 u24 24),(R Z2862 u24 24)⟩⟩,⟨⟨(R u109 (R u78 Z653 78) 109),(R (R Z4043 u8 8) u126 126),Z7482,(R u109 (R u78 Z653 78) 109)⟩,⟨Z1498,(R (R Z4860 u8 8) u96 96),Z1498,Z1498⟩,⟨(R u107 Z2270 107),(R Z5502 u112 112),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u124 Z3095 124),Z6658,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z991,(R Z4330 u96 96),Z7697,Z991⟩,⟨(R u49 (R u1 Z1694 1) 49),(R (R Z4981 u90 90) u96 96),(R u49 (R u1 Z1694 1) 49),(R u49 (R u1 Z1694 1) 49)⟩,⟨(R u113 Z2516 113),(R Z5713 u96 96),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3320,Z6871,Z3320,Z3320⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3388,(R Z6932 u70 70),(R u1 Z9 1)⟩,⟨(R u88 Z1028 88),(R Z4434 u90 90),Z7734,(R u88 Z1028 88)⟩,⟨Z1780,Z5008,Z1780,Z1780⟩,⟨(R u113 Z2552 113),(R (R Z5759 u96 96) u126 126),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z183,Z3641,Z7097,Z183⟩,⟨(R u88 (R u87 Z1233 87) 88),Z4606,Z7838,(R u88 (R u87 Z1233 87) 88)⟩,⟨Z1964,Z5252,Z1964,Z1964⟩,⟨Z2759,Z5990,Z2759,Z2759⟩⟩,⟨⟨(R Z484 u14 14),Z3847,Z7415,(R Z484 u14 14)⟩,⟨Z1392,(R Z4783 u8 8),Z1392,Z1392⟩,⟨Z2175,Z5389,Z2175,Z2175⟩,⟨(R u49 Z2898 49),Z6434,(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨(R Z772 u80 80),Z4100,Z7534,(R Z772 u80 80)⟩,⟨Z1530,(R Z4888 u8 8),Z1530,Z1530⟩,⟨(R u109 Z2322 109),(R (R Z5616 u90 90) u96 96),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R Z3153 u126 126),Z6739,(R Z3153 u126 126),(R Z3153 u126 126)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3500,(R Z6960 u70 70),(R u65 Z31 65)⟩,⟨(R u87 Z1071 87),(R Z4476 u96 96),Z7762,(R u87 Z1071 87)⟩,⟨Z1849,Z5029,Z1849,Z1849⟩,⟨(R u113 Z2613 113),(R (R Z5779 u96 96) u112 112),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3710,Z7193,(R u65 Z239 65)⟩,⟨Z1292,(R Z4668 u126 126),Z1292,Z1292⟩,⟨Z2017,(R Z5270 u96 96),Z2017,Z2017⟩,⟨(R Z2809 u23 23),(R Z6066 u70 70),(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨(R u107 Z551 107),Z3884,Z7443,(R u107 Z551 107)⟩,⟨Z1416,(R Z4812 u8 8),Z1416,Z1416⟩,⟨(R u43 Z2214 43),(R Z5454 u96 96),(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R Z2972 u60 60),Z6532,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z4210,Z7592,(R u113 (R u65 Z875 65) 113)⟩,⟨Z1584,Z4928,Z1584,Z1584⟩,⟨(R u109 (R u78 Z2364 78) 109),(R Z5658 u112 112),(R u109 (R u78 Z2364 78) 109),(R u109 (R u78 Z2364 78) 109)⟩,⟨Z3236,Z6800,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3559,(R Z6994 u70 70),(R u65 Z65 65)⟩,⟨(R Z1117 u24 24),Z4530,Z7783,(R Z1117 u24 24)⟩,⟨Z1873,(R Z5195 u90 90),Z1873,Z1873⟩,⟨Z2666,(R Z5810 u112 112),Z2666,Z2666⟩⟩,⟨⟨(R u87 Z329 87),Z3764,Z7247,(R u87 Z329 87)⟩,⟨Z1315,(R Z4708 u112 112),Z1315,Z1315⟩,⟨Z2051,(R Z5290 u126 126),Z2051,Z2051⟩,⟨Z2834,Z6206,Z2834,Z2834⟩⟩,⟨⟨Z606,(R Z4008 u8 8),Z7462,Z606⟩,⟨Z1468,(R Z4843 u8 8),Z1468,Z1468⟩,⟨(R u107 Z2237 107),(R Z5476 u112 112),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u124 Z3079 124),Z6597,(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R Z934 u90 90),Z4250,Z7627,(R Z934 u90 90)⟩,⟨Z1626,Z4954,Z1626,Z1626⟩,⟨(R u49 Z2499 49),(R Z5693 u112 112),(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3272,Z6850,Z3272,Z3272⟩⟩⟩,⟨⟨⟨Z139,Z3598,(R Z7023 u70 70),Z139⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z4570 u96 96) u112 112),Z7806,(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1890,(R Z5220 u126 126),Z1890,Z1890⟩,⟨(R u113 Z2718 113),(R (R Z5845 u112 112) u126 126),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z386,Z3817,Z7282,Z386⟩,⟨Z1333,(R Z4747 u8 8),Z1333,Z1333⟩,⟨Z2087,(R Z5345 u90 90),Z2087,Z2087⟩,⟨Z2867,Z6342,Z2867,Z2867⟩⟩,⟨⟨(R u109 Z660 109),Z4054,Z7487,(R u109 Z660 109)⟩,⟨Z1503,(R (R Z4864 u8 8) u96 96),Z1503,Z1503⟩,⟨(R u107 Z2277 107),(R (R Z5588 u90 90) u96 96),(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u124 Z3099 124),Z6686,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z998,Z4340,Z7703,Z998⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z4985 u90 90),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2520 113),(R Z5723 u126 126),(R u113 Z2520 113),(R u113 Z2520 113)⟩,⟨Z3326,Z6877,Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3417,(R Z6937 u70 70),(R u65 Z19 65)⟩,⟨(R u88 Z1032 88),(R Z4446 u90 90),Z7738,(R u88 Z1032 88)⟩,⟨(R u43 Z1789 43),(R Z5015 u96 96),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2556 113),(R (R Z5763 u96 96) u112 112),(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z187,Z3656,Z7133,Z187⟩,⟨(R u88 Z1240 88),Z4618,Z7845,(R u88 Z1240 88)⟩,⟨Z1981,Z5257,Z1981,Z1981⟩,⟨Z2772,Z6007,Z2772,Z2772⟩⟩,⟨⟨(R u78 Z498 78),Z3868,Z7420,(R u78 Z498 78)⟩,⟨Z1398,(R Z4791 u8 8),Z1398,Z1398⟩,⟨Z2180,(R Z5411 u112 112),Z2180,Z2180⟩,⟨(R u113 Z2934 113),Z6448,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z776,(R Z4114 u126 126),Z7542,Z776⟩,⟨(R Z1540 u14 14),(R (R Z4894 u8 8) u112 112),(R Z1540 u14 14),(R Z1540 u14 14)⟩,⟨(R u109 Z2326 109),(R (R Z5627 u90 90) u112 112),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3176,Z6763,Z3176,Z3176⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3506,(R Z6965 u70 70),(R u1 Z36 1)⟩,⟨Z1093,(R Z4496 u112 112),Z7767,Z1093⟩,⟨Z1853,(R Z5034 u126 126),Z1853,Z1853⟩,⟨Z2647,(R Z5785 u96 96),Z2647,Z2647⟩⟩,⟨⟨(R Z270 u8 8),Z3716,Z7198,(R Z270 u8 8)⟩,⟨(R Z1301 u90 90),(R Z4676 u112 112),(R Z1301 u90 90),(R Z1301 u90 90)⟩,⟨Z2025,(R (R Z5275 u96 96) u126 126),Z2025,Z2025⟩,⟨(R Z2813 u23 23),(R Z6082 u70 70),(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨(R u107 Z558 107),(R Z3974 u8 8),Z7447,(R u107 Z558 107)⟩,⟨Z1424,(R (R Z4829 u8 8) u90 90),Z1424,Z1424⟩,⟨(R u43 Z2224 43),(R Z5462 u126 126),(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2999,Z6546,Z2999,Z2999⟩⟩,⟨⟨Z898,Z4218,Z7597,Z898⟩,⟨(R Z1594 u23 23),Z4933,(R Z1594 u23 23),(R Z1594 u23 23)⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z5666 u96 96),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3246,Z6809,Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z88,Z3569,(R Z6999 u70 70),Z88⟩,⟨(R u88 Z1125 88),Z4540,Z7787,(R u88 Z1125 88)⟩,⟨Z1878,Z5204,Z1878,Z1878⟩,⟨(R u124 Z2672 124),(R Z5818 u112 112),(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨Z333,Z3773,Z7253,Z333⟩,⟨Z1319,(R Z4732 u126 126),Z1319,Z1319⟩,⟨Z2057,(R Z5296 u126 126),Z2057,Z2057⟩,⟨Z2843,Z6294,Z2843,Z2843⟩⟩,⟨⟨(R Z614 u80 80),(R Z4015 u8 8),Z7467,(R Z614 u80 80)⟩,⟨Z1488,(R Z4848 u8 8),Z1488,Z1488⟩,⟨(R u107 Z2241 107),(R Z5483 u112 112),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u124 Z3085 124),Z6626,(R u124 Z3085 124),(R u124 Z3085 124)⟩⟩,⟨⟨(R Z959 u23 23),Z4284,Z7632,(R Z959 u23 23)⟩,⟨Z1632,Z4958,Z1632,Z1632⟩,⟨(R u113 Z2508 113),(R Z5701 u112 112),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3279,Z6855,Z3279,Z3279⟩⟩⟩,⟨⟨⟨(R Z163 u8 8),Z3613,(R Z7031 u70 70),(R Z163 u8 8)⟩,⟨(R u88 (R u87 Z1183 87) 88),(R Z4576 u96 96),Z7811,(R u88 (R u87 Z1183 87) 88)⟩,⟨(R u109 Z1924 109),(R (R Z5237 u90 90) u96 96),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R u113 Z2726 113),(R Z5856 u112 112),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z406,Z3823,Z7292,Z406⟩,⟨Z1365,(R Z4769 u8 8),Z1365,Z1365⟩,⟨(R Z2096 u112 112),(R Z5358 u112 112),(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨(R u88 Z2875 88),Z6350,(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u78 Z716 78),(R Z4070 u90 90),Z7500,(R u78 Z716 78)⟩,⟨Z1514,(R Z4869 u8 8),Z1514,Z1514⟩,⟨(R u45 Z2301 45),(R (R Z5598 u90 90) u96 96),(R u45 Z2301 45),(R u45 Z2301 45)⟩,⟨(R u124 Z3103 124),Z6698,(R u124 Z3103 124),(R u124 Z3103 124)⟩⟩,⟨⟨Z1005,(R Z4352 u112 112),Z7708,Z1005⟩,⟨Z1754,(R Z4990 u90 90),Z1754,Z1754⟩,⟨(R u49 Z2524 49),(R Z5730 u126 126),(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3352,(R Z6886 u70 70),Z3352,Z3352⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3460,(R Z6941 u70 70),(R u65 Z23 65)⟩,⟨Z1039,(R (R Z4451 u90 90) u112 112),Z7746,Z1039⟩,⟨(R u107 Z1818 107),(R Z5020 u96 96),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨Z2575,(R Z5768 u96 96),Z2575,Z2575⟩⟩,⟨⟨Z191,Z3680,Z7141,Z191⟩,⟨Z1254,Z4628,Z1254,Z1254⟩,⟨(R Z1991 u70 70),Z5261,(R Z1991 u70 70),(R Z1991 u70 70)⟩,⟨(R Z2782 u126 126),Z6026,(R Z2782 u126 126),(R Z2782 u126 126)⟩⟩,⟨⟨Z512,Z3876,Z7435,Z512⟩,⟨Z1408,(R (R Z4797 u8 8) u126 126),Z1408,Z1408⟩,⟨Z2201,(R (R Z5433 u90 90) u96 96),Z2201,Z2201⟩,⟨Z2952,Z6500,Z2952,Z2952⟩⟩,⟨⟨(R u16 Z796 16),Z4190,Z7563,(R u16 Z796 16)⟩,⟨(R (R (R Z1567 u90 90) u96 96) u126 126),(R Z4900 u8 8),(R (R (R Z1567 u90 90) u96 96) u126 126),(R (R (R Z1567 u90 90) u96 96) u126 126)⟩,⟨(R u45 Z2330 45),(R (R Z5638 u90 90) u112 112),(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3182,Z6785,Z3182,Z3182⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3522,(R Z6969 u70 70),(R u1 Z40 1)⟩,⟨Z1102,(R Z4508 u126 126),Z7772,Z1102⟩,⟨Z1861,Z5043,Z1861,Z1861⟩,⟨(R Z2652 u60 60),(R Z5791 u112 112),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨Z300,Z3739,Z7223,Z300⟩,⟨Z1306,Z4690,Z1306,Z1306⟩,⟨Z2041,Z5279,Z2041,Z2041⟩,⟨Z2821,(R Z6100 u70 70),Z2821,Z2821⟩⟩,⟨⟨(R u16 Z577 16),(R Z3983 u8 8),Z7453,(R u16 Z577 16)⟩,⟨(R Z1437 u60 60),(R (R (R Z4833 u8 8) u90 90) u112 112),(R Z1437 u60 60),(R Z1437 u60 60)⟩,⟨(R u107 Z2228 107),(R Z5467 u96 96),(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),Z6562,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z905,Z4230,Z7601,Z905⟩,⟨(R u87 Z1612 87),Z4940,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u16 Z2451 16),(R Z5671 u96 96),(R u16 Z2451 16),(R u16 Z2451 16)⟩,⟨Z3260,Z6834,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3575,(R Z7003 u70 70),(R u65 Z115 65)⟩,⟨(R u88 Z1134 88),(R Z4554 u96 96),Z7791,(R u88 Z1134 88)⟩,⟨Z1882,Z5211,Z1882,Z1882⟩,⟨(R u49 Z2682 49),Z5827,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u87 Z340 87),Z3795,Z7260,(R u87 Z340 87)⟩,⟨Z1323,(R Z4739 u8 8),Z1323,Z1323⟩,⟨Z2066,(R Z5303 u112 112),Z2066,Z2066⟩,⟨Z2851,Z6310,Z2851,Z2851⟩⟩,⟨⟨Z618,(R (R Z4030 u8 8) u112 112),Z7477,Z618⟩,⟨Z1494,(R (R Z4854 u8 8) u112 112),Z1494,Z1494⟩,⟨(R u43 Z2246 43),(R Z5489 u112 112),(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u124 Z3091 124),Z6638,(R u124 Z3091 124),(R u124 Z3091 124)⟩⟩,⟨⟨(R u87 Z979 87),(R Z4308 u126 126),Z7691,(R u87 Z979 87)⟩,⟨(R u16 Z1641 16),(R Z4964 u126 126),(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u113 Z2512 113),(R Z5709 u96 96),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R (R (R Z3314 u96 96) u112 112) u126 126),Z6863,(R (R (R Z3314 u96 96) u112 112) u126 126),(R (R (R Z3314 u96 96) u112 112) u126 126)⟩⟩⟩,⟨⟨⟨(R Z167 u8 8),Z3617,(R Z7036 u70 70),(R Z167 u8 8)⟩,⟨(R u87 Z1191 87),(R Z4588 u96 96),Z7819,(R u87 Z1191 87)⟩,⟨(R u109 Z1936 109),(R Z5241 u90 90),(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2743,(R Z5865 u112 112),Z2743,Z2743⟩⟩,⟨⟨(R u65 Z440 65),Z3827,Z7403,(R u65 Z440 65)⟩,⟨Z1381,(R (R Z4774 u8 8) u96 96),Z1381,Z1381⟩,⟨(R Z2100 u112 112),(R Z5378 u96 96),(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨(R u88 Z2879 88),Z6406,(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R u78 (R Z721 u70 70) 78) u80 80),Z4078,Z7520,(R (R u78 (R Z721 u70 70) 78) u80 80)⟩,⟨Z1518,(R Z4875 u8 8),Z1518,Z1518⟩,⟨(R u109 Z2313 109),(R (R Z5606 u90 90) u126 126),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u45 Z3113 45),(R Z6716 u70 70),(R u45 Z3113 45),(R u45 Z3113 45)⟩⟩,⟨⟨Z1019,Z4366,Z7719,Z1019⟩,⟨Z1769,Z4996,Z1769,Z1769⟩,⟨(R u49 Z2528 49),(R (R Z5745 u112 112) u126 126),(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3372,(R Z6897 u70 70),Z3372,Z3372⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3382,(R Z6910 u70 70),(R u1 Z5 1)⟩,⟨Z1025,(R Z4428 u90 90),Z7729,Z1025⟩,⟨Z1775,(R Z5002 u96 96),Z1775,Z1775⟩,⟨(R u113 Z2549 113),(R Z5755 u96 96),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z178,Z3635,Z7080,Z178⟩,⟨(R u88 (R u87 Z1228 87) 88),Z4600,Z7833,(R u88 (R u87 Z1228 87) 88)⟩,⟨Z1956,Z5247,Z1956,Z1956⟩,⟨Z2754,Z5970,Z2754,Z2754⟩⟩,⟨⟨Z463,Z3842,Z7412,Z463⟩,⟨Z1389,(R (R Z4779 u8 8) u112 112),Z1389,Z1389⟩,⟨(R u109 (R u107 Z2140 107) 109),(R Z5385 u112 112),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u88 Z2886 88),Z6422,(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z750,Z4092,Z7531,Z750⟩,⟨Z1524,(R (R Z4884 u8 8) u112 112),Z1524,Z1524⟩,⟨(R u109 Z2318 109),(R (R (R Z5612 u90 90) u96 96) u112 112),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨(R u109 Z3147 109),(R Z6725 u70 70),(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3495,(R Z6949 u70 70),(R u65 Z28 65)⟩,⟨Z1067,(R Z4468 u90 90),Z7757,Z1067⟩,⟨Z1833,Z5025,Z1833,Z1833⟩,⟨(R u113 Z2603 113),(R Z5775 u96 96),(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3691,Z7189,(R u1 Z206 1)⟩,⟨Z1278,Z4646,Z1278,Z1278⟩,⟨Z1996,Z5267,Z1996,Z1996⟩,⟨Z2787,(R Z6050 u70 70),Z2787,Z2787⟩⟩,⟨⟨(R u107 Z545 107),Z3881,Z7440,(R u107 Z545 107)⟩,⟨Z1413,(R Z4805 u8 8),Z1413,Z1413⟩,⟨Z2206,(R Z5442 u90 90),Z2206,Z2206⟩,⟨Z2965,Z6526,Z2965,Z2965⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z4204 u90 90),Z7587,(R u49 (R u1 Z850 1) 49)⟩,⟨Z1578,Z4925,Z1578,Z1578⟩,⟨(R u45 Z2337 45),(R (R Z5652 u90 90) u126 126),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨Z3232,Z6792,Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3553,(R Z6990 u70 70),(R u1 Z45 1)⟩,⟨Z1113,Z4520,Z7778,Z1113⟩,⟨Z1867,(R Z5052 u126 126),Z1867,Z1867⟩,⟨(R u124 Z2662 124),(R Z5802 u112 112),(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R (R Z325 u8 8) u23 23),Z3761,Z7242,(R (R Z325 u8 8) u23 23)⟩,⟨Z1312,(R (R Z4703 u112 112) u126 126),Z1312,Z1312⟩,⟨Z2048,Z5286,Z2048,Z2048⟩,⟨Z2830,Z6178,Z2830,Z2830⟩⟩,⟨⟨Z594,(R Z4003 u8 8),Z7458,Z594⟩,⟨(R (R Z1460 u90 90) u96 96),(R Z4840 u8 8),(R (R Z1460 u90 90) u96 96),(R (R Z1460 u90 90) u96 96)⟩,⟨(R u107 Z2234 107),Z5473,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u107 Z3042 107),Z6586,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z931 u90 90),Z4240,Z7619,(R Z931 u90 90)⟩,⟨Z1617,(R Z4947 u112 112),Z1617,Z1617⟩,⟨(R u49 Z2492 49),(R Z5682 u112 112),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨Z3266,Z6847,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3591,(R Z7008 u70 70),(R u65 Z127 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z4564 u96 96),Z7799,(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1887,Z5216,Z1887,Z1887⟩,⟨(R u113 Z2712 113),(R Z5837 u126 126),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R u87 Z345 87),Z3811,Z7271,(R u87 Z345 87)⟩,⟨Z1328,(R Z4744 u8 8),Z1328,Z1328⟩,⟨Z2081,(R Z5314 u90 90),Z2081,Z2081⟩,⟨(R Z2864 u24 24),Z6322,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u109 (R u78 Z654 78) 109),(R Z4046 u8 8),Z7483,(R u109 (R u78 Z654 78) 109)⟩,⟨Z1499,(R (R Z4861 u8 8) u96 96),Z1499,Z1499⟩,⟨(R u124 (R u107 Z2271 107) 124),(R Z5504 u126 126),(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨(R u124 Z3096 124),Z6662,(R u124 Z3096 124),(R u124 Z3096 124)⟩⟩,⟨⟨Z992,(R Z4332 u96 96),Z7700,Z992⟩,⟨(R u49 (R u1 Z1697 1) 49),(R Z4982 u90 90),(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u113 Z2517 113),(R (R Z5715 u96 96) u126 126),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3321,Z6872,Z3321,Z3321⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3390,(R Z6933 u70 70),(R u1 Z12 1)⟩,⟨Z1029,(R Z4436 u90 90),Z7735,Z1029⟩,⟨Z1781,(R Z5012 u96 96),Z1781,Z1781⟩,⟨(R u113 Z2553 113),(R Z5760 u96 96),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z184,Z3652,Z7098,Z184⟩,⟨(R u88 (R u87 Z1234 87) 88),Z4608,Z7839,(R u88 (R u87 Z1234 87) 88)⟩,⟨Z1970,(R Z5253 u112 112),Z1970,Z1970⟩,⟨Z2763,Z6002,Z2763,Z2763⟩⟩,⟨⟨(R u78 Z486 78),Z3854,Z7417,(R u78 Z486 78)⟩,⟨Z1394,(R Z4784 u8 8),Z1394,Z1394⟩,⟨Z2176,(R Z5403 u112 112),Z2176,Z2176⟩,⟨(R u49 Z2902 49),Z6438,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4102 u112 112),Z7535,(R Z773 u80 80)⟩,⟨Z1532,(R (R Z4889 u8 8) u112 112),Z1532,Z1532⟩,⟨(R u109 Z2323 109),(R Z5617 u90 90),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3169,Z6742,Z3169,Z3169⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3501,(R Z6961 u70 70),(R u65 Z32 65)⟩,⟨Z1076,Z4488,Z7763,Z1076⟩,⟨Z1850,Z5030,Z1850,Z1850⟩,⟨(R u113 Z2617 113),(R (R (R Z5781 u96 96) u112 112) u126 126),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z244 u70 70),Z3712,Z7194,(R Z244 u70 70)⟩,⟨Z1293,Z4672,Z1293,Z1293⟩,⟨Z2018,(R Z5271 u96 96),Z2018,Z2018⟩,⟨(R Z2810 u23 23),(R Z6068 u70 70),(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨(R u107 Z554 107),Z3885,Z7444,(R u107 Z554 107)⟩,⟨Z1418,(R (R Z4826 u8 8) u90 90),Z1418,Z1418⟩,⟨(R u43 Z2217 43),Z5455,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2975 124),Z6534,(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z4212,Z7593,(R u113 (R u65 Z876 65) 113)⟩,⟨Z1585,Z4929,Z1585,Z1585⟩,⟨(R u45 (R u43 Z2383 43) 45),(R Z5661 u126 126),(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3239,Z6803,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3563,(R Z6996 u70 70),(R u65 Z69 65)⟩,⟨(R Z1121 u24 24),Z4532,Z7784,(R Z1121 u24 24)⟩,⟨Z1875,(R Z5198 u96 96),Z1875,Z1875⟩,⟨(R u124 Z2668 124),Z5813,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z330,Z3765,Z7248,Z330⟩,⟨Z1316,(R Z4714 u126 126),Z1316,Z1316⟩,⟨Z2052,Z5292,Z2052,Z2052⟩,⟨Z2840,Z6214,Z2840,Z2840⟩⟩,⟨⟨Z607,(R (R Z4010 u8 8) u96 96),Z7463,Z607⟩,⟨Z1471,(R (R Z4844 u8 8) u112 112),Z1471,Z1471⟩,⟨(R u107 Z2238 107),Z5477,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 Z3080 124),Z6598,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨Z936,Z4252,Z7628,Z936⟩,⟨(R u16 Z1628 16),Z4955,(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u49 Z2505 49),Z5694,(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3273,Z6851,Z3273,Z3273⟩⟩⟩,⟨⟨⟨Z141,Z3601,(R Z7026 u70 70),Z141⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z4572 u96 96) u112 112),Z7807,(R u88 (R u87 Z1180 87) 88)⟩,⟨(R u45 Z1892 45),Z5221,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R u113 Z2719 113),Z5849,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u88 Z389 88),Z3818,Z7286,(R u88 Z389 88)⟩,⟨Z1360,(R (R Z4749 u8 8) u126 126),Z1360,Z1360⟩,⟨Z2088,(R (R Z5347 u90 90) u112 112),Z2088,Z2088⟩,⟨(R u88 Z2870 88),Z6344,(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨(R u109 Z663 109),Z4056,Z7488,(R u109 Z663 109)⟩,⟨Z1509,(R (R (R Z4866 u8 8) u96 96) u126 126),Z1509,Z1509⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z5590 u90 90),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u124 Z3100 124),Z6688,(R u124 Z3100 124),(R u124 Z3100 124)⟩⟩,⟨⟨Z999,Z4346,Z7704,Z999⟩,⟨Z1731,(R (R Z4986 u90 90) u112 112),Z1731,Z1731⟩,⟨(R u113 Z2521 113),Z5724,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3328,Z6879,Z3328,Z3328⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3432,(R Z6938 u70 70),(R u65 Z20 65)⟩,⟨(R u88 Z1033 88),(R Z4448 u90 90),Z7739,(R u88 Z1033 88)⟩,⟨(R u43 Z1792 43),(R (R Z5016 u96 96) u112 112),(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2557 113),(R Z5764 u96 96),(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z188,Z3665,Z7136,Z188⟩,⟨(R u88 Z1243 88),Z4620,Z7848,(R u88 Z1243 88)⟩,⟨Z1983,(R Z5258 u96 96),Z1983,Z1983⟩,⟨Z2776,Z6008,Z2776,Z2776⟩⟩,⟨⟨Z500,Z3873,Z7421,Z500⟩,⟨Z1400,(R Z4792 u8 8),Z1400,Z1400⟩,⟨Z2196,(R Z5413 u126 126),Z2196,Z2196⟩,⟨(R u113 Z2937 113),Z6494,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u16 Z783 16),(R Z4116 u126 126),Z7544,(R u16 Z783 16)⟩,⟨Z1541,(R (R (R Z4896 u8 8) u112 112) u126 126),Z1541,Z1541⟩,⟨(R u109 Z2327 109),(R Z5628 u90 90),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3179,Z6780,Z3179,Z3179⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3517,(R Z6966 u70 70),(R u1 Z37 1)⟩,⟨Z1095,Z4498,Z7768,Z1095⟩,⟨Z1856,Z5036,Z1856,Z1856⟩,⟨(R Z2649 u60 60),(R (R Z5788 u96 96) u126 126),(R Z2649 u60 60),(R Z2649 u60 60)⟩⟩,⟨⟨(R (R Z271 u8 8) u14 14),Z3719,Z7200,(R (R Z271 u8 8) u14 14)⟩,⟨(R Z1302 u90 90),Z4678,(R Z1302 u90 90),(R Z1302 u90 90)⟩,⟨Z2028,(R Z5276 u96 96),Z2028,Z2028⟩,⟨Z2815,(R Z6086 u70 70),Z2815,Z2815⟩⟩,⟨⟨Z559,(R Z3975 u8 8),Z7449,Z559⟩,⟨Z1425,(R (R Z4830 u8 8) u90 90),Z1425,Z1425⟩,⟨(R u43 Z2225 43),(R Z5464 u96 96),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u43 Z3018 43),Z6550,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z899,Z4220,Z7598,Z899⟩,⟨(R u87 Z1609 87),(R Z4935 u126 126),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R (R Z5667 u96 96) u112 112),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3252,Z6812,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3570,(R Z7000 u70 70),(R u1 Z89 1)⟩,⟨Z1128,(R Z4546 u126 126),Z7788,Z1128⟩,⟨Z1879,(R Z5206 u126 126),Z1879,Z1879⟩,⟨(R u124 Z2674 124),Z5819,(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨(R u87 Z334 87),Z3774,Z7255,(R u87 Z334 87)⟩,⟨Z1320,(R Z4734 u8 8),Z1320,Z1320⟩,⟨Z2060,(R Z5298 u112 112),Z2060,Z2060⟩,⟨Z2845,Z6298,Z2845,Z2845⟩⟩,⟨⟨Z615,(R Z4019 u8 8),Z7473,Z615⟩,⟨Z1489,(R (R Z4849 u8 8) u96 96),Z1489,Z1489⟩,⟨Z2242,Z5484,Z2242,Z2242⟩,⟨(R u124 Z3087 124),Z6628,(R u124 Z3087 124),(R u124 Z3087 124)⟩⟩,⟨⟨Z960,(R Z4294 u112 112),Z7688,Z960⟩,⟨(R u16 Z1635 16),Z4959,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨(R u113 Z2509 113),(R Z5703 u126 126),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3280,Z6857,Z3280,Z3280⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3614,(R Z7032 u70 70),(R Z164 u8 8)⟩,⟨(R u88 (R u87 Z1184 87) 88),(R (R Z4582 u96 96) u126 126),Z7813,(R u88 (R u87 Z1184 87) 88)⟩,⟨(R u109 Z1925 109),(R Z5238 u90 90),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2731,(R Z5858 u126 126),Z2731,Z2731⟩⟩,⟨⟨(R u1 Z414 1),Z3824,Z7398,(R u1 Z414 1)⟩,⟨Z1368,(R (R Z4771 u8 8) u90 90),Z1368,Z1368⟩,⟨(R Z2097 u112 112),(R Z5363 u96 96),(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨(R u88 Z2876 88),Z6378,(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨(R (R u78 (R Z718 u70 70) 78) u80 80),(R Z4072 u90 90),Z7513,(R (R u78 (R Z718 u70 70) 78) u80 80)⟩,⟨Z1515,(R (R Z4871 u8 8) u112 112),Z1515,Z1515⟩,⟨(R u45 Z2309 45),(R Z5599 u90 90),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3104 124),Z6706,(R u124 Z3104 124),(R u124 Z3104 124)⟩⟩,⟨⟨Z1009,Z4356,Z7710,Z1009⟩,⟨Z1755,(R Z4992 u96 96),Z1755,Z1755⟩,⟨(R u49 Z2525 49),(R Z5738 u112 112),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3353,(R Z6888 u70 70),Z3353,Z3353⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3488,(R Z6942 u70 70),(R u65 Z24 65)⟩,⟨Z1042,(R (R Z4452 u90 90) u112 112),Z7747,Z1042⟩,⟨(R u107 Z1819 107),Z5021,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u49 Z2576 49),(R (R Z5769 u96 96) u112 112),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z192,Z3682,Z7142,Z192⟩,⟨Z1255,(R Z4632 u112 112),Z1255,Z1255⟩,⟨(R Z1992 u70 70),Z5262,(R Z1992 u70 70),(R Z1992 u70 70)⟩,⟨Z2783,Z6028,Z2783,Z2783⟩⟩,⟨⟨(R u43 Z519 43),Z3877,Z7436,(R u43 Z519 43)⟩,⟨Z1409,(R Z4798 u8 8),Z1409,Z1409⟩,⟨Z2202,(R Z5435 u90 90),Z2202,Z2202⟩,⟨Z2953,Z6504,Z2953,Z2953⟩⟩,⟨⟨Z830,Z4192,Z7566,Z830⟩,⟨Z1572,(R (R Z4903 u8 8) u126 126),Z1572,Z1572⟩,⟨(R u45 Z2331 45),(R (R Z5641 u90 90) u126 126),(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3183,Z6786,Z3183,Z3183⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3524,(R Z6970 u70 70),(R u1 Z41 1)⟩,⟨Z1103,Z4510,Z7774,Z1103⟩,⟨Z1862,Z5046,Z1862,Z1862⟩,⟨(R Z2653 u60 60),Z5792,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R (R Z321 u8 8) u23 23),Z3756,Z7226,(R (R Z321 u8 8) u23 23)⟩,⟨Z1308,Z4692,Z1308,Z1308⟩,⟨Z2043,(R Z5280 u112 112),Z2043,Z2043⟩,⟨(R u87 Z2822 87),Z6118,(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z579,(R Z3984 u8 8),Z7454,Z579⟩,⟨Z1447,(R (R (R Z4836 u8 8) u90 90) u126 126),Z1447,Z1447⟩,⟨(R u107 Z2229 107),(R (R Z5468 u96 96) u112 112),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),Z6564,(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨Z906,Z4232,Z7602,Z906⟩,⟨(R u87 Z1613 87),(R Z4942 u96 96),(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u16 Z2455 16),Z5672,(R u16 Z2455 16),(R u16 Z2455 16)⟩,⟨Z3261,Z6838,Z3261,Z3261⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3579,(R Z7004 u70 70),(R u65 Z116 65)⟩,⟨(R u88 Z1136 88),(R Z4556 u96 96),Z7792,(R u88 Z1136 88)⟩,⟨Z1883,(R Z5212 u96 96),Z1883,Z1883⟩,⟨(R u49 Z2687 49),(R Z5828 u112 112),(R u49 Z2687 49),(R u49 Z2687 49)⟩⟩,⟨⟨Z341,Z3797,Z7261,Z341⟩,⟨Z1324,(R Z4740 u8 8),Z1324,Z1324⟩,⟨(R Z2072 u8 8),(R (R Z5305 u112 112) u126 126),(R Z2072 u8 8),(R Z2072 u8 8)⟩,⟨Z2852,Z6312,Z2852,Z2852⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4031 u8 8) u112 112),Z7478,(R u45 Z634 45)⟩,⟨Z1495,(R (R Z4857 u8 8) u126 126),Z1495,Z1495⟩,⟨(R u43 Z2247 43),(R Z5494 u112 112),(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u124 Z3092 124),Z6646,(R u124 Z3092 124),(R u124 Z3092 124)⟩⟩,⟨⟨(R u87 Z980 87),Z4322,Z7693,(R u87 Z980 87)⟩,⟨(R u16 Z1644 16),Z4965,(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨(R u113 Z2513 113),(R Z5710 u96 96),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3317,Z6868,Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z172,Z3619,Z7052,Z172⟩,⟨(R u87 Z1192 87),Z4590,Z7822,(R u87 Z1192 87)⟩,⟨Z1939,(R (R Z5242 u90 90) u112 112),Z1939,Z1939⟩,⟨Z2745,(R (R Z5868 u112 112) u126 126),Z2745,Z2745⟩⟩,⟨⟨(R u65 Z446 65),Z3828,Z7405,(R u65 Z446 65)⟩,⟨Z1382,(R Z4775 u8 8),Z1382,Z1382⟩,⟨(R Z2101 u112 112),(R (R Z5380 u96 96) u126 126),(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨(R u88 Z2881 88),Z6410,(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R u78 (R Z722 u70 70) 78),Z4080,Z7521,(R u78 (R Z722 u70 70) 78)⟩,⟨Z1519,(R Z4876 u8 8),Z1519,Z1519⟩,⟨(R u109 Z2314 109),(R (R Z5608 u90 90) u96 96),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u45 Z3115 45),(R Z6718 u70 70),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u88 Z1020 88),Z4368,Z7721,(R u88 Z1020 88)⟩,⟨Z1770,(R Z4997 u112 112),Z1770,Z1770⟩,⟨(R u49 Z2529 49),(R Z5746 u112 112),(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3373,(R Z6902 u70 70),Z3373,Z3373⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3384,(R Z6913 u70 70),(R u1 Z7 1)⟩,⟨(R u88 Z1026 88),(R (R Z4430 u90 90) u96 96),Z7732,(R u88 Z1026 88)⟩,⟨Z1778,Z5003,Z1778,Z1778⟩,⟨(R u113 Z2550 113),(R (R Z5756 u96 96) u112 112),(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z180,Z3637,Z7081,Z180⟩,⟨(R u88 (R u87 Z1230 87) 88),(R Z4602 u112 112),Z7835,(R u88 (R u87 Z1230 87) 88)⟩,⟨Z1959,(R Z5248 u96 96),Z1959,Z1959⟩,⟨Z2756,Z5978,Z2756,Z2756⟩⟩,⟨⟨Z475,Z3843,Z7413,Z475⟩,⟨Z1390,(R Z4780 u8 8),Z1390,Z1390⟩,⟨(R u109 (R u107 Z2141 107) 109),Z5386,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2887,Z6426,Z2887,Z2887⟩⟩,⟨⟨Z761,Z4096,Z7532,Z761⟩,⟨Z1526,(R Z4885 u8 8),Z1526,Z1526⟩,⟨(R u109 Z2320 109),(R (R Z5613 u90 90) u96 96),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R u109 Z3150 109),(R Z6727 u70 70),(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3496,(R Z6950 u70 70),(R u65 Z29 65)⟩,⟨(R Z1068 u23 23),Z4472,Z7758,(R Z1068 u23 23)⟩,⟨Z1837,(R Z5027 u126 126),Z1837,Z1837⟩,⟨(R u113 Z2604 113),(R (R Z5777 u96 96) u126 126),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3707,Z7191,(R u65 Z233 65)⟩,⟨Z1279,Z4652,Z1279,Z1279⟩,⟨Z2006,(R Z5268 u96 96),Z2006,Z2006⟩,⟨Z2795,(R Z6058 u70 70),Z2795,Z2795⟩⟩,⟨⟨(R u107 Z547 107),Z3882,Z7441,(R u107 Z547 107)⟩,⟨Z1414,(R (R Z4808 u8 8) u112 112),Z1414,Z1414⟩,⟨(R u43 Z2212 43),(R Z5444 u96 96),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R Z2968 u60 60),Z6528,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z4206,Z7588,(R u113 (R u65 Z866 65) 113)⟩,⟨Z1579,Z4926,Z1579,Z1579⟩,⟨(R u109 Z2360 109),(R Z5653 u96 96),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3234,Z6795,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3555,(R Z6991 u70 70),(R u65 Z63 65)⟩,⟨Z1114,Z4522,Z7781,Z1114⟩,⟨Z1869,Z5053,Z1869,Z1869⟩,⟨(R u124 Z2663 124),(R Z5807 u112 112),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R Z326 u23 23),Z3762,Z7244,(R Z326 u23 23)⟩,⟨Z1313,(R (R Z4704 u112 112) u126 126),Z1313,Z1313⟩,⟨Z2049,(R Z5287 u112 112),Z2049,Z2049⟩,⟨(R u87 Z2831 87),Z6182,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z599,(R Z4006 u8 8),Z7459,Z599⟩,⟨Z1466,(R Z4841 u8 8),Z1466,Z1466⟩,⟨(R u107 Z2235 107),Z5474,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u107 Z3044 107),Z6588,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z932,(R Z4246 u126 126),Z7622,Z932⟩,⟨(R u87 Z1618 87),Z4948,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u49 Z2495 49),Z5683,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨Z3267,Z6848,Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3593,(R Z7012 u70 70),(R u65 Z128 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z4566 u96 96),Z7803,(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1888,(R Z5217 u112 112),Z1888,Z1888⟩,⟨(R u113 Z2713 113),(R Z5838 u112 112),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3813,Z7277,(R u87 Z346 87)⟩,⟨Z1329,(R Z4745 u8 8),Z1329,Z1329⟩,⟨Z2082,(R Z5317 u96 96),Z2082,Z2082⟩,⟨(R Z2865 u24 24),Z6326,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4047 u8 8),Z7484,(R u109 Z657 109)⟩,⟨Z1500,(R (R Z4862 u8 8) u96 96),Z1500,Z1500⟩,⟨(R u107 Z2272 107),(R Z5508 u126 126),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u124 Z3097 124),Z6670,(R u124 Z3097 124),(R u124 Z3097 124)⟩⟩,⟨⟨Z993,Z4334,Z7701,Z993⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z4983 u90 90),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2518 113),(R Z5716 u96 96),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3322,Z6873,Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3412,(R Z6935 u70 70),(R u1 Z16 1)⟩,⟨Z1030,(R Z4442 u90 90),Z7736,Z1030⟩,⟨Z1782,(R Z5013 u96 96),Z1782,Z1782⟩,⟨(R u113 Z2554 113),(R Z5761 u96 96),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z185,Z3653,Z7126,Z185⟩,⟨(R u88 (R u87 Z1237 87) 88),(R Z4614 u126 126),Z7841,(R u88 (R u87 Z1237 87) 88)⟩,⟨Z1972,Z5254,Z1972,Z1972⟩,⟨Z2764,Z6005,Z2764,Z2764⟩⟩,⟨⟨(R u78 Z492 78),Z3861,Z7418,(R u78 Z492 78)⟩,⟨Z1395,(R (R Z4789 u8 8) u96 96),Z1395,Z1395⟩,⟨Z2177,(R Z5408 u112 112),Z2177,Z2177⟩,⟨(R u113 Z2924 113),Z6442,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4104 u112 112),Z7536,(R Z774 u80 80)⟩,⟨Z1534,(R (R Z4892 u8 8) u126 126),Z1534,Z1534⟩,⟨(R u109 Z2324 109),(R Z5618 u90 90),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3171,Z6758,Z3171,Z3171⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3503,(R Z6962 u70 70),(R u65 Z34 65)⟩,⟨(R u87 Z1082 87),Z4490,Z7764,(R u87 Z1082 87)⟩,⟨Z1851,(R Z5031 u112 112),Z1851,Z1851⟩,⟨Z2626,(R (R Z5782 u96 96) u112 112),Z2626,Z2626⟩⟩,⟨⟨(R (R Z268 u8 8) u14 14),Z3713,Z7195,(R (R Z268 u8 8) u14 14)⟩,⟨Z1296,(R Z4674 u112 112),Z1296,Z1296⟩,⟨Z2020,(R (R Z5272 u96 96) u112 112),Z2020,Z2020⟩,⟨(R Z2811 u23 23),(R Z6074 u70 70),(R Z2811 u23 23),(R Z2811 u23 23)⟩⟩,⟨⟨(R u107 Z556 107),Z3886,Z7445,(R u107 Z556 107)⟩,⟨Z1419,(R (R Z4827 u8 8) u90 90),Z1419,Z1419⟩,⟨(R u43 Z2222 43),Z5456,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2986 124),Z6540,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z883,(R Z4214 u96 96),Z7595,Z883⟩,⟨Z1588,Z4931,Z1588,Z1588⟩,⟨(R u45 (R u43 Z2393 43) 45),Z5662,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3241,Z6805,Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3564,(R Z6997 u70 70),(R u65 Z70 65)⟩,⟨(R u88 Z1122 88),(R Z4534 u112 112),Z7785,(R u88 Z1122 88)⟩,⟨Z1876,Z5202,Z1876,Z1876⟩,⟨(R u124 Z2669 124),(R Z5816 u126 126),(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨Z331,Z3767,Z7249,Z331⟩,⟨Z1317,(R Z4716 u126 126),Z1317,Z1317⟩,⟨Z2054,(R Z5293 u112 112),Z2054,Z2054⟩,⟨Z2841,Z6218,Z2841,Z2841⟩⟩,⟨⟨(R Z612 u80 80),(R (R Z4011 u8 8) u96 96),Z7464,(R Z612 u80 80)⟩,⟨Z1477,(R Z4845 u8 8),Z1477,Z1477⟩,⟨(R u107 Z2239 107),Z5480,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 Z3082 124),Z6600,(R u124 Z3082 124),(R u124 Z3082 124)⟩⟩,⟨⟨(R Z957 u23 23),(R Z4263 u90 90),Z7629,(R Z957 u23 23)⟩,⟨Z1629,(R Z4956 u96 96),Z1629,Z1629⟩,⟨(R u113 Z2506 113),(R Z5698 u112 112),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3274,Z6852,Z3274,Z3274⟩⟩⟩,⟨⟨⟨Z161,Z3608,(R Z7027 u70 70),Z161⟩,⟨(R u88 (R u87 Z1181 87) 88),(R Z4574 u96 96),Z7808,(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1913,(R Z5235 u90 90),Z1913,Z1913⟩,⟨(R u113 Z2720 113),(R Z5853 u112 112),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u88 Z398 88),Z3820,Z7288,(R u88 Z398 88)⟩,⟨Z1361,(R Z4750 u8 8),Z1361,Z1361⟩,⟨Z2091,(R Z5351 u90 90),Z2091,Z2091⟩,⟨Z2871,Z6346,Z2871,Z2871⟩⟩,⟨⟨(R u109 Z664 109),Z4062,Z7491,(R u109 Z664 109)⟩,⟨Z1510,(R (R Z4867 u8 8) u96 96),Z1510,Z1510⟩,⟨(R u45 Z2299 45),(R (R Z5593 u90 90) u112 112),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u124 Z3101 124),Z6690,(R u124 Z3101 124),(R u124 Z3101 124)⟩⟩,⟨⟨Z1003,Z4348,Z7706,Z1003⟩,⟨Z1742,(R Z4987 u90 90),Z1742,Z1742⟩,⟨Z2522,Z5726,Z2522,Z2522⟩,⟨Z3333,Z6880,Z3333,Z3333⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3433,(R Z6939 u70 70),(R u65 Z21 65)⟩,⟨(R u88 Z1034 88),(R (R Z4449 u90 90) u112 112),Z7740,(R u88 Z1034 88)⟩,⟨(R u43 Z1801 43),(R Z5017 u96 96),(R u43 Z1801 43),(R u43 Z1801 43)⟩,⟨(R u113 Z2558 113),(R (R Z5766 u96 96) u126 126),(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z189,Z3671,Z7138,Z189⟩,⟨(R u88 Z1246 88),Z4624,Z7850,(R u88 Z1246 88)⟩,⟨Z1986,Z5259,Z1986,Z1986⟩,⟨Z2779,Z6010,Z2779,Z2779⟩⟩,⟨⟨(R u78 Z503 78),Z3874,Z7422,(R u78 Z503 78)⟩,⟨Z1401,(R (R Z4794 u8 8) u112 112),Z1401,Z1401⟩,⟨Z2198,(R Z5417 u126 126),Z2198,Z2198⟩,⟨Z2942,Z6496,Z2942,Z2942⟩⟩,⟨⟨(R u16 Z784 16),Z4118,Z7552,(R u16 Z784 16)⟩,⟨(R Z1544 u14 14),(R (R Z4897 u8 8) u112 112),(R Z1544 u14 14),(R Z1544 u14 14)⟩,⟨(R u109 Z2328 109),(R (R Z5630 u90 90) u126 126),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3180,Z6782,Z3180,Z3180⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3519,(R Z6967 u70 70),(R u1 Z38 1)⟩,⟨Z1100,Z4500,Z7769,Z1100⟩,⟨Z1858,(R Z5037 u112 112),Z1858,Z1858⟩,⟨(R Z2650 u60 60),Z5789,(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R Z272 u14 14),Z3733,Z7201,(R Z272 u14 14)⟩,⟨(R Z1304 u90 90),Z4680,(R Z1304 u90 90),(R Z1304 u90 90)⟩,⟨Z2029,Z5277,Z2029,Z2029⟩,⟨Z2816,(R Z6094 u70 70),Z2816,Z2816⟩⟩,⟨⟨Z565,(R Z3976 u8 8),Z7451,Z565⟩,⟨Z1427,(R (R Z4831 u8 8) u90 90),Z1427,Z1427⟩,⟨(R u107 Z2226 107),(R Z5465 u96 96),(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u43 Z3019 43),Z6554,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨Z901,Z4224,Z7599,Z901⟩,⟨Z1610,Z4937,Z1610,Z1610⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5668 u96 96),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3255,Z6817,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3572,(R Z7001 u70 70),(R u1 Z91 1)⟩,⟨Z1130,(R Z4548 u126 126),Z7789,Z1130⟩,⟨Z1880,(R Z5209 u90 90),Z1880,Z1880⟩,⟨Z2677,(R Z5823 u112 112),Z2677,Z2677⟩⟩,⟨⟨Z335,Z3793,Z7256,Z335⟩,⟨Z1321,(R Z4736 u8 8),Z1321,Z1321⟩,⟨Z2061,Z5299,Z2061,Z2061⟩,⟨Z2846,Z6306,Z2846,Z2846⟩⟩,⟨⟨(R Z616 u80 80),(R Z4023 u8 8),Z7474,(R Z616 u80 80)⟩,⟨Z1490,(R Z4850 u8 8),Z1490,Z1490⟩,⟨(R u43 Z2243 43),Z5487,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u124 Z3089 124),Z6630,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R Z962 u23 23),(R Z4296 u112 112),Z7689,(R Z962 u23 23)⟩,⟨(R u16 Z1637 16),Z4960,(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨(R u113 Z2510 113),(R Z5707 u126 126),(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨Z3284,Z6859,Z3284,Z3284⟩⟩⟩,⟨⟨⟨Z165,Z3615,(R Z7033 u70 70),Z165⟩,⟨(R u87 Z1187 87),(R (R Z4584 u96 96) u126 126),Z7814,(R u87 Z1187 87)⟩,⟨(R u109 Z1930 109),(R Z5239 u90 90),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2734,(R Z5862 u126 126),Z2734,Z2734⟩⟩,⟨⟨(R u65 Z434 65),Z3825,Z7400,(R u65 Z434 65)⟩,⟨Z1369,(R Z4772 u8 8),Z1369,Z1369⟩,⟨Z2098,(R Z5376 u96 96),Z2098,Z2098⟩,⟨Z2877,Z6386,Z2877,Z2877⟩⟩,⟨⟨(R (R u78 (R Z719 u70 70) 78) u80 80),Z4074,Z7514,(R (R u78 (R Z719 u70 70) 78) u80 80)⟩,⟨Z1516,(R Z4872 u8 8),Z1516,Z1516⟩,⟨(R u45 Z2311 45),(R Z5600 u90 90),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3105,Z6710,Z3105,Z3105⟩⟩,⟨⟨(R u88 Z1016 88),(R Z4362 u126 126),Z7711,(R u88 Z1016 88)⟩,⟨Z1756,Z4993,Z1756,Z1756⟩,⟨(R u49 Z2526 49),(R Z5741 u126 126),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,(R Z6891 u70 70),Z3357,Z3357⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3489,(R Z6943 u70 70),(R u65 Z25 65)⟩,⟨(R Z1063 u23 23),(R Z4456 u90 90),Z7750,(R Z1063 u23 23)⟩,⟨(R u107 Z1827 107),Z5022,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u49 Z2579 49),(R Z5770 u96 96),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z193,Z3683,Z7144,Z193⟩,⟨Z1267,Z4634,Z1267,Z1267⟩,⟨(R Z1993 u70 70),(R Z5263 u112 112),(R Z1993 u70 70),(R Z1993 u70 70)⟩,⟨(R Z2784 u126 126),(R Z6034 u70 70),(R Z2784 u126 126),(R Z2784 u126 126)⟩⟩,⟨⟨(R u43 Z522 43),Z3878,Z7437,(R u43 Z522 43)⟩,⟨Z1410,(R Z4801 u8 8),Z1410,Z1410⟩,⟨Z2203,(R Z5437 u90 90),Z2203,Z2203⟩,⟨Z2956,Z6506,Z2956,Z2956⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4194,Z7578,(R u49 (R u1 Z840 1) 49)⟩,⟨Z1573,Z4921,Z1573,Z1573⟩,⟨(R u45 Z2332 45),(R (R Z5643 u90 90) u112 112),(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3184,Z6787,Z3184,Z3184⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3525,(R Z6982 u70 70),(R u1 Z42 1)⟩,⟨Z1104,Z4512,Z7775,Z1104⟩,⟨Z1863,(R Z5047 u112 112),Z1863,Z1863⟩,⟨(R Z2654 u60 60),(R Z5794 u126 126),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R Z322 u8 8),Z3758,Z7238,(R Z322 u8 8)⟩,⟨Z1309,(R Z4694 u112 112),Z1309,Z1309⟩,⟨Z2044,Z5281,Z2044,Z2044⟩,⟨(R u87 Z2823 87),Z6134,(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨(R u16 Z582 16),(R (R Z3998 u8 8) u90 90),Z7455,(R u16 Z582 16)⟩,⟨(R u124 Z1448 124),(R (R Z4837 u8 8) u90 90),(R u124 Z1448 124),(R u124 Z1448 124)⟩,⟨(R u107 Z2230 107),(R Z5469 u96 96),(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 (R u107 Z3035 107) 124),Z6566,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨Z907,(R Z4234 u112 112),Z7604,Z907⟩,⟨Z1614,Z4943,Z1614,Z1614⟩,⟨Z2456,(R Z5675 u112 112),Z2456,Z2456⟩,⟨Z3262,Z6839,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3581,(R Z7005 u70 70),(R u65 Z117 65)⟩,⟨Z1139,(R Z4558 u96 96),Z7793,Z1139⟩,⟨Z1884,Z5213,Z1884,Z1884⟩,⟨(R u49 Z2688 49),(R (R Z5830 u112 112) u126 126),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z342 87),Z3799,Z7263,(R u87 Z342 87)⟩,⟨Z1325,(R (R Z4741 u8 8) u96 96),Z1325,Z1325⟩,⟨Z2076,(R Z5306 u112 112),Z2076,Z2076⟩,⟨Z2854,Z6314,Z2854,Z2854⟩⟩,⟨⟨(R u109 (R u78 Z648 78) 109),(R (R Z4032 u8 8) u112 112),Z7479,(R u109 (R u78 Z648 78) 109)⟩,⟨Z1496,(R Z4858 u8 8),Z1496,Z1496⟩,⟨(R u43 Z2249 43),(R Z5499 u112 112),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u124 Z3093 124),Z6650,(R u124 Z3093 124),(R u124 Z3093 124)⟩⟩,⟨⟨Z986,Z4324,Z7695,Z986⟩,⟨(R Z1647 u24 24),(R Z4979 u90 90),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨(R u113 Z2514 113),(R Z5711 u96 96),(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨Z3318,Z6869,Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z174,Z3620,Z7071,Z174⟩,⟨(R u87 Z1193 87),Z4592,Z7826,(R u87 Z1193 87)⟩,⟨Z1943,(R Z5243 u90 90),Z1943,Z1943⟩,⟨Z2748,(R Z5871 u126 126),Z2748,Z2748⟩⟩,⟨⟨(R u65 Z449 65),Z3829,Z7407,(R u65 Z449 65)⟩,⟨Z1383,(R Z4776 u8 8),Z1383,Z1383⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5381 u96 96),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u88 Z2882 88),Z6414,(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R u78 (R Z723 u70 70) 78) u80 80),(R Z4082 u96 96),Z7522,(R (R u78 (R Z723 u70 70) 78) u80 80)⟩,⟨Z1520,(R (R Z4878 u8 8) u112 112),Z1520,Z1520⟩,⟨(R u109 Z2315 109),(R (R Z5609 u90 90) u96 96),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u45 Z3121 45),(R Z6721 u70 70),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R u88 Z1021 88),(R Z4422 u90 90),Z7722,(R u88 Z1021 88)⟩,⟨Z1771,Z4998,Z1771,Z1771⟩,⟨(R u49 Z2530 49),(R Z5748 u126 126),(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3375,(R Z6904 u70 70),Z3375,Z3375⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p39267 ok39267)
