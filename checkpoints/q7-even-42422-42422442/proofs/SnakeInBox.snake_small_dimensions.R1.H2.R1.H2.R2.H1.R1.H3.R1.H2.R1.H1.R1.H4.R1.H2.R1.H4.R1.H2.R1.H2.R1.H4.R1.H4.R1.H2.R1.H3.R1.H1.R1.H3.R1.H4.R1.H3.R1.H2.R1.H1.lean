import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1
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
private def s34072 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 17249050817) (lf 1044928579018293290) (lf 57349)) (node (lf 10551960982613777399822) (lf 918841538850160698) (lf 10551960982613777399822) (lf 10551960982613777399822)) (node (lf 8389091381) (lf 1144030865128407124) (lf 8389091381) (lf 8389091381)) (node (lf 7315693605) (lf 855758701360300040) (lf 7315693605) (lf 7315693605))) (node (node (lf 13745036271621) (lf 3162411) (lf 9003083092232709718120) (lf 13745036271621)) (node (lf 1384489) (lf 864791193677381648) (lf 1384489) (lf 1384489)) (node (lf 13490512007) (lf 1135023667215827028) (lf 13490512007) (lf 13490512007)) (node (lf 16846250155) (lf 765699907113009166) (lf 16846250155) (lf 16846250155))) (node (node (lf 1171471) (lf 3440987) (lf 1171471) (lf 1171471)) (node (lf 16040468647) (lf 105564390883356) (lf 16040468647) (lf 16040468647)) (node (lf 100949364644900102929465358) (lf 14161281104) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 132507192107241) (lf 801730904363253796) (lf 132507192107241) (lf 132507192107241))) (node (node (lf 46732801187861) (lf 105564056256536) (lf 46732801187861) (lf 46732801187861)) (node (lf 12148170901) (lf 1144019869072605214) (lf 12148170901) (lf 12148170901)) (node (lf 104576584825608356753915930) (lf 17181597776) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 17248985321) (lf 6494001601647080685604) (lf 17248985321) (lf 17248985321)))) (node (node (node (lf 1204359) (lf 3547567) (lf 1044931877553176624) (lf 1204359)) (node (lf 12953329823) (lf 131954281152579) (lf 12953329823) (lf 12953329823)) (node (lf 12953575583) (lf 954868686199095348) (lf 12953575583) (lf 12953575583)) (node (lf 7047274535) (lf 1153051256106614792) (lf 7047274535) (lf 7047274535))) (node (node (lf 92919001391241) (lf 3359031) (lf 92919001391241) (lf 92919001391241)) (node (lf 15637749927) (lf 105563317043224) (lf 15637749927) (lf 15637749927)) (node (lf 128106595147913) (lf 1044951121154342920) (lf 128106595147913) (lf 128106595147913)) (node (lf 139104396091621) (lf 1044913185855504398) (lf 139104396091621) (lf 139104396091621))) (node (node (lf 13892706439) (lf 3195245) (lf 13892706439) (lf 13892706439)) (node (lf 1071953479747289230) (lf 1135006070465789980) (lf 1071953479747289230) (lf 1071953479747289230)) (node (lf 62127843418129) (lf 950363986120392742) (lf 62127843418129) (lf 62127843418129)) (node (lf 8255348851) (lf 792727003643379754) (lf 8255348851) (lf 8255348851))) (node (node (lf 1237015) (lf 12885450780) (lf 1237015) (lf 1237015)) (node (lf 12819292339) (lf 6863008542915004121128) (lf 12819292339) (lf 12819292339)) (node (lf 8389369933) (lf 630578719991365640) (lf 8389369933) (lf 8389369933)) (node (lf 17114816699) (lf 7010564478907416199204) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 2483200005) (lf 3227925) (lf 8707908135768241799218) (lf 2483200005)) (node (lf 10773132748219717271556) (lf 1080980471888609364) (lf 10773132748219717271556) (lf 10773132748219717271556)) (node (lf 12953460897) (lf 1080969475899916342) (lf 12953460897) (lf 12953460897)) (node (lf 108807456308923179341512744) (lf 855771899526365196) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 5033287691) (lf 3293509) (lf 5033287691) (lf 5033287691)) (node (lf 10994736881380117200906) (lf 927836091439497240) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 15772246155) (lf 1098994316951322636) (lf 15772246155) (lf 15772246155)) (node (lf 69826572574823) (lf 1098966279941685268) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 10035389090457605750792) (lf 3277173) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 1466419) (lf 139650862661660) (lf 1466419) (lf 1466419)) (node (lf 990909030104334484) (lf 1098994318964588586) (lf 990909030104334484) (lf 990909030104334484)) (node (lf 13724936101521842143284) (lf 855781796473192498) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 10330573011789929414664) (lf 918841536971112478) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12953510057) (lf 837768498280611892) (lf 12953510057) (lf 12953510057)) (node (lf 2097312) (lf 1044923083607834632) (lf 2097312) (lf 2097312)) (node (lf 1153060609204256988) (lf 1153049058962374692) (lf 1153060609204256988) (lf 1153060609204256988)))) (node (node (node (lf 2617319431) (lf 3440927) (lf 8781713136357328388164) (lf 2617319431)) (node (lf 8412526037914533249156) (lf 774711504548462608) (lf 8412526037914533249156) (lf 8412526037914533249156)) (node (lf 125907840344261) (lf 9372080998813587701818) (lf 125907840344261) (lf 125907840344261)) (node (lf 16175145161) (lf 8707655913298387664908) (lf 16175145161) (lf 16175145161))) (node (node (lf 9887797112474236461066) (lf 3408207) (lf 9887797112474236461066) (lf 9887797112474236461066)) (node (lf 97318390243469) (lf 1135012669415194648) (lf 97318390243469) (lf 97318390243469)) (node (lf 130306960629957) (lf 950352989795991572) (lf 130306960629957) (lf 130306960629957)) (node (lf 9372026984762366017742) (lf 1153029266679037972) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 792721505079361672) (lf 3506559) (lf 792721505079361672) (lf 792721505079361672)) (node (lf 6863008549520194945170) (lf 918828892587393054) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 1728663) (lf 140751649783858) (lf 1728663) (lf 1728663)) (node (lf 8523800631) (lf 1062957274937262148) (lf 8523800631) (lf 8523800631))) (node (node (lf 1946378259) (lf 131952938975299) (lf 1946378259) (lf 1946378259)) (node (lf 4228341803) (lf 954865387127341114) (lf 4228341803) (lf 4228341803)) (node (lf 1990887) (lf 747672310303211528) (lf 1990887) (lf 1990887)) (node (lf 1153061708850118846) (lf 1062940778772955174) (lf 1153061708850118846) (lf 1153061708850118846))))) (node (node (node (node (lf 90119) (lf 17248952513) (lf 1153055656434892842) (lf 90119)) (node (lf 105014166282395) (lf 1144021520219095098) (lf 105014166282395) (lf 105014166282395)) (node (lf 173731159162932) (lf 864791196093300788) (lf 173731159162932) (lf 173731159162932)) (node (lf 15906709733) (lf 1153029265873731592) (lf 15906709733) (lf 15906709733))) (node (node (lf 40134926016521) (lf 3309867) (lf 1153055660864077932) (lf 40134926016521)) (node (lf 26940786663433) (lf 900825488254631952) (lf 26940786663433) (lf 26940786663433)) (node (lf 1646665) (lf 1144052856703139964) (lf 1646665) (lf 1646665)) (node (lf 68727060930667) (lf 87970460336142) (lf 68727060930667) (lf 68727060930667))) (node (node (lf 9731956875) (lf 3318163) (lf 9731956875) (lf 9731956875)) (node (lf 12819194023) (lf 1134999473395925020) (lf 12819194023) (lf 12819194023)) (node (lf 113813011087502) (lf 950350791846445092) (lf 113813011087502) (lf 113813011087502)) (node (lf 141303419363505) (lf 1071946882005975076) (lf 141303419363505) (lf 141303419363505))) (node (node (lf 99516071190675) (lf 954870333587488792) (lf 99516071190675) (lf 99516071190675)) (node (lf 134702322573461) (lf 105564660367400) (lf 134702322573461) (lf 134702322573461)) (node (lf 1810587) (lf 140753059340392) (lf 1810587) (lf 1810587)) (node (lf 140753999134952) (lf 8781397866791225835556) (lf 140753999134952) (lf 140753999134952)))) (node (node (node (lf 1335435) (lf 3178765) (lf 140749300170800) (lf 1335435)) (node (lf 864779649745617040) (lf 139651064529022) (lf 864779649745617040) (lf 864779649745617040)) (node (lf 105015911309471) (lf 8855337974269622157364) (lf 105015911309471) (lf 105015911309471)) (node (lf 16577798375) (lf 6493893502061884063756) (lf 16577798375) (lf 16577798375))) (node (node (lf 6198790635083801870468) (lf 3522871) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 128104984289445) (lf 1143997876691763224) (lf 128104984289445) (lf 128104984289445)) (node (lf 1044945627757707400) (lf 140751649439752) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 139104127590605) (lf 8781713106670514438158) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 9346855575561) (lf 3342701) (lf 9346855575561) (lf 9346855575561)) (node (lf 1450033) (lf 954863182198259740) (lf 1450033) (lf 1450033)) (node (lf 1728707) (lf 1062965521677123622) (lf 1728707) (lf 1728707)) (node (lf 16443662515) (lf 1044928582776586282) (lf 16443662515) (lf 16443662515))) (node (node (lf 10268893331) (lf 113262784528412) (lf 10268893331) (lf 10268893331)) (node (lf 12819292327) (lf 7379535391378320605224) (lf 12819292327) (lf 12819292327)) (node (lf 1810637) (lf 7010402333927667777544) (lf 1810637) (lf 1810637)) (node (lf 2072701) (lf 8560145024297365651492) (lf 2072701) (lf 2072701)))) (node (node (node (lf 10000343173) (lf 3408153) (lf 8560172060188781084734) (lf 10000343173)) (node (lf 10773348927598900822020) (lf 1135039055815114819) (lf 10773348927598900822020) (lf 10773348927598900822020)) (node (lf 565315) (lf 8855355989767643299894) (lf 565315) (lf 565315)) (node (lf 16175145191) (lf 1062937482385784844) (lf 16175145191) (lf 16175145191))) (node (node (lf 13624254603) (lf 3408201) (lf 13624254603) (lf 13624254603)) (node (lf 15772000427) (lf 864790094702608408) (lf 15772000427) (lf 15772000427)) (node (lf 59928820162629) (lf 950350790370050062) (lf 59928820162629) (lf 59928820162629)) (node (lf 13503521126143666995278) (lf 8560027921910960783380) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 88520417992841) (lf 3187075) (lf 88520417992841) (lf 88520417992841)) (node (lf 92484965266054652776169490) (lf 1135023662652096540) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 729159) (lf 116010288545840) (lf 729159) (lf 729159)) (node (lf 139104664576213) (lf 1062947379332612146) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 88520954929301) (lf 1134996726899245086) (lf 88520954929301) (lf 88520954929301)) (node (lf 1499289) (lf 954862088592457780) (lf 1499289) (lf 1499289)) (node (lf 827459) (lf 140748226887688) (lf 827459) (lf 827459)) (node (lf 14093884496544365527102) (lf 1153052357497307172) (lf 14093884496544365527102) (lf 14093884496544365527102)))) (node (node (node (lf 9597689991) (lf 3178789) (lf 1071984262045827152) (lf 9597689991)) (node (lf 10847144912192706764834) (lf 8855193839290336739344) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 125908377247941) (lf 1135017070146060360) (lf 125908377247941) (lf 125908377247941)) (node (lf 8855486620552901755048) (lf 855760900383555596) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 112709673787531) (lf 3375445) (lf 112709673787531) (lf 112709673787531)) (node (lf 792728653582860428) (lf 94568603435036) (lf 792728653582860428) (lf 792728653582860428)) (node (lf 1062970472097464516) (lf 950367283447365652) (lf 1062970472097464516) (lf 1062970472097464516)) (node (lf 62129856946225) (lf 140747421122580) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 3422724115) (lf 878288798419763216) (lf 3422724115) (lf 3422724115)) (node (lf 8929061901273685835922) (lf 864790095105261598) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 135254024700054) (lf 1071972722542493758) (lf 135254024700054) (lf 135254024700054)) (node (lf 2023607) (lf 130852622024784) (lf 2023607) (lf 2023607))) (node (node (lf 10671579283) (lf 105565197197364) (lf 10671579283) (lf 10671579283)) (node (lf 138001528610995) (lf 112163072344140) (lf 138001528610995) (lf 138001528610995)) (node (lf 1925315) (lf 7231889363602151653384) (lf 1925315) (lf 1925315)) (node (lf 17249067261) (lf 8707908129171172032550) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548883) (lf 3219847) (lf 855780691592855600) (lf 548883)) (node (lf 720663361889681550) (lf 113262583201827) (lf 720663361889681550) (lf 720663361889681550)) (node (lf 34638576148511) (lf 7527109350565335220276) (lf 34638576148511) (lf 34638576148511)) (node (lf 15906676933) (lf 1098953083654373384) (lf 15906676933) (lf 15906676933))) (node (node (lf 92918464454791) (lf 3244337) (lf 92918464454791) (lf 92918464454791)) (node (lf 57727649128485) (lf 1080969473349779472) (lf 57727649128485) (lf 57727649128485)) (node (lf 57729796874249) (lf 950350789967396872) (lf 57729796874249) (lf 57729796874249)) (node (lf 13429734148749317144652) (lf 765690007347609614) (lf 13429734148749317144652) (lf 13429734148749317144652))) (node (node (lf 10671497359) (lf 3228003) (lf 10671497359) (lf 10671497359)) (node (lf 16040583339) (lf 12886310940) (lf 16040583339) (lf 16040583339)) (node (lf 44535523156041) (lf 950367284521107492) (lf 44535523156041) (lf 44535523156041)) (node (lf 141303419314353) (lf 792724804620124198) (lf 141303419314353) (lf 141303419314353))) (node (node (lf 117110136316053) (lf 107212987154460) (lf 117110136316053) (lf 117110136316053)) (node (lf 134702322458773) (lf 1144008874627416104) (lf 134702322458773) (lf 134702322458773)) (node (lf 2056395) (lf 1099009165123027054) (lf 2056395) (lf 2056395)) (node (lf 8523833459) (lf 1153014974101405732) (lf 8523833459) (lf 8523833459)))) (node (node (node (lf 7158066364012550996100) (lf 3293453) (lf 1153049059767681072) (lf 7158066364012550996100)) (node (lf 417827) (lf 954875282128011340) (lf 417827) (lf 417827)) (node (lf 140200551866527) (lf 9298239976024551850036) (lf 140200551866527) (lf 140200551866527)) (node (lf 16040911047) (lf 720657313635139596) (lf 16040911047) (lf 16040911047))) (node (node (lf 7379454317793767399558) (lf 3309885) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 11879653513) (lf 6641584554839210524696) (lf 11879653513) (lf 11879653513)) (node (lf 5302231115) (lf 950352989259120652) (lf 5302231115) (lf 5302231115)) (node (lf 9298240007368016167116) (lf 747685509006147604) (lf 9298240007368016167116) (lf 9298240007368016167116))) (node (node (lf 44531361898505) (lf 3375473) (lf 44531361898505) (lf 44531361898505)) (node (lf 1369155862660448272) (lf 954865381221548060) (lf 1369155862660448272) (lf 1369155862660448272)) (node (lf 64327135043605) (lf 950356289807319082) (lf 64327135043605) (lf 64327135043605)) (node (lf 9224480056519836713138) (lf 855780696961564720) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10671546515) (lf 138546787147804) (lf 10671546515) (lf 10671546515)) (node (lf 16577388711) (lf 918839888374759464) (lf 16577388711) (lf 16577388711)) (node (lf 16980353229) (lf 1153002877594271752) (lf 16980353229) (lf 16980353229)) (node (lf 14020088513050675347548) (lf 1044925280483409956) (lf 14020088513050675347548) (lf 14020088513050675347548)))) (node (node (node (lf 11074117765) (lf 3522841) (lf 1098982770468323390) (lf 11074117765)) (node (lf 125905424130181) (lf 864774701002719248) (lf 125905424130181) (lf 125905424130181)) (node (lf 1663171) (lf 900825491073204282) (lf 1663171) (lf 1663171)) (node (lf 15638257833) (lf 738667310071709708) (lf 15638257833) (lf 15638257833))) (node (node (lf 13624500363) (lf 3244363) (lf 13624500363) (lf 13624500363)) (node (lf 15772115115) (lf 9297978751853001097240) (lf 15772115115) (lf 15772115115)) (node (lf 59928551661581) (lf 950363984509779982) (lf 59928551661581) (lf 59928551661581)) (node (lf 140203907735759) (lf 1153014973027663892) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 97316510998665) (lf 3416479) (lf 97316510998665) (lf 97316510998665)) (node (lf 133602945179827) (lf 6641584558137745408030) (lf 133602945179827) (lf 133602945179827)) (node (lf 974931) (lf 140751649767472) (lf 974931) (lf 974931)) (node (lf 16980549813) (lf 104464342712382) (lf 16980549813) (lf 16980549813))) (node (node (lf 10268893321) (lf 1134999473396146216) (lf 10268893321) (lf 10268893321)) (node (lf 1482921) (lf 837769597792239670) (lf 1482921) (lf 1482921)) (node (lf 876611) (lf 7010501413119470108680) (lf 876611) (lf 876611)) (node (lf 141304358985919) (lf 792724799251415078) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 10134610055) (lf 3309861) (lf 1099008059235991632) (lf 10134610055)) (node (lf 12282306727) (lf 105564660170768) (lf 12282306727) (lf 12282306727)) (node (lf 8412634141899923931268) (lf 1080976073640771660) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960491) (lf 1098955282677628940) (lf 7449960491) (lf 7449960491))) (node (node (lf 112711552868493) (lf 3490133) (lf 112711552868493) (lf 112711552868493)) (node (lf 1062944631225090188) (lf 105563719712796) (lf 1062944631225090188) (lf 1062944631225090188)) (node (lf 8707854107422429315212) (lf 1071972719723921428) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 62129722695761) (lf 8781713109969049321492) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 10403111059) (lf 900827137522073616) (lf 10403111059) (lf 10403111059)) (node (lf 7852171315) (lf 864793393640194078) (lf 7852171315) (lf 7852171315)) (node (lf 761931) (lf 1071972722945146948) (lf 761931) (lf 761931)) (node (lf 17114783927) (lf 1071984265401319528) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550627467) (lf 105565331415094) (lf 12550627467) (lf 12550627467)) (node (lf 138001260109995) (lf 138551351410812) (lf 138001260109995) (lf 138001260109995)) (node (lf 8929278100447367282850) (lf 7231916385199915925512) (lf 8929278100447367282850) (lf 8929278100447367282850)) (node (lf 17249067201) (lf 9003074048749571244070) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1204357) (lf 3293443) (lf 8707746005082144538672) (lf 1204357)) (node (lf 855771350710796430) (lf 116561118781524) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 12953575611) (lf 9371783757939645825076) (lf 12953575611) (lf 12953575611)) (node (lf 15369543845) (lf 9003056017858387312648) (lf 15369543845) (lf 15369543845))) (node (node (lf 92918464454789) (lf 3195187) (lf 92918464454789) (lf 92918464454789)) (node (lf 92919941079177) (lf 756688302966538264) (lf 92919941079177) (lf 92919941079177)) (node (lf 99135754527527676485877768) (lf 950367282642059272) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 132507057873069) (lf 801718804366639118) (lf 132507057873069) (lf 132507057873069))) (node (node (lf 113810124955787) (lf 3211625) (lf 113810124955787) (lf 113810124955787)) (node (lf 16040386703) (lf 138550008840220) (lf 16040386703) (lf 16040386703)) (node (lf 44535523123217) (lf 1071972720797663268) (lf 44535523123217) (lf 44535523123217)) (node (lf 1153054011731837104) (lf 1044926383753330726) (lf 1153054011731837104) (lf 1153054011731837104))) (node (node (lf 954862087250813074) (lf 102265520603164) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437260579116744491030) (lf 7379508369780556333096) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 1810525) (lf 720652915320127496) (lf 1810525) (lf 1810525)) (node (lf 16980599019) (lf 8560081973902582349860) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 4630585349) (lf 3375377) (lf 1153052358302613552) (lf 4630585349)) (node (lf 1466531) (lf 1144026468625399884) (lf 1466531) (lf 1466531)) (node (lf 9371810785588751548574) (lf 900825490804768822) (lf 9371810785588751548574) (lf 9371810785588751548574)) (node (lf 9076870068535266164902) (lf 747685508469276684) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 1812045835) (lf 3178821) (lf 1812045835) (lf 1812045835)) (node (lf 1400875) (lf 837764098891923480) (lf 1400875) (lf 1400875)) (node (lf 15772262603) (lf 116007872626700) (lf 15772262603) (lf 15772262603)) (node (lf 9298226494919463764140) (lf 87970862989332) (lf 9298226494919463764140) (lf 9298226494919463764140))) (node (node (lf 44533509398541) (lf 3482023) (lf 44533509398541) (lf 44533509398541)) (node (lf 11879686289) (lf 113262583201820) (lf 11879686289) (lf 11879686289)) (node (lf 121510330671253) (lf 116009885892650) (lf 121510330671253) (lf 121510330671253)) (node (lf 68727329169461) (lf 1062946279820984368) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12282159239) (lf 878304192522305566) (lf 12282159239) (lf 12282159239)) (node (lf 9076653868811560468630) (lf 1135012670488936488) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 17248788641) (lf 792721504474628104) (lf 17248788641) (lf 17248788641)) (node (lf 1153060609606975724) (lf 140748494864420) (lf 1153060609606975724) (lf 1153060609606975724)))) (node (node (node (lf 13221798021) (lf 3473693) (lf 1071964470836330564) (lf 13221798021)) (node (lf 125906229436549) (lf 954842291477118992) (lf 125906229436549) (lf 125906229436549)) (node (lf 97926681079912863791333380) (lf 1080969476168351802) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789388457) (lf 765688907835981836) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 15944059559941) (lf 3457357) (lf 15944059559941) (lf 15944059559941)) (node (lf 130304007577771) (lf 918839887301017624) (lf 130304007577771) (lf 130304007577771)) (node (lf 100344827939109294114947084) (lf 1098994317085540366) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 16040943823) (lf 1153019371074240532) (lf 16040943823) (lf 16040943823))) (node (node (lf 720655664502898824) (lf 3383707) (lf 720655664502898824) (lf 720655664502898824)) (node (lf 102816619585683) (lf 810742501530304542) (lf 102816619585683) (lf 102816619585683)) (node (lf 974871) (lf 1044951123972915250) (lf 974871) (lf 974871)) (node (lf 139104664461525) (lf 1098982773421408318) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10805780617) (lf 112161730093132) (lf 10805780617) (lf 10805780617)) (node (lf 1384601) (lf 1135007173199233078) (lf 1384601) (lf 1384601)) (node (lf 1990885) (lf 1153011673687425032) (lf 1990885) (lf 1990885)) (node (lf 140204578889919) (lf 1153018272770555942) (lf 140204578889919) (lf 140204578889919)))) (node (node (node (lf 13356032135) (lf 3227943) (lf 140753863868496) (lf 13356032135)) (node (lf 12282290311) (lf 6862999522521609830416) (lf 12282290311) (lf 12282290311)) (node (lf 5302198343) (lf 1080977173152399438) (lf 5302198343) (lf 5302198343)) (node (lf 15906726059) (lf 1153055654421626892) (lf 15906726059) (lf 15906726059))) (node (node (lf 7527046280383705464964) (lf 3473751) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 11879669903) (lf 94569274605596) (lf 11879669903) (lf 11879669903)) (node (lf 61028331806735) (lf 116009886548010) (lf 61028331806735) (lf 61028331806735)) (node (lf 13577312605488510992464) (lf 1153055654958497812) (lf 13577312605488510992464) (lf 13577312605488510992464))) (node (node (lf 1220629) (lf 1144021517400522768) (lf 1220629) (lf 1220629)) (node (lf 7852171301) (lf 927847086958428190) (lf 7852171301) (lf 7852171301)) (node (lf 679963) (lf 127557509644368) (lf 679963) (lf 679963)) (node (lf 2023669) (lf 140753327358060) (lf 2023669) (lf 2023669))) (node (node (lf 10478164980977407000588) (lf 105565598990371) (lf 10478164980977407000588) (lf 10478164980977407000588)) (node (lf 1126004372998013082) (lf 1135019267827138636) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 7047258181) (lf 1153018270757289992) (lf 7047258181) (lf 7047258181)) (node (lf 2105597) (lf 1153025969620500522) (lf 2105597) (lf 2105597)))))) (node (node (node (node (node (lf 90117) (lf 2105585) (lf 1062942977796210730) (lf 90117)) (node (lf 10551960982613777367054) (lf 927848738104918074) (lf 10551960982613777367054) (lf 10551960982613777367054)) (node (lf 8389091357) (lf 1135039059036438640) (lf 8389091357) (lf 8389091357)) (node (lf 7852564549) (lf 8560145008904202862600) (lf 7852564549) (lf 7852564549))) (node (node (lf 40133852209157) (lf 3195179) (lf 1153052362060709992) (lf 40133852209157)) (node (lf 26940786663461) (lf 8855256889685120040976) (lf 26940786663461) (lf 26940786663461)) (node (lf 15503843527) (lf 1144030866470584404) (lf 15503843527) (lf 15503843527)) (node (lf 15772246187) (lf 792721504877281294) (lf 15772246187) (lf 15772246187))) (node (node (lf 43432789811215) (lf 3473755) (lf 43432789811215) (lf 43432789811215)) (node (lf 12819243151) (lf 918826688060915740) (lf 12819243151) (lf 12819243151)) (node (lf 100949364644900102929432590) (lf 127557510103144) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 141303419363565) (lf 855774099891798052) (lf 141303419363565) (lf 141303419363565))) (node (node (lf 83417800140907063963435012) (lf 107215269855256) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 16443154611) (lf 810742502201393192) (lf 16443154611) (lf 16443154611)) (node (lf 1810643) (lf 1062977069569114216) (lf 1810643) (lf 1810643)) (node (lf 2105589) (lf 7010510435711887654948) (lf 2105589) (lf 2105589)))) (node (node (node (lf 1335431) (lf 3178761) (lf 1062946276331094064) (lf 1335431)) (node (lf 10805780625) (lf 131954483134576) (lf 10805780625) (lf 10805780625)) (node (lf 17114341567) (lf 1080969475765698612) (lf 17114341567) (lf 17114341567)) (node (lf 7449927751) (lf 1153055654153191432) (lf 7449927751) (lf 7449927751))) (node (node (lf 110511187435657) (lf 3408183) (lf 110511187435657) (lf 110511187435657)) (node (lf 128104447402121) (lf 927825091356753944) (lf 128104447402121) (lf 128104447402121)) (node (lf 128106595131529) (lf 1062965519663857672) (lf 128106595131529) (lf 128106595131529)) (node (lf 132507057823917) (lf 1071934784022380558) (lf 132507057823917) (lf 132507057823917))) (node (node (lf 13892837519) (lf 3244397) (lf 13892837519) (lf 13892837519)) (node (lf 1071961176731369614) (lf 1144013269854748700) (lf 1071961176731369614) (lf 1071961176731369614)) (node (lf 62127843385361) (lf 950367284655325222) (lf 62127843385361) (lf 62127843385361)) (node (lf 7852679219) (lf 801734202898137130) (lf 7852679219) (lf 7852679219))) (node (node (lf 2080579607) (lf 13087801372) (lf 2080579607) (lf 2080579607)) (node (lf 12282388647) (lf 864791195287994408) (lf 12282388647) (lf 12282388647)) (node (lf 6241755165) (lf 1152998479547695112) (lf 6241755165) (lf 6241755165)) (node (lf 16846315707) (lf 9002812838871671652388) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 4630683653) (lf 3277077) (lf 9003056040948131495986) (lf 4630683653)) (node (lf 10773348927599102173218) (lf 1135023667417153620) (lf 10773348927599102173218) (lf 10773348927599102173218)) (node (lf 17248559281) (lf 1135012671428460598) (lf 17248559281) (lf 17248559281)) (node (lf 13282128667113555558440) (lf 882793497290637324) (lf 13282128667113555558440) (lf 13282128667113555558440))) (node (node (lf 9597722763) (lf 3342661) (lf 9597722763) (lf 9597722763)) (node (lf 10994736881380117200906) (lf 1080958478770372632) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 8634004080183119200394) (lf 140751649472524) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 69826572574799) (lf 140748226986004) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 10035389090457605734408) (lf 3309941) (lf 10035389090457605734408) (lf 10035389090457605734408)) (node (lf 32439284441139) (lf 954875276826345500) (lf 32439284441139) (lf 32439284441139)) (node (lf 1098999269653364884) (lf 140751649718314) (lf 1098999269653364884) (lf 1098999269653364884)) (node (lf 16980549875) (lf 882803394237464626) (lf 16980549875) (lf 16980549875))) (node (node (lf 1261056275853262868) (lf 927848736225869854) (lf 1261056275853262868) (lf 1261056275853262868)) (node (lf 1581239) (lf 105565197271092) (lf 1581239) (lf 1581239)) (node (lf 843877) (lf 1062937482117349384) (lf 843877) (lf 843877)) (node (lf 2089087) (lf 8781713118765142343716) (lf 2089087) (lf 2089087)))) (node (node (node (lf 4764803079) (lf 3473695) (lf 1153051260133146692) (lf 4764803079)) (node (lf 8412526040113556504708) (lf 864783497095872528) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 112713432342661) (lf 918844288031883336) (lf 112713432342661) (lf 112713432342661)) (node (lf 16175145129) (lf 8781442889593360089100) (lf 16175145129) (lf 16175145129))) (node (node (lf 9887797112474035109892) (lf 3457359) (lf 9887797112474035109892) (lf 9887797112474035109892)) (node (lf 130304007577765) (lf 1144019868669952024) (lf 130304007577765) (lf 130304007577765)) (node (lf 121509793800333) (lf 950356288330924052) (lf 121509793800333) (lf 121509793800333)) (node (lf 1974385) (lf 1044916484390387732) (lf 1974385) (lf 1974385))) (node (node (lf 1204243) (lf 3539327) (lf 1204243) (lf 1204243)) (node (lf 8929061901273753084066) (lf 954857689606422558) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 2023623) (lf 104459175329854) (lf 2023623) (lf 2023623)) (node (lf 2023667) (lf 140750643003460) (lf 2023667) (lf 2023667))) (node (node (lf 1946378251) (lf 131954482970736) (lf 1946378251) (lf 1946378251)) (node (lf 3959840811) (lf 1135009372222488634) (lf 3959840811) (lf 3959840811)) (node (lf 1892547) (lf 8560036922513145774088) (lf 1892547) (lf 1892547)) (node (lf 1148555360443678910) (lf 1071947978161913894) (lf 1148555360443678910) (lf 1148555360443678910))))) (node (node (node (node (lf 155655) (lf 3162371) (lf 7010564485504485965872) (lf 155655)) (node (lf 88521357582479) (lf 109964250579016) (lf 88521357582479) (lf 88521357582479)) (node (lf 1423205655862738972) (lf 8855256909476329340980) (lf 1423205655862738972) (lf 1423205655862738972)) (node (lf 15638241477) (lf 1044909887320621064) (lf 15638241477) (lf 15638241477))) (node (node (lf 40134926082057) (lf 3326251) (lf 1153055660998295662) (lf 40134926082057)) (node (lf 57727649128487) (lf 918839886764146704) (lf 57727649128487) (lf 57727649128487)) (node (lf 57729796874309) (lf 9298113888429124780108) (lf 57729796874309) (lf 57729796874309)) (node (lf 62129722662989) (lf 1044923084010487822) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 113809185431691) (lf 3514795) (lf 113809185431691) (lf 113809185431691)) (node (lf 11476983951) (lf 1144006672784883740) (lf 11476983951) (lf 11476983951)) (node (lf 130855776895118) (lf 950352990869733412) (lf 130855776895118) (lf 130855776895118)) (node (lf 141303419347177) (lf 1098968479770247204) (lf 141303419347177) (lf 141303419347177))) (node (node (lf 117110136283283) (lf 1080971123154092056) (lf 117110136283283) (lf 117110136283283)) (node (lf 12148056213) (lf 918828893258481704) (lf 12148056213) (lf 12148056213)) (node (lf 1728715) (lf 1071986467847127148) (lf 1728715) (lf 1728715)) (node (lf 2056315) (lf 1153012775078117412) (lf 2056315) (lf 2056315)))) (node (node (node (lf 1597579) (lf 3195149) (lf 8707908134668730171440) (lf 1597579)) (node (lf 303139) (lf 918844288233209928) (lf 303139) (lf 303139)) (node (lf 140200551866551) (lf 9298059832039456702516) (lf 140200551866551) (lf 140200551866551)) (node (lf 15638257863) (lf 7010402336126691033100) (lf 15638257863) (lf 15638257863))) (node (node (lf 7379382255801213173892) (lf 3178813) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11342749833) (lf 774706007527112728) (lf 11342749833) (lf 11342749833)) (node (lf 127556839325832) (lf 950340894631034892) (lf 127556839325832) (lf 127556839325832)) (node (lf 139104127590573) (lf 1153051256509267982) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 26939175854093) (lf 3211631) (lf 26939175854093) (lf 26939175854093)) (node (lf 62125695639569) (lf 1080963973643681820) (lf 62125695639569) (lf 62125695639569)) (node (lf 1990867) (lf 1071972720931880998) (lf 1990867) (lf 1990867)) (node (lf 16846348531) (lf 1071950180540858410) (lf 16846348531) (lf 16846348531))) (node (node (lf 10671562903) (lf 116559171977244) (lf 10671562903) (lf 10671562903)) (node (lf 12819292311) (lf 9297996775047603634216) (lf 12819292311) (lf 12819292311)) (node (lf 2072797) (lf 639585919246123016) (lf 2072797) (lf 2072797)) (node (lf 8389615733) (lf 9002866882067200196644) (lf 8389615733) (lf 8389615733)))) (node (node (node (lf 11074084997) (lf 3424537) (lf 1044939574134571070) (lf 11074084997)) (node (lf 99517413531813) (lf 1135039060579942512) (lf 99517413531813) (lf 99517413531813)) (node (lf 614467) (lf 8855364996966898057270) (lf 614467) (lf 614467)) (node (lf 132506789404873) (lf 140748226920460) (lf 132506789404873) (lf 132506789404873))) (node (node (lf 10403045515) (lf 3424585) (lf 10403045515) (lf 10403045515)) (node (lf 102815948431499) (lf 9297969744653746339864) (lf 102815948431499) (lf 102815948431499)) (node (lf 44535388872717) (lf 950352989393338382) (lf 44535388872717) (lf 44535388872717)) (node (lf 140203907735787) (lf 9002749779680795328532) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 97316511015049) (lf 3219847) (lf 97316511015049) (lf 97316511015049)) (node (lf 92487031319406406334308386) (lf 1144030862041055260) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 974937) (lf 1044951123838697520) (lf 974937) (lf 974937)) (node (lf 134706483601589) (lf 1071954578587369522) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 84122774184073) (lf 1135014319085289502) (lf 84122774184073) (lf 84122774184073)) (node (lf 12953493657) (lf 1080962878159061044) (lf 12953493657) (lf 12953493657)) (node (lf 876647) (lf 6125057697579801018376) (lf 876647) (lf 876647)) (node (lf 14093884494345342271550) (lf 1153055656032239652) (lf 14093884494345342271550) (lf 14093884494345342271550)))) (node (node (node (lf 10134560903) (lf 3195173) (lf 1099005860212703312) (lf 10134560903)) (node (lf 10847144904496058220550) (lf 810742500590780432) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 117111747289221) (lf 1144024269400817736) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925227) (lf 1153029266142167052) (lf 1925227) (lf 1925227))) (node (node (lf 112711552835723) (lf 3391829) (lf 112711552835723) (lf 112711552835723)) (node (lf 1062946280693907620) (lf 810734797835190300) (lf 1062946280693907620) (lf 1062946280693907620)) (node (lf 990904631520952460) (lf 116008409497620) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913489) (lf 8707908119275567382548) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 10134659219) (lf 94567664214032) (lf 10134659219) (lf 10134659219)) (node (lf 1482805) (lf 9297969747952281223198) (lf 1482805) (lf 1482805)) (node (lf 5973385289) (lf 116011630723140) (lf 5973385289) (lf 5973385289)) (node (lf 17114783987) (lf 134151156957264) (lf 17114783987) (lf 17114783987))) (node (node (lf 10671579275) (lf 107215270084660) (lf 10671579275) (lf 10671579275)) (node (lf 105015911211163) (lf 113262583971918) (lf 105015911211163) (lf 105015911211163)) (node (lf 1925283) (lf 765686708812726280) (lf 1925283) (lf 1925283)) (node (lf 141304359002305) (lf 8781695105466144456742) (lf 141304359002305) (lf 141304359002305))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3227907) (lf 8560145030894435418160) (lf 77978150488493595035746308)) (node (lf 855771900802187414) (lf 113262583898190) (lf 855771900802187414) (lf 855771900802187414)) (node (lf 69823216705591) (lf 7822257255745224917044) (lf 69823216705591) (lf 69823216705591)) (node (lf 15906676901) (lf 140746615816200) (lf 15906676901) (lf 15906676901))) (node (node (lf 110510650499207) (lf 3309873) (lf 110510650499207) (lf 110510650499207)) (node (lf 57727112224777) (lf 1135012668878323728) (lf 57727112224777) (lf 57727112224777)) (node (lf 99135754527527676485877828) (lf 950352988990685192) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 13429788191944845590604) (lf 7010555459613533536270) (lf 13429788191944845590604) (lf 13429788191944845590604))) (node (node (lf 113810124972175) (lf 3309923) (lf 113810124972175) (lf 113810124972175)) (node (lf 16040419471) (lf 112161729380380) (lf 16040419471) (lf 16040419471)) (node (lf 62127843434573) (lf 116009483239460) (lf 62127843434573) (lf 62127843434573)) (node (lf 1153054011731837160) (lf 801732003874881574) (lf 1153054011731837160) (lf 1153054011731837160))) (node (node (lf 117110136283269) (lf 11544059932) (lf 117110136283269) (lf 117110136283269)) (node (lf 1098977826827436180) (lf 6715425583125804515368) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 1663131) (lf 140753461993582) (lf 1663131) (lf 1663131)) (node (lf 8523833403) (lf 7010555471708161441828) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1089541) (lf 3326221) (lf 8781713125362212110384) (lf 1089541)) (node (lf 1351843) (lf 954875284275494988) (lf 1351843) (lf 1351843)) (node (lf 12819292319) (lf 9372080995515052818484) (lf 12819292319) (lf 12819292319)) (node (lf 16040911015) (lf 7231790286609372577804) (lf 16040911015) (lf 16040911015))) (node (node (lf 7379454317793767399556) (lf 3326269) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 15637815465) (lf 6862945483724127797272) (lf 15637815465) (lf 15637815465)) (node (lf 7181279307) (lf 950356287794053132) (lf 7181279307) (lf 7181279307)) (node (lf 9298240007368016167084) (lf 792721505279934484) (lf 9298240007368016167084) (lf 9298240007368016167084))) (node (node (lf 44533509398543) (lf 3408241) (lf 44533509398543) (lf 44533509398543)) (node (lf 167133284016144) (lf 1135009369000722460) (lf 167133284016144) (lf 167133284016144)) (node (lf 102762974726248130400632900) (lf 950357389318963242) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 2007157) (lf 882802294725836848) (lf 2007157) (lf 2007157))) (node (node (lf 12282159251) (lf 138551552344092) (lf 12282159251) (lf 12282159251)) (node (lf 100617327796375) (lf 927847087629516840) (lf 100617327796375) (lf 100617327796375)) (node (lf 778319) (lf 738678308946083848) (lf 778319) (lf 778319)) (node (lf 141304224768237) (lf 1062939679261327396) (lf 141304224768237) (lf 141304224768237)))) (node (node (node (lf 13221601413) (lf 3375389) (lf 1153055657777070142) (lf 13221601413)) (node (lf 99517413499013) (lf 810727101253779472) (lf 99517413499013) (lf 99517413499013)) (node (lf 1613893) (lf 918839889582719034) (lf 1613893) (lf 1613893)) (node (lf 128108608430249) (lf 8707601870102859120652) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 7453250302387237781643) (lf 3375437) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 8633913990596238000266) (lf 864793393237540888) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 100344827939109294114947140) (lf 950367283044712462) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 17114734831) (lf 792714903646765076) (lf 17114734831) (lf 17114734831))) (node (node (lf 97317584773261) (lf 3473789) (lf 97317584773261) (lf 97317584773261)) (node (lf 102816485367955) (lf 6715371534432717832222) (lf 102816485367955) (lf 102816485367955)) (node (lf 679959) (lf 950363986925699122) (lf 679959) (lf 679959)) (node (lf 16443547861) (lf 1044939577892864062) (lf 16443547861) (lf 16443547861))) (node (node (lf 88520954912905) (lf 12886311075) (lf 88520954912905) (lf 88520954912905)) (node (lf 1482905) (lf 105565331488822) (lf 1482905) (lf 1482905)) (node (lf 106994141370981130044981282) (lf 738665111048454152) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 141304358953199) (lf 8560081975002093977638) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 11208351879) (lf 3326245) (lf 140753326932048) (lf 11208351879)) (node (lf 11342766215) (lf 918828891647868944) (lf 11342766215) (lf 11342766215)) (node (lf 8412670170696942895236) (lf 1135019269169315916) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16040960235) (lf 140746884251660) (lf 16040960235) (lf 16040960235))) (node (node (lf 112711552835717) (lf 3539285) (lf 112711552835717) (lf 112711552835717)) (node (lf 1062946280693858444) (lf 954849988058529820) (lf 1062946280693858444) (lf 1062946280693858444)) (node (lf 1062970472097415308) (lf 1098994317488193556) (lf 1062970472097415308) (lf 1062970472097415308)) (node (lf 62129722695729) (lf 9003074038853966594068) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 12013723795) (lf 918841536031588368) (lf 12013723795) (lf 12013723795)) (node (lf 64324987412517) (lf 9297996769550045495326) (lf 64324987412517) (lf 64324987412517)) (node (lf 778315) (lf 1098994320709419076) (lf 778315) (lf 778315)) (node (lf 16577781943) (lf 1099005863165591656) (lf 16577781943) (lf 16577781943))) (node (node (lf 837756402512576650) (lf 927848737836482614) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 855786745484361882) (lf 139650863038590) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 1876069) (lf 792708306576998408) (lf 1876069) (lf 1876069)) (node (lf 17249067249) (lf 1153051258119880742) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1335429) (lf 3318163) (lf 8781532981377116962864) (lf 1335429)) (node (lf 106113677910169) (lf 116561320345684) (lf 106113677910169) (lf 106113677910169)) (node (lf 106115691405471) (lf 900825490670551092) (lf 106115691405471) (lf 106115691405471)) (node (lf 9003074085041038983332) (lf 1153049057083326472) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 110510650499205) (lf 3227955) (lf 110510650499205) (lf 110510650499205)) (node (lf 11879653543) (lf 94568200765464) (lf 11879653543) (lf 11879653543)) (node (lf 99135754527527676485861384) (lf 74772361379848) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 139104127639757) (lf 855761999895183374) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 13892706443) (lf 3228009) (lf 13892706443) (lf 13892706443)) (node (lf 16040583311) (lf 139649520484380) (lf 16040583311) (lf 16040583311)) (node (lf 62127843434513) (lf 140751649669156) (lf 62127843434513) (lf 62127843434513)) (node (lf 1153054011731804336) (lf 1062940782262845478) (lf 1153054011731804336) (lf 1153054011731804336))) (node (node (lf 7822230218758660702340) (lf 107214866432028) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578662) (lf 7822230227550390878248) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6241820749) (lf 6493884492663606050824) (lf 6241820749) (lf 6241820749)) (node (lf 16980598971) (lf 8707655926492527198244) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 1409392645) (lf 3440913) (lf 1153055656837546032) (lf 1409392645)) (node (lf 1351717) (lf 954876383787122766) (lf 1351717) (lf 1351717)) (node (lf 12953575601) (lf 918839889314283574) (lf 12953575601) (lf 12953575601)) (node (lf 1908841) (lf 765699906978791436) (lf 1908841) (lf 1908841))) (node (node (lf 2885787659) (lf 3195205) (lf 2885787659) (lf 2885787659)) (node (lf 1342104577679573002) (lf 105564660236312) (lf 1342104577679573002) (lf 1342104577679573002)) (node (lf 13758980235) (lf 1044951121422778380) (lf 13758980235) (lf 13758980235)) (node (lf 9298240007367613317292) (lf 1044923084413141012) (lf 9298240007367613317292) (lf 9298240007367613317292))) (node (node (lf 44533509398537) (lf 3506545) (lf 44533509398537) (lf 44533509398537)) (node (lf 16174686381) (lf 116561118134300) (lf 16174686381) (lf 16174686381)) (node (lf 134705007206549) (lf 1044951123436044330) (lf 134705007206549) (lf 134705007206549)) (node (lf 13724936101522781798452) (lf 1071953479075741744) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 6715326495144419672198) (lf 105564056305694) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 12282405033) (lf 1144019869743693864) (lf 12282405033) (lf 12282405033)) (node (lf 2097372) (lf 801728703729385480) (lf 2097372) (lf 2097372)) (node (lf 1153060609606975708) (lf 8707908128071660404772) (lf 1153060609606975708) (lf 1153060609606975708)))) (node (node (node (lf 7231862348606289805445) (lf 3522845) (lf 1098986069003206724) (lf 7231862348606289805445)) (node (lf 6641602578041397330052) (lf 1134986279256293392) (lf 6641602578041397330052) (lf 6641602578041397330052)) (node (lf 97926681115941660810297348) (lf 1135012671696896058) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 15638241481) (lf 7010555458514021908492) (lf 15638241481) (lf 15638241481))) (node (node (lf 42333143965709) (lf 3490125) (lf 42333143965709) (lf 42333143965709)) (node (lf 95119232770189) (lf 927847086555775000) (lf 95119232770189) (lf 95119232770189)) (node (lf 100344827939109294114897932) (lf 116009215361044) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 17114718439) (lf 855765298430066708) (lf 17114718439) (lf 17114718439))) (node (node (lf 792713258540826760) (lf 3408255) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 133603213631667) (lf 819749700785061918) (lf 133603213631667) (lf 133603213631667)) (node (lf 103367511432038938879508502) (lf 1062965522482430002) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 139104664330421) (lf 140750240350270) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 720660063086346376) (lf 112161729380419) (lf 720660063086346376) (lf 720660063086346376)) (node (lf 864791196094234776) (lf 105565599924282) (lf 864791196094234776) (lf 864791196094234776)) (node (lf 1876163) (lf 6272640657369000624136) (lf 1876163) (lf 1876163)) (node (lf 1153061709118619886) (lf 8560145025396877279270) (lf 1153061709118619886) (lf 1153061709118619886)))) (node (node (node (lf 7305658333200028598407) (lf 3260711) (lf 8781713156148537688168) (lf 7305658333200028598407)) (node (lf 15503646887) (lf 864790094165737488) (lf 15503646887) (lf 15503646887)) (node (lf 98531217785703672605851654) (lf 1135020368680943694) (lf 98531217785703672605851654) (lf 98531217785703672605851654)) (node (lf 16846282987) (lf 666610815545278478) (lf 16846282987) (lf 16846282987))) (node (node (lf 918828891648401546) (lf 3490135) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 16040468651) (lf 810740295393411100) (lf 16040468651) (lf 16040468651)) (node (lf 61028197523471) (lf 116010289201200) (lf 61028197523471) (lf 61028197523471)) (node (lf 13577312605488510795824) (lf 747687708834709540) (lf 13577312605488510795824) (lf 13577312605488510795824))) (node (node (lf 29139004497941) (lf 107212584484888) (lf 29139004497941) (lf 29139004497941)) (node (lf 7852171285) (lf 954868684722700318) (lf 7852171285) (lf 7852171285)) (node (lf 1007691) (lf 127550328922192) (lf 1007691) (lf 1007691)) (node (lf 17249001705) (lf 140753461575790) (lf 17249001705) (lf 17249001705))) (node (node (lf 1302559) (lf 105565599850554) (lf 1302559) (lf 1302559)) (node (lf 1126002723126591642) (lf 1144026467081896012) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 7047258149) (lf 801715505831755784) (lf 7047258149) (lf 7047258149)) (node (lf 17249050817) (lf 882798990822244394) (lf 17249050817) (lf 17249050817)))))) (node (node (node (node (node (lf 155653) (lf 17248952513) (lf 1071950177185169450) (lf 155653)) (node (lf 88521357615255) (lf 1080971125435793466) (lf 88521357615255) (lf 88521357615255)) (node (lf 8389042205) (lf 1144052855360962684) (lf 8389042205) (lf 8389042205)) (node (lf 7852564517) (lf 882780299124572168) (lf 7852564517) (lf 7852564517))) (node (node (lf 22541666230281) (lf 3244331) (lf 9003083094431732973676) (lf 22541666230281)) (node (lf 22542605918217) (lf 864793392700669968) (lf 22542605918217) (lf 22542605918217)) (node (lf 13893165191) (lf 1135039060378615920) (lf 13893165191) (lf 13893165191)) (node (lf 9224444023324234301610) (lf 801728704132038670) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 9961376916589078724614) (lf 3490139) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 16040583345) (lf 954855485616750620) (lf 16040583345) (lf 16040583345)) (node (lf 100949364644899552838074382) (lf 129756533358700) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 132507192107185) (lf 90170691551268) (lf 132507192107185) (lf 132507192107185))) (node (node (lf 83418980840616371454885892) (lf 918841536568459288) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 99517816152213) (lf 819749701456150568) (lf 99517816152213) (lf 99517816152213)) (node (lf 1810635) (lf 1071984268823871592) (lf 1810635) (lf 1810635)) (node (lf 2007273) (lf 747687703466000420) (lf 2007273) (lf 2007273)))) (node (node (node (lf 1597575) (lf 3260681) (lf 1071953475720052784) (lf 1597575)) (node (lf 12953329817) (lf 138551351337084) (lf 12953329817) (lf 12953329817)) (node (lf 140200686117023) (lf 1135012671294242868) (lf 140200686117023) (lf 140200686117023)) (node (lf 7449927719) (lf 720654015100207116) (lf 7449927719) (lf 7449927719))) (node (node (lf 110512261177481) (lf 3424567) (lf 110512261177481) (lf 110512261177481)) (node (lf 11879653541) (lf 954846689523630104) (lf 11879653541) (lf 11879653541)) (node (lf 127556839325892) (lf 1071972718918615048) (lf 127556839325892) (lf 127556839325892)) (node (lf 139104396091565) (lf 1098956382189256718) (lf 139104396091565) (lf 139104396091565))) (node (node (lf 7600770206283894702214) (lf 3260781) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 1071961176731336846) (lf 837769590141796380) (lf 1071961176731336846) (lf 1071961176731336846)) (node (lf 696403) (lf 116009617457190) (lf 696403) (lf 696403)) (node (lf 16577896691) (lf 855777398426681386) (lf 16577896691) (lf 16577896691))) (node (node (lf 3691192343) (lf 109964249595932) (lf 3691192343) (lf 3691192343)) (node (lf 12282388631) (lf 9371765736944066543656) (lf 12282388631) (lf 12282388631)) (node (lf 8389369885) (lf 720654014831771656) (lf 8389369885) (lf 8389369885)) (node (lf 16846250171) (lf 1153019372147982372) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630814725) (lf 3293461) (lf 1153051258925187122) (lf 4630814725)) (node (lf 10773348921001831055364) (lf 1144030866671910996) (lf 10773348921001831055364) (lf 10773348921001831055364)) (node (lf 17248559265) (lf 1144019870683217974) (lf 17248559265) (lf 17248559265)) (node (lf 13282160193960348811304) (lf 87970326118412) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 10403029131) (lf 3293511) (lf 10403029131) (lf 10403029131)) (node (lf 12550774955) (lf 1135001674298916888) (lf 12550774955) (lf 12550774955)) (node (lf 1679437) (lf 950340894765252622) (lf 1679437) (lf 1679437)) (node (lf 69826438324303) (lf 6567779561946705330196) (lf 69826438324303) (lf 69826438324303))) (node (node (lf 79724190736521) (lf 3252619) (lf 79724190736521) (lf 79724190736521)) (node (lf 63225610018867) (lf 1135019264605519900) (lf 63225610018867) (lf 63225610018867)) (node (lf 1098995421161226388) (lf 950357389721616432) (lf 1098995421161226388) (lf 1098995421161226388)) (node (lf 16443662549) (lf 97867272945714) (lf 16443662549) (lf 16443662549))) (node (node (lf 1261056275853262856) (lf 954870333990141982) (lf 1261056275853262856) (lf 1261056275853262856)) (node (lf 12282306713) (lf 900818893063913524) (lf 12282306713) (lf 12282306713)) (node (lf 876645) (lf 1071944681372106760) (lf 876645) (lf 876645)) (node (lf 14093884496544902529118) (lf 9003074047650059616292) (lf 14093884496544902529118) (lf 14093884496544902529118)))) (node (node (node (lf 2617368583) (lf 3490079) (lf 1153052359644790852) (lf 2617368583)) (node (lf 1368103) (lf 7527028265980833103888) (lf 1368103) (lf 1368103)) (node (lf 125908377215173) (lf 927851487286640712) (lf 125908377215173) (lf 125908377215173)) (node (lf 132506789159081) (lf 9002803818478277361676) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 9887797112474236461060) (lf 3490127) (lf 9887797112474236461060) (lf 9887797112474236461060)) (node (lf 130304007577741) (lf 8855355973274968883224) (lf 130304007577741) (lf 130304007577741)) (node (lf 130305886822541) (lf 950357387842568212) (lf 130305886822541) (lf 130305886822541)) (node (lf 62129856946281) (lf 1062930883168305172) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 1543675923) (lf 79169333723152) (lf 1543675923) (lf 1543675923)) (node (lf 8929043885775664726162) (lf 1135001674701570078) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 1630359) (lf 116011228069950) (lf 1630359) (lf 1630359)) (node (lf 2089207) (lf 127554087092304) (lf 2089207) (lf 2089207))) (node (node (lf 3959660571) (lf 138551552737404) (lf 3959660571) (lf 3959660571)) (node (lf 105015911276715) (lf 1144016571477246010) (lf 105015911276715) (lf 105015911276715)) (node (lf 1892515) (lf 8781397851398063046664) (lf 1892515) (lf 1892515)) (node (lf 17249067261) (lf 1098969576328790054) (lf 17249067261) (lf 17249067261))))) (node (node (node (node (lf 548871) (lf 3187075) (lf 801737496064311344) (lf 548871)) (node (lf 105014166282391) (lf 112163072270412) (lf 105014166282391) (lf 105014166282391)) (node (lf 173731159113756) (lf 9297978767246163886132) (lf 173731159113756) (lf 173731159113756)) (node (lf 15638241445) (lf 1062924286098538504) (lf 15638241445) (lf 15638241445))) (node (node (lf 79790579942186610048679940) (lf 3178801) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 57727112241161) (lf 927847086018904080) (lf 57727112241161) (lf 57727112241161)) (node (lf 44535120437257) (lf 950340894362599432) (lf 44535120437257) (lf 44535120437257)) (node (lf 68727060930637) (lf 738668409583337486) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 9731956871) (lf 3162467) (lf 9731956871) (lf 9731956871)) (node (lf 16040419495) (lf 98967589650460) (lf 16040419495) (lf 16040419495)) (node (lf 130855776862350) (lf 950357388916310052) (lf 130855776862350) (lf 130855776862350)) (node (lf 132507057856689) (lf 140748495519780) (lf 132507057856689) (lf 132507057856689))) (node (node (lf 99516071190661) (lf 1135014318682636312) (lf 99516071190661) (lf 99516071190661)) (node (lf 16443154597) (lf 954857690277511208) (lf 16443154597) (lf 16443154597)) (node (lf 2056403) (lf 1099008065611399276) (lf 2056403) (lf 2056403)) (node (lf 8523849851) (lf 765702101975515172) (lf 8523849851) (lf 8523849851)))) (node (node (node (lf 1335443) (lf 3244301) (lf 8781695110963702595632) (lf 1335443)) (node (lf 319523) (lf 1135017070347386952) (lf 319523) (lf 319523)) (node (lf 12819325087) (lf 7822338320538517733428) (lf 12819325087) (lf 12819325087)) (node (lf 15638257831) (lf 639588118269378572) (lf 15638257831) (lf 15638257831))) (node (node (lf 7379454313395251101828) (lf 3244349) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 15637749925) (lf 864778000074522648) (lf 15637749925) (lf 15637749925)) (node (lf 127556839309448) (lf 116009215295500) (lf 127556839309448) (lf 127556839309448)) (node (lf 130307497500845) (lf 1153052356020912142) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 44531361898509) (lf 3285391) (lf 44531361898509) (lf 44531361898509)) (node (lf 167129056083984) (lf 1135007169977434140) (lf 167129056083984) (lf 167129056083984)) (node (lf 1728659) (lf 1098994318696153126) (lf 1728659) (lf 1728659)) (node (lf 16577880243) (lf 140748898172970) (lf 16577880243) (lf 16577880243))) (node (node (lf 10268893319) (lf 116561319460892) (lf 10268893319) (lf 10268893319)) (node (lf 16577454263) (lf 9371783751342576058408) (lf 16577454263) (lf 16577454263)) (node (lf 14832804045) (lf 720657313366704136) (lf 14832804045) (lf 14832804045)) (node (lf 8389615725) (lf 882795692287361060) (lf 8389615725) (lf 8389615725)))) (node (node (node (lf 13221568645) (lf 3473689) (lf 1062953972912488510) (lf 13221568645)) (node (lf 95119098552453) (lf 1144046259834699888) (lf 95119098552453) (lf 95119098552453)) (node (lf 1614019) (lf 8855392018564662329398) (lf 1614019) (lf 1614019)) (node (lf 132506789404841) (lf 6493992581253686394892) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 11476787339) (lf 3490121) (lf 11476787339) (lf 11476787339)) (node (lf 129205167038635) (lf 864791194214252568) (lf 129205167038635) (lf 129205167038635)) (node (lf 59928820162573) (lf 950356287928270862) (lf 59928820162573) (lf 59928820162573)) (node (lf 16175194347) (lf 1153011674492731412) (lf 16175194347) (lf 16175194347))) (node (node (lf 97317584773263) (lf 3375485) (lf 97317584773263) (lf 97317584773263)) (node (lf 92487031319405306755432466) (lf 1144052852273938460) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 729111) (lf 1062965522348212272) (lf 729111) (lf 729111)) (node (lf 16980549861) (lf 1098976176351641650) (lf 16980549861) (lf 16980549861))) (node (node (lf 10268893333) (lf 1144021518340046878) (lf 10268893333) (lf 10268893333)) (node (lf 1581237) (lf 1135006073687605300) (lf 1581237) (lf 1581237)) (node (lf 942183) (lf 6272631650169745866760) (lf 942183) (lf 942183)) (node (lf 115457101795695841518534718) (lf 8560054953404329705510) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 11208302727) (lf 3227941) (lf 140753058463824) (lf 11208302727)) (node (lf 88859811120682653817520134) (lf 819749699845537808) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 8412670172896167502018) (lf 927853686309896268) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449976939) (lf 1044912086343876620) (lf 7449976939) (lf 7449976939))) (node (node (lf 95117487743109) (lf 3424597) (lf 95117487743109) (lf 95117487743109)) (node (lf 8707655931444491223180) (lf 819741997224149020) (lf 8707655931444491223180) (lf 8707655931444491223180)) (node (lf 1062962225558880396) (lf 1044951121959649300) (lf 1062962225558880396) (lf 1062962225558880396)) (node (lf 62129856913457) (lf 9003056024455457079316) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 10403094675) (lf 105564056190992) (lf 10403094675) (lf 10403094675)) (node (lf 3557187621) (lf 864791194616905758) (lf 3557187621) (lf 3557187621)) (node (lf 5973385241) (lf 1044951125180874820) (lf 5973385241) (lf 5973385241)) (node (lf 16577880247) (lf 17181179984) (lf 16577880247) (lf 16577880247))) (node (node (lf 12550660251) (lf 927848737702264884) (lf 12550660251) (lf 12550660251)) (node (lf 138001528610987) (lf 116561118855252) (lf 138001528610987) (lf 138001528610987)) (node (lf 1990851) (lf 8560054936911655288840) (lf 1990851) (lf 1990851)) (node (lf 17249067249) (lf 9003056034351061729318) (lf 17249067249) (lf 17249067249))))) (node (node (node (node (lf 1106053) (lf 3252619) (lf 882802289357127728) (lf 1106053)) (node (lf 855771900802187406) (lf 113262583201859) (lf 855771900802187406) (lf 855771900802187406)) (node (lf 69823216705567) (lf 8855274923874838855732) (lf 69823216705567) (lf 69823216705567)) (node (lf 16443547845) (lf 8707908112678497615880) (lf 16443547845) (lf 16443547845))) (node (node (lf 110511187370119) (lf 3326257) (lf 110511187370119) (lf 110511187370119)) (node (lf 57727649128457) (lf 1144019868133081104) (lf 57727649128457) (lf 57727649128457)) (node (lf 99135164195684672269221896) (lf 950357387037261832) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 13429788193594314358860) (lf 7231916388498450808846) (lf 13429788193594314358860) (lf 13429788193594314358860))) (node (node (lf 13892722831) (lf 3342691) (lf 13892722831) (lf 13892722831)) (node (lf 12819161231) (lf 116559775957020) (lf 12819161231) (lf 12819161231)) (node (lf 44535523155985) (lf 1044951123033391140) (lf 44535523155985) (lf 44535523155985)) (node (lf 9445818464107210014896) (lf 882796797167697958) (lf 9445818464107210014896) (lf 9445818464107210014896))) (node (node (lf 810731505810817156) (lf 100066497314844) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 1499191) (lf 6862999535715749363752) (lf 1499191) (lf 1499191)) (node (lf 2056347) (lf 140753864646772) (lf 2056347) (lf 2056347)) (node (lf 17114833147) (lf 7231916400593078714404) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 872488965) (lf 3162383) (lf 9003074054247129382960) (lf 872488965)) (node (lf 1368227) (lf 1080976073842098252) (lf 1368227) (lf 1368227)) (node (lf 17114325175) (lf 864793395250806838) (lf 17114325175) (lf 17114325175)) (node (lf 16577781927) (lf 666609716033650700) (lf 16577781927) (lf 16577781927))) (node (node (lf 1138699) (lf 3350935) (lf 1138699) (lf 1138699)) (node (lf 15637749897) (lf 864783497632743448) (lf 15637749897) (lf 15637749897)) (node (lf 99740291179273090748661770) (lf 950357387305697292) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 8855504637150434525356) (lf 801728704534691860) (lf 8855504637150434525356) (lf 8855504637150434525356))) (node (node (lf 26939175837705) (lf 3441009) (lf 26939175837705) (lf 26939175837705)) (node (lf 11879686313) (lf 109964048269340) (lf 11879686313) (lf 11879686313)) (node (lf 102762089264516544363790356) (lf 950363986388828202) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 68727329415253) (lf 96767761317936) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 10671546503) (lf 139651063988252) (lf 10671546503) (lf 10671546503)) (node (lf 135801968418983) (lf 954868685393788968) (lf 135801968418983) (lf 135801968418983)) (node (lf 1040479) (lf 747685508200841224) (lf 1040479) (lf 1040479)) (node (lf 141304224719085) (lf 1071946878650286116) (lf 141304224719085) (lf 141304224719085)))) (node (node (node (lf 11074183301) (lf 3391773) (lf 1044942872669454404) (lf 11074183301)) (node (lf 125906229502117) (lf 837748699420655632) (lf 125906229502117) (lf 125906229502117)) (node (lf 46734412161093) (lf 927847088837476410) (lf 46734412161093) (lf 46734412161093)) (node (lf 16175145189) (lf 747674509326467084) (lf 16175145189) (lf 16175145189))) (node (node (lf 1155085) (lf 3391821) (lf 1155085) (lf 1155085)) (node (lf 97318390292645) (lf 9297996766251510611992) (lf 97318390292645) (lf 97318390292645)) (node (lf 100344237589254090412032012) (lf 1044951121556996110) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16175194319) (lf 1153018271562596372) (lf 16175194319) (lf 16175194319))) (node (node (lf 97317584773257) (lf 3506557) (lf 97317584773257) (lf 97317584773257)) (node (lf 133603213615283) (lf 6862945487022662680606) (lf 133603213615283) (lf 133603213615283)) (node (lf 974919) (lf 950367285460631602) (lf 974919) (lf 974919)) (node (lf 16443547829) (lf 1062953976402378814) (lf 16443547829) (lf 16443547829))) (node (node (lf 10805780629) (lf 13087801516) (lf 10805780629) (lf 10805780629)) (node (lf 1581225) (lf 918834391085056054) (lf 1581225) (lf 1581225)) (node (lf 1892581) (lf 8560027915313891016712) (lf 1892581) (lf 1892581)) (node (lf 141304358953151) (lf 8707655927592038826022) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 13355835527) (lf 3162407) (lf 1099009158747635792) (lf 13355835527)) (node (lf 15503532199) (lf 1135001673762045968) (lf 15503532199) (lf 15503532199)) (node (lf 8412670172895966150788) (lf 1144026468424073292) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846266603) (lf 8781713105571002810380) (lf 16846266603) (lf 16846266603))) (node (node (lf 774698310208405636) (lf 3359063) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 11879669927) (lf 1134993975837704220) (lf 11879669927) (lf 11879669927)) (node (lf 1695823) (lf 140751649538068) (lf 1695823) (lf 1695823)) (node (lf 62129722499121) (lf 1153051256911921172) (lf 62129722499121) (lf 62129722499121))) (node (node (lf 12013756563) (lf 1080971122617221136) (lf 12013756563) (lf 12013756563)) (node (lf 64324987412501) (lf 900825489194156062) (lf 64324987412501) (lf 64324987412501)) (node (lf 680011) (lf 140751649931332) (lf 680011) (lf 680011)) (node (lf 17249001717) (lf 140753058922600) (lf 17249001717) (lf 17249001717))) (node (node (lf 1946378253) (lf 1135014320695902262) (lf 1946378253) (lf 1946378253)) (node (lf 1126004372998078634) (lf 954873083708735560) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 7315726437) (lf 8560081958509419560968) (lf 7315726437) (lf 7315726437)) (node (lf 17249067201) (lf 792726998274670634) (lf 17249067201) (lf 17249067201))))) (node (node (node (node (lf 1597573) (lf 3350935) (lf 9002893910262034235440) (lf 1597573)) (node (lf 10805829785) (lf 131954281152547) (lf 10805829785) (lf 10805829785)) (node (lf 140200686117051) (lf 918839889180065844) (lf 140200686117051) (lf 140200686117051)) (node (lf 1892455) (lf 8781713103371979554824) (lf 1892455) (lf 1892455))) (node (node (lf 110511187370117) (lf 3277107) (lf 110511187370117) (lf 110511187370117)) (node (lf 97318121824393) (lf 810731499300290584) (lf 97318121824393) (lf 97318121824393)) (node (lf 128106595147973) (lf 116007604191240) (lf 128106595147973) (lf 128106595147973)) (node (lf 139104127639725) (lf 882783597659455502) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 10671480967) (lf 3342697) (lf 10671480967) (lf 10671480967)) (node (lf 855780697633505422) (lf 837768490630152220) (lf 855780697633505422) (lf 855780697633505422)) (node (lf 62127843418185) (lf 950352991003951142) (lf 62127843418185) (lf 62127843418185)) (node (lf 1153054011597586608) (lf 1098969579281874982) (lf 1153054011597586608) (lf 1153054011597586608))) (node (node (lf 954862087049461892) (lf 12885188636) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512784544503578646) (lf 9297969753449839362088) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8389369941) (lf 7010393326728413020168) (lf 8389369941) (lf 8389369941)) (node (lf 17114816755) (lf 8781442902787499622436) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 2483134469) (lf 3457297) (lf 9002866889763781591090) (lf 2483134469)) (node (lf 55528894308389) (lf 1135020368882270286) (lf 55528894308389) (lf 55528894308389)) (node (lf 12953575585) (lf 927847088569040950) (lf 12953575585) (lf 12953575585)) (node (lf 62129453998121) (lf 792721504743063564) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 5033271307) (lf 3227973) (lf 5033271307) (lf 5033271307)) (node (lf 1342130966965346338) (lf 900814493675225112) (lf 1342130966965346338) (lf 1342130966965346338)) (node (lf 15772278987) (lf 1062965519932293132) (lf 15772278987) (lf 15772278987)) (node (lf 1957999) (lf 1062937482922655764) (lf 1957999) (lf 1957999))) (node (node (lf 10035389073414974177288) (lf 3178869) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 11879653521) (lf 131954281152540) (lf 11879653521) (lf 11879653521)) (node (lf 134704470204565) (lf 1062965521945559082) (lf 134704470204565) (lf 134704470204565)) (node (lf 13724904574675183108148) (lf 1098975076840013872) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 1253401) (lf 107215269904414) (lf 1253401) (lf 1253401)) (node (lf 12282405017) (lf 9298059825442386935848) (lf 12282405017) (lf 12282405017)) (node (lf 1802400) (lf 855771899257929736) (lf 1802400) (lf 1802400)) (node (lf 1153060609606910172) (lf 8781695104366632828964) (lf 1153060609606910172) (lf 1153060609606910172)))) (node (node (node (lf 1105927) (lf 3359007) (lf 140750642348100) (lf 1105927)) (node (lf 8412526040113757855906) (lf 774706006990241808) (lf 8412526040113757855906) (lf 8412526040113757855906)) (node (lf 97926681115943859833552900) (lf 1144019870951653434) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 15638241449) (lf 7231916387398939181068) (lf 15638241449) (lf 15638241449))) (node (node (lf 9887580933094851559428) (lf 3539277) (lf 9887580933094851559428) (lf 9887580933094851559428)) (node (lf 130303739125925) (lf 954868684320047128) (lf 130303739125925) (lf 130303739125925)) (node (lf 130305886871749) (lf 950349691261059092) (lf 130305886871749) (lf 130305886871749)) (node (lf 16040911055) (lf 882786896194338836) (lf 16040911055) (lf 16040911055))) (node (node (lf 792721505079378060) (lf 3441023) (lf 792721505079378060) (lf 792721505079378060)) (node (lf 133602945163411) (lf 837764099294576670) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728711) (lf 1071972721737187378) (lf 1728711) (lf 1728711)) (node (lf 134705544077493) (lf 107762877595716) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 1269787) (lf 112163273670732) (lf 1269787) (lf 1269787)) (node (lf 1531963) (lf 918836590108311610) (lf 1531963) (lf 1531963)) (node (lf 1876131) (lf 6494001586253917896712) (lf 1876131) (lf 1876131)) (node (lf 1153061709118619838) (lf 882796791798988838) (lf 1153061709118619838) (lf 1153061709118619838)))) (node (node (node (lf 1122313) (lf 3309863) (lf 9003074085033454960744) (lf 1122313)) (node (lf 15503515783) (lf 7822230214356251344912) (lf 15503515783) (lf 15503515783)) (node (lf 13893181639) (lf 1144027567935701070) (lf 13893181639) (lf 13893181639)) (node (lf 16040943819) (lf 1153002877996924942) (lf 16040943819) (lf 16040943819))) (node (node (lf 918828891447050372) (lf 3359067) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 12819243175) (lf 819747494782369820) (lf 12819243175) (lf 12819243175)) (node (lf 100949364644900102929465414) (lf 116010423418930) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 13577312605488242360368) (lf 765702107344224292) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 46731190542357) (lf 878288798956634136) (lf 46731190542357) (lf 46731190542357)) (node (lf 64324987297813) (lf 1080969474289303582) (lf 64324987297813) (lf 64324987297813)) (node (lf 614427) (lf 129756532932688) (lf 614427) (lf 614427)) (node (lf 2105591) (lf 140753864228980) (lf 2105591) (lf 2105591))) (node (node (lf 10551960965571011592206) (lf 105565599064122) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 9224227823600260169882) (lf 1080980470345105492) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 7852630117) (lf 1153019370268934152) (lf 7852630117) (lf 7852630117)) (node (lf 17249050865) (lf 8560172049193664806954) (lf 17249050865) (lf 17249050865)))))) (node (node (node (node (node (lf 548869) (lf 2105537) (lf 1098971775352045610) (lf 548869)) (node (lf 88521357615247) (lf 1135014320964337722) (lf 88521357615247) (lf 88521357615247)) (node (lf 173726729928732) (lf 6863008549512073887796) (lf 173726729928732) (lf 173726729928732)) (node (lf 6778560549) (lf 9002893888271801679880) (lf 6778560549) (lf 6778560549))) (node (node (lf 40133852274697) (lf 3260715) (lf 1153052362329145452) (lf 40133852274697)) (node (lf 57727112241189) (lf 9297996761853464100880) (lf 57727112241189) (lf 57727112241189)) (node (lf 8486430125394151096454) (lf 1144046259633373296) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 1941613) (lf 855771899660582926) (lf 1941613) (lf 1941613))) (node (node (lf 9961593089371192508422) (lf 3539291) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 16040468623) (lf 1080956277062172700) (lf 16040468623) (lf 16040468623)) (node (lf 130855776895174) (lf 17181597856) (lf 130855776895174) (lf 130855776895174)) (node (lf 141303419363561) (lf 1044925284241702948) (lf 141303419363561) (lf 141303419363561))) (node (node (lf 83418980840616371656237060) (lf 927848735823216664) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 134702322573477) (lf 837764099965665320) (lf 134702322573477) (lf 134702322573477)) (node (lf 2056413) (lf 1099005866588143720) (lf 2056413) (lf 2056413)) (node (lf 2105577) (lf 8560036937906308562980) (lf 2105577) (lf 2105577)))) (node (node (node (lf 1204363) (lf 3293449) (lf 1098975073886928944) (lf 1204363)) (node (lf 12953329809) (lf 138551552901244) (lf 12953329809) (lf 12953329809)) (node (lf 12819325111) (lf 1144019870549000244) (lf 12819325111) (lf 12819325111)) (node (lf 16040927463) (lf 6272532573176966791180) (lf 16040927463) (lf 16040927463))) (node (node (lf 110512261243017) (lf 3506487) (lf 110512261243017) (lf 110512261243017)) (node (lf 97318121808009) (lf 1134990677302804504) (lf 97318121808009) (lf 97318121808009)) (node (lf 110514207752328) (lf 1098994316682887176) (lf 110514207752328) (lf 110514207752328)) (node (lf 132507057627309) (lf 140747018469390) (lf 132507057627309) (lf 132507057627309))) (node (node (lf 1187857) (lf 3309933) (lf 1187857) (lf 1187857)) (node (lf 1071961176328683662) (lf 105565330522140) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 1745107) (lf 1044951123167608870) (lf 1745107) (lf 1745107)) (node (lf 16846332147) (lf 93469226434602) (lf 16846332147) (lf 16846332147))) (node (node (lf 3691241495) (lf 112163272884252) (lf 3691241495) (lf 3691241495)) (node (lf 16577388723) (lf 864793394311282728) (lf 16577388723) (lf 16577388723)) (node (lf 1810645) (lf 6493893499862860808200) (lf 1810645) (lf 1810645)) (node (lf 9372081034555501134010) (lf 855774094523088932) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 9463472261) (lf 3375385) (lf 882809985938522174) (lf 9463472261)) (node (lf 88255274414891845003001860) (lf 1135039055815114787) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1153027620231053472) (lf 8855337975369133785142) (lf 1153027620231053472) (lf 1153027620231053472)) (node (lf 13282160193960214593576) (lf 1044923083876270092) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 11476770955) (lf 3375433) (lf 11476770955) (lf 11476770955)) (node (lf 11611234443) (lf 1144008873553674264) (lf 11611234443) (lf 11611234443)) (node (lf 42336231399437) (lf 950349690858405902) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826438291535) (lf 7231862348601457147924) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 88520417992845) (lf 3449251) (lf 88520417992845) (lf 88520417992845)) (node (lf 63225878454323) (lf 954876376337989660) (lf 63225878454323) (lf 63225878454323)) (node (lf 9003002017000365523092) (lf 950367285326413872) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16443662517) (lf 1044932980823097394) (lf 16443662517) (lf 16443662517))) (node (node (lf 1261056275853246472) (lf 1080971123556745246) (lf 1261056275853246472) (lf 1261056275853246472)) (node (lf 1499305) (lf 918833291573428276) (lf 1499305) (lf 1499305)) (node (lf 942181) (lf 1098966279136378888) (lf 942181) (lf 942181)) (node (lf 14093884496544902398014) (lf 1153051257985663012) (lf 14093884496544902398014) (lf 14093884496544902398014)))) (node (node (node (lf 4765048839) (lf 3522847) (lf 1062977062656868432) (lf 4765048839)) (node (lf 10846928731713944436742) (lf 7600815242275805528080) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 117111478853765) (lf 1080973874617516104) (lf 117111478853765) (lf 117111478853765)) (node (lf 15638012073) (lf 1153018271025725452) (lf 15638012073) (lf 15638012073))) (node (node (lf 95117487743115) (lf 3539279) (lf 95117487743115) (lf 95117487743115)) (node (lf 130303739076749) (lf 756691601501437980) (lf 130303739076749) (lf 130303739076749)) (node (lf 130306960629901) (lf 950363984912433172) (lf 130306960629901) (lf 130306960629901)) (node (lf 62129856946257) (lf 1071938082557263892) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 1812111379) (lf 107212047613968) (lf 1812111379) (lf 1812111379)) (node (lf 8929061900174174208146) (lf 6862999530218191224862) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 2023575) (lf 1044951124778221630) (lf 2023575) (lf 2023575)) (node (lf 2023655) (lf 129753110380624) (lf 2023655) (lf 2023655))) (node (node (lf 3959676955) (lf 878304193998700596) (lf 3959676955) (lf 3959676955)) (node (lf 105015911276699) (lf 109964049088584) (lf 105015911276699) (lf 105015911276699)) (node (lf 1990891) (lf 1153012773199069192) (lf 1990891) (lf 1990891)) (node (lf 141304359002353) (lf 140748629082150) (lf 141304359002353) (lf 141304359002353))))) (node (node (node (node (lf 155659) (lf 3195139) (lf 9002812845468741419056) (lf 155659)) (node (lf 105014166282383) (lf 112163273834572) (lf 105014166282383) (lf 105014166282383)) (node (lf 1564735) (lf 864793395116589108) (lf 1564735) (lf 1564735)) (node (lf 16443613413) (lf 1071931485487497224) (lf 16443613413) (lf 16443613413))) (node (node (lf 79791760605864921497911300) (lf 3211569) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26940786647049) (lf 954868683783176208) (lf 26940786647049) (lf 26940786647049)) (node (lf 57729259970569) (lf 950349690455752712) (lf 57729259970569) (lf 57729259970569)) (node (lf 13429788193594314408036) (lf 747675608838094862) (lf 13429788193594314408036) (lf 13429788193594314408036))) (node (node (lf 113809185431687) (lf 3195235) (lf 113809185431687) (lf 113809185431687)) (node (lf 12819193999) (lf 100067101294620) (lf 12819193999) (lf 12819193999)) (node (lf 1071970524325265550) (lf 950363985986175012) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 141303419347121) (lf 765703206855852070) (lf 141303419347121) (lf 141303419347121))) (node (node (lf 117108257235077) (lf 1144021517937393688) (lf 117108257235077) (lf 117108257235077)) (node (lf 16443154581) (lf 1135001675372658728) (lf 16443154581) (lf 16443154581)) (node (lf 1728667) (lf 140753327775852) (lf 1728667) (lf 1728667)) (node (lf 8389615675) (lf 8560054952304818077732) (lf 8389615675) (lf 8389615675)))) (node (node (node (lf 1597587) (lf 3260685) (lf 9003056039848619868208) (lf 1597587)) (node (lf 352291) (lf 1144024269602144328) (lf 352291) (lf 352291)) (node (lf 17114325179) (lf 9298113875234985246772) (lf 17114325179) (lf 17114325179)) (node (lf 16577847527) (lf 8781289767206029213708) (lf 16577847527) (lf 16577847527))) (node (node (lf 7379454317793297612932) (lf 3277117) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 128104447385737) (lf 774711505085333528) (lf 128104447385737) (lf 128104447385737)) (node (lf 1663051) (lf 950350790235832332) (lf 1663051) (lf 1663051)) (node (lf 139104127393965) (lf 738678309751390228) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 26939175854089) (lf 3342703) (lf 26939175854089) (lf 26939175854089)) (node (lf 167133284016168) (lf 105565598990364) (lf 167133284016168) (lf 167133284016168)) (node (lf 1744981) (lf 140751649685542) (lf 1744981) (lf 1744981)) (node (lf 16846315699) (lf 801737501433020464) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282175639) (lf 131954482479132) (lf 12282175639) (lf 12282175639)) (node (lf 12282290327) (lf 900825489865244712) (lf 12282290327) (lf 12282290327)) (node (lf 16980353237) (lf 666607517010395144) (lf 16980353237) (lf 16980353237)) (node (lf 8389566573) (lf 1153029267752779812) (lf 8389566573) (lf 8389566573)))) (node (node (node (lf 10000375941) (lf 3490073) (lf 1071961172301447230) (lf 10000375941)) (node (lf 125905692598437) (lf 1144052856904466556) (lf 125905692598437) (lf 125905692598437)) (node (lf 1630403) (lf 9298239977124063477814) (lf 1630403) (lf 1630403)) (node (lf 15638257865) (lf 7010501415318493364236) (lf 15638257865) (lf 15638257865))) (node (node (lf 13624270987) (lf 3539273) (lf 13624270987) (lf 13624270987)) (node (lf 12550758539) (lf 8855256894083166552088) (lf 12550758539) (lf 12550758539)) (node (lf 51132458639373) (lf 950357387439915022) (lf 51132458639373) (lf 51132458639373)) (node (lf 16175194343) (lf 747678907372978196) (lf 16175194343) (lf 16175194343))) (node (node (lf 88520417976457) (lf 3391869) (lf 88520417976457) (lf 88520417976457)) (node (lf 102816619602099) (lf 774711505487986718) (lf 102816619602099) (lf 102816619602099)) (node (lf 680007) (lf 1098994319367241776) (lf 680007) (lf 680007)) (node (lf 16980549845) (lf 140749435043890) (lf 16980549845) (lf 16980549845))) (node (node (lf 88520954929289) (lf 107215269986344) (lf 88520954929289) (lf 88520954929289)) (node (lf 12148088985) (lf 1144013272942362676) (lf 12148088985) (lf 12148088985)) (node (lf 942187) (lf 6493992579054663139336) (lf 942187) (lf 942187)) (node (lf 141304358985967) (lf 7010555472807673069606) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 13355786375) (lf 3260709) (lf 1071986461069115472) (lf 13355786375)) (node (lf 10847144912192639614982) (lf 837764098355052560) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 7822338331541218279556) (lf 954875284074168396) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742763) (lf 1071933684510752780) (lf 7315742763) (lf 7315742763))) (node (node (lf 112709673787525) (lf 3473749) (lf 112709673787525) (lf 112709673787525)) (node (lf 1062946280693907596) (lf 837756396002066460) (lf 1062946280693907596) (lf 1062946280693907596)) (node (lf 1062970472097464460) (lf 1062965520469164052) (lf 1062970472097464460) (lf 1062970472097464460)) (node (lf 62129856716849) (lf 1153049057888632852) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 12013707411) (lf 107215269789712) (lf 12013707411) (lf 12013707411)) (node (lf 3557187605) (lf 8855256897381701435422) (lf 3557187605) (lf 3557187605)) (node (lf 5973286937) (lf 1062965523690389572) (lf 5973286937) (lf 5973286937)) (node (lf 17114783975) (lf 1062977066146562152) (lf 17114783975) (lf 17114783975))) (node (node (lf 12550627475) (lf 1144021519816441908) (lf 12550627475) (lf 12550627475)) (node (lf 102816351084699) (lf 131954281644144) (lf 102816351084699) (lf 102816351084699)) (node (lf 1990819) (lf 7010555456314998652936) (lf 1990819) (lf 1990819)) (node (lf 2105599) (lf 1153049059096592422) (lf 2105599) (lf 2105599))))) (node (node (node (node (lf 1138821) (lf 3285391) (lf 8560172052492199690288) (lf 1138821)) (node (lf 855771900802154638) (lf 113262785462350) (lf 855771900802154638) (lf 855771900802154638)) (node (lf 69823216672799) (lf 9297996781644673400884) (lf 69823216672799) (lf 69823216672799)) (node (lf 16443547813) (lf 8781695088973470040072) (lf 16443547813) (lf 16443547813))) (node (node (lf 110512261111943) (lf 3162419) (lf 110512261111943) (lf 110512261111943)) (node (lf 11342766245) (lf 9298113855443775946768) (lf 11342766245) (lf 11342766245)) (node (lf 99135754491495030974873608) (lf 950363984107126792) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 139104396091627) (lf 792711605111881742) (lf 139104396091627) (lf 139104396091627))) (node (node (lf 10671480971) (lf 3178857) (lf 10671480971) (lf 10671480971)) (node (lf 16040583335) (lf 131952938975260) (lf 16040583335) (lf 16040583335)) (node (lf 62127843434569) (lf 1062965521542905892) (lf 62127843434569) (lf 62127843434569)) (node (lf 1085498367919587504) (lf 91270203179046) (lf 1085498367919587504) (lf 1085498367919587504))) (node (node (lf 954846693886673028) (lf 107214597963804) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 34638307680295) (lf 864790095776350248) (lf 34638307680295) (lf 34638307680295)) (node (lf 1126020867216195738) (lf 5239505895649074839560) (lf 1126020867216195738) (lf 1126020867216195738)) (node (lf 16980599027) (lf 792723699739787300) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 2483101701) (lf 3293455) (lf 1153051258790969392) (lf 2483101701)) (node (lf 1400995) (lf 1135019269370642508) (lf 1400995) (lf 1400995)) (node (lf 17114325151) (lf 9297996782744185028662) (lf 17114325151) (lf 17114325151)) (node (lf 15503777959) (lf 1153002877862707212) (lf 15503777959) (lf 15503777959))) (node (node (lf 1006739467) (lf 3547567) (lf 1006739467) (lf 1006739467)) (node (lf 8560081976655523119240) (lf 819749700382408728) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 13893214411) (lf 950367282910494732) (lf 13893214411) (lf 13893214411)) (node (lf 9298240007368015970476) (lf 855771900063236116) (lf 9298240007368015970476) (lf 9298240007368015970476))) (node (node (lf 44531361882121) (lf 3457393) (lf 44531361882121) (lf 44531361882121)) (node (lf 12953460909) (lf 112163071557660) (lf 12953460909) (lf 12953460909)) (node (lf 102762974726248130400632852) (lf 950367284923760682) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 68727329300565) (lf 1044931881311469616) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 12282224791) (lf 878300893987373086) (lf 12282224791) (lf 12282224791)) (node (lf 105015642742935) (lf 1080969474960392232) (lf 105015642742935) (lf 105015642742935)) (node (lf 778271) (lf 765699906710355976) (lf 778271) (lf 778271)) (node (lf 139104664527069) (lf 1098968476817162276) (lf 139104664527069) (lf 139104664527069)))) (node (node (node (lf 13221666949) (lf 3440925) (lf 1062957271447371844) (lf 13221666949)) (node (lf 125905692565637) (lf 105562780172304) (lf 125905692565637) (lf 125905692565637)) (node (lf 55530505183301) (lf 954868686601748538) (lf 55530505183301) (lf 55530505183301)) (node (lf 132506789388489) (lf 8707610877302113878028) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 42333143932939) (lf 3440973) (lf 42333143932939) (lf 42333143932939)) (node (lf 97318390292621) (lf 900825488791502872) (lf 97318390292621) (lf 97318390292621)) (node (lf 100344827885064449117683724) (lf 1062965520066510862) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 17114718443) (lf 9002812830075578630164) (lf 17114718443) (lf 17114718443))) (node (node (lf 6493974569610265067656) (lf 3359103) (lf 6493974569610265067656) (lf 6493974569610265067656)) (node (lf 133602810945683) (lf 864783498035396638) (lf 133602810945683) (lf 133602810945683)) (node (lf 581655) (lf 116010422763570) (lf 581655) (lf 581655)) (node (lf 16443416757) (lf 1071961175657136190) (lf 16443416757) (lf 16443416757))) (node (node (lf 10268876937) (lf 112161729380387) (lf 10268876937) (lf 10268876937)) (node (lf 1581209) (lf 954863188104085558) (lf 1581209) (lf 1581209)) (node (lf 1925349) (lf 8781388844198808289288) (lf 1925349) (lf 1925349)) (node (lf 141304358887615) (lf 9002803832771928522790) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 11208417415) (lf 3211559) (lf 140753461166160) (lf 11208417415)) (node (lf 100616656707719) (lf 1144008873016803344) (lf 100616656707719) (lf 100616656707719)) (node (lf 1630279) (lf 954876383585796174) (lf 1630279) (lf 1630279)) (node (lf 15906726091) (lf 1153051256375050252) (lf 15906726091) (lf 15906726091))) (node (node (lf 918813498284261508) (lf 3424599) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 12819243179) (lf 1144001175226662940) (lf 12819243179) (lf 12819243179)) (node (lf 61028331806791) (lf 116009618112550) (lf 61028331806791) (lf 61028331806791)) (node (lf 62129454063665) (lf 1153052356423565332) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 7748434236364146507923) (lf 1135014318145765392) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 3557072917) (lf 918839887703670814) (lf 3557072917) (lf 3557072917)) (node (lf 1007699) (lf 127550328823888) (lf 1007699) (lf 1007699)) (node (lf 16577896681) (lf 1071986464424575084) (lf 16577896681) (lf 16577896681))) (node (node (lf 1946329101) (lf 1144021519950659638) (lf 1946329101) (lf 1946329101)) (node (lf 1126004372998078618) (lf 1080976072298594380) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 7852597349) (lf 8781442887394336833544) (lf 7852597349) (lf 7852597349)) (node (lf 17249050865) (lf 1153019372550635562) (lf 17249050865) (lf 17249050865))))) (node (node (node (node (lf 1138823) (lf 3514795) (lf 1153029268558086192) (lf 1138823)) (node (lf 10805829777) (lf 131954281570416) (lf 10805829777) (lf 10805829777)) (node (lf 140200686117047) (lf 927847088434823220) (lf 140200686117047) (lf 140200686117047)) (node (lf 7449944167) (lf 9003074032256896827400) (lf 7449944167) (lf 7449944167))) (node (node (lf 110512261111941) (lf 3309875) (lf 110512261111941) (lf 110512261111941)) (node (lf 11342766217) (lf 837753097467166744) (lf 11342766217) (lf 11342766217)) (node (lf 110514274869385) (lf 74773166686216) (lf 110514274869385) (lf 110514274869385)) (node (lf 130307900154029) (lf 1153029266276384782) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 113810124955783) (lf 3178861) (lf 113810124955783) (lf 113810124955783)) (node (lf 1071961176731369638) (lf 105565196288028) (lf 1071961176731369638) (lf 1071961176731369638)) (node (lf 44535388905489) (lf 950357389050527782) (lf 44535388905489) (lf 44535388905489)) (node (lf 1990771) (lf 140748629737510) (lf 1990771) (lf 1990771))) (node (node (lf 954862087250813060) (lf 12886237212) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437512780695877238806) (lf 9371756729744811786280) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 6241820701) (lf 7231754255613330292744) (lf 6241820701) (lf 6241820701)) (node (lf 17114816747) (lf 1153018272636338212) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 4630618117) (lf 3178773) (lf 1153025970157371442) (lf 4630618117)) (node (lf 55528088969221) (lf 1144027568137027662) (lf 55528088969221) (lf 55528088969221)) (node (lf 141300197744801) (lf 954868686333313078) (lf 141300197744801) (lf 141300197744801)) (node (lf 13282160193960349040680) (lf 801728703997820940) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 2885804043) (lf 3260741) (lf 2885804043) (lf 2885804043)) (node (lf 1342130965958639626) (lf 918828892184739864) (lf 1342130965958639626) (lf 1342130965958639626)) (node (lf 13893197963) (lf 1071972719187050508) (lf 13893197963) (lf 13893197963)) (node (lf 69826572574827) (lf 1071944682177413140) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 10035389090457605750796) (lf 3228021) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 8855301943827363070096) (lf 138551351017500) (lf 8855301943827363070096) (lf 8855301943827363070096)) (node (lf 1098999269653364932) (lf 1071972721200316458) (lf 1098999269653364932) (lf 1098999269653364932)) (node (lf 112434676543674628493180980) (lf 140749300826160) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 1261021641035644936) (lf 900827138461597726) (lf 1261021641035644936) (lf 1261021641035644936)) (node (lf 1499317) (lf 819754099771097140) (lf 1499317) (lf 1499317)) (node (lf 17181671584) (lf 87970057682952) (lf 17181671584) (lf 17181671584)) (node (lf 1139548161054703836) (lf 9003056033251550101540) (lf 1139548161054703836) (lf 1139548161054703836)))) (node (node (node (lf 1006706695) (lf 3408159) (lf 8781695121958818873412) (lf 1006706695)) (node (lf 8412490009117514285188) (lf 864777999537651728) (lf 8412490009117514285188) (lf 8412490009117514285188)) (node (lf 117111747322053) (lf 9298113878533520130106) (lf 117111747322053) (lf 117111747322053)) (node (lf 128108474212521) (lf 792710505600253964) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 9887797105876965343236) (lf 3359055) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 130303739125901) (lf 1080969473886650392) (lf 130303739125901) (lf 130303739125901)) (node (lf 130305886871693) (lf 950350790772703252) (lf 130305886871693) (lf 130305886871693)) (node (lf 17114718415) (lf 9002893894868871446548) (lf 17114718415) (lf 17114718415))) (node (node (lf 792721505079378056) (lf 3473791) (lf 792721505079378056) (lf 792721505079378056)) (node (lf 133603213598867) (lf 105564660285470) (lf 133603213598867) (lf 133603213598867)) (node (lf 2023635) (lf 1098994319501459506) (lf 2023635) (lf 2023635)) (node (lf 9298262528114529304756) (lf 1044942876427747396) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 2080612379) (lf 113262785298510) (lf 2080612379) (lf 2080612379)) (node (lf 4228341811) (lf 927843789363068986) (lf 4228341811) (lf 4228341811)) (node (lf 1925351) (lf 7010510420318724866056) (lf 1925351) (lf 1925351)) (node (lf 1153061709118554302) (lf 1044926379995037734) (lf 1153061709118554302) (lf 1153061709118554302)))) (node (node (node (lf 40133852209159) (lf 3326247) (lf 1153051262549065832) (lf 40133852209159)) (node (lf 8486322021408760414342) (lf 8855247882485865283600) (lf 8486322021408760414342) (lf 8486322021408760414342)) (node (lf 15503794375) (lf 1080980471687282772) (lf 15503794375) (lf 15503794375)) (node (lf 16040943787) (lf 738678309348737038) (lf 16040943787) (lf 16040943787))) (node (node (lf 918828891648401540) (lf 3391835) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 11879637135) (lf 837761893560287260) (lf 11879637135) (lf 11879637135)) (node (lf 100948774286038799349235726) (lf 116011228725310) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 13577312604388730732592) (lf 792723705108496420) (lf 13577312604388730732592) (lf 13577312604388730732592))) (node (node (lf 46732801155093) (lf 878301993096364056) (lf 46732801155093) (lf 46732801155093)) (node (lf 12148170917) (lf 1135012669817847838) (lf 12148170917) (lf 12148170917)) (node (lf 1007643) (lf 134154579509328) (lf 1007643) (lf 1007643)) (node (lf 2023657) (lf 6272640672762163413028) (lf 2023657) (lf 2023657))) (node (node (lf 10551960982613777399830) (lf 107215270133818) (lf 10551960982613777399830) (lf 10551960982613777399830)) (node (lf 3959857181) (lf 1135023665873649748) (lf 3959857181) (lf 3959857181)) (node (lf 7315693637) (lf 7231979435594699227144) (lf 7315693637) (lf 7315693637)) (node (lf 141304224686273) (lf 1153029268155433002) (lf 141304224686273) (lf 141304224686273)))))))
set_option maxRecDepth 524288 in
private def p34072 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x1c745724345a24637ec89f834505ba09646f982ad1c16383437985f5052e37843108281224a09a48938874a24b09646f982ad1c16383437985f5052e37843108281072e3804892880d10ea0c3c88fc26b00ca36aa1a2d13f055a382c14b8de10c42448c6fd82811bd6447488d83451106204443b826b001a447c70685f51229447e14b8de1055a382c3108281227e37ac88d8883102221dc135800d0002221440a8911110220348918dfb223a0d14126824f06d60dbc1b88daf1c22447c702853d07b2067a88fc8b906d617e42e9866b0ce2383c8a0911f08ba14bc6df81d5033d447e262911f0d6145063818e12a27f448c6fd913f00aa0dbc6d7513fa24637ec1b5823304c6185c1b88e10a27b22441348879902a21e24ebc23304c6186470286131c1a09646f98da109da13444eb8a72922b44bc337888b0ba6207448a513b8d2244e626284d121863812896c1d51b7d448e1b58233224636bc02a912d04c61764848816f06d644aa897c66f057944b68918daf02de0154140836b046644b46f5912f052e0ab488e8de11c160e5488d86212122220c44285ed0e3e1ca43d18811102a384443b89110bee09ac870800d00ba36ac2e980310ce207c4707831b07f144de35891358cea19dc2cb51338de644c670587811c2544be89691231b5e05bc1b5823306c20e5488ecdeb05024472896d1231b5e05bc02a836b04660b141b0912b878a0652894c87512922232893c80d224b245c31f512386f63844890c7831c25447e3da8e12a23b0a5c1568de11c16188413488771022220c88dd119057a368433782e71c19446605d82ba93b3112413485c30c3a189487485f11c1e13443398e0c84b3276412c511790ee252c441511582d20d22889c817113944460fb80bb080e0aec887d0f5115544363878e12a21743d44145109889a016430c8470a20f0c0c6d55105889a016430c8472a20708b4134481b90362112880c87504d143d64a48880a1d721dc4a5889889e7054c6df44ed89e6161427649d984660b8c17082d51c1a36846f590eb13b2381430c90f5066a098287dc20f045143d64ec8e050c320b8c70682e11b420b546f590eb017619bc1b590f51b5e43dc6fd83871c2217f470887af1b5e00ec0fb80bb0cde327487d869301c643fe49390fd921220c287dc44d098a11d487cc5a70a8543de01d81f7089a02ec11783e302d20b04440880d105220fc0718185098a14bc23a50f586d619bc1178385072237ec70883e30bfa1ebc39182c121e72204406893d0e7527661708da105aa37ac05d82e31c1a19bc11785ff09a200fc4ec90f31bf60f8c1608881101a20a448f80e30d2607dc3d78daf07223842879c03f08920e141c38daf1c2207dc29880e308ba43c641690ed928a22f24ecc2e11b4200fc1718e0d09a217fc22482d51bd643ac05d866f045e08cc19a82610bb2185c70887af0d26247c491880d102a220445e82c108ba0f741f185311bf627646d750eb817619bc1178233003200cc02c825300aa38146d784490bfe13440fb80e3105220b44068815110222f4160845d07ba0f8c2988dfb1c22439e394836684b30a941198bc71c0a43ac019805100aa36846d7825904ba0dac1bf838d1bf6384411881690e4614c40fb818521ce20fa12cc0551b5e01446d080330032112411985d90be61834309861704b2382c7068e1109a214c422e88b9117a203440a8875121a20b487690ef9bd602ec0fb80e2a1db0bec17c82f51c1e36ac6f0866d0c3e019411685d304de1c8c1ca83651bf543ae1528bc71c0a08cc12d825f06d60e2c1bf838d0be6184c6d78dfb1c2238340b4853104621c8c3d7873f127a439e4068897069a0f8c1ef8deb05ee38025e3c23300b2186412f4b8b928a21b24edc601008209224ecc16f06cd275e194863b13b2098c3098e0d06261bcc38b8bf684a3378431d832905162e2c8738bc70c42275c4ec89db003200cc028805904a201546d08a731c0a36bc2fc90eb1bd60c4c70786ed17ee1c5c38d86790d721ffc5f450eb817643a44068875110209a415d839506860f741b08dfaa1d320a445c80e303021172873c28b07a22e2a872c8151222174a871c36106c600642ec826294e736841948dab02b604ac53946bb8b4e16f235bc6b70bae1aea870c22f00ca09aa86fc83921bb256442e50db9ba60ddc6d74ec986f20dec76450d980c218841354e078892011422e84591c0e122c2988dae9c0f38442458e06a1af033c2cb50d58a4e15a26eac28b05063752869c5a901ed434606382d701e9433e24e8568a19b19ec37050cb87f643263d287a30be1431e3548219218b07ac01850c3889a14f430a84748cf719f433d85968c8f254447546458c8e170c32250c183d6034a85fc59f0a6a07e485ec8ed2177251c42b48e5896213523ecc5690fb2165a40fc81f11c942e61128af0a16f11f485ac4b70a1142ce3cd90b1858a0fe2857c47d0a1942b623e8508a15716a42dd50a98f361efa853c1c5214b21744ac8846a1471f1c1fac865121625821f9c3f50b2a0fca850c66f0d1d1aae30f86710d911aa60d881e904311a6e34d86a90be11a7634e86ab0be1427e0f68212a13b0d0c1ce509b834e07fa84cce0f1c1a1ba46f95097818a03242cb50958bd6175c02a8262a12708bc1f082bca12305bc1b2508f84560912846c04f01ed) (ReplayFast.packedGroup 6 0x36bc0b28e130f5e38343d4853103ee0944119825d05ba37ac1178817068a38040b38dfb02d20f8c0c2834d107e133e4a48896868b0f842034167a24238443a08019006601446d080591c0a01546d781650f5e383416e8deb04660e841b083dd068905960fb8251193e326c20685310c0611244568815108222f449f8185030e116c22e873f02ca059c2b784cf098e1c842c08907104307143e0c82110a11d0670991211c22291c70687af0bfa1f046d7825104b237cc11989150b9e1c8c6fd837f14e60984702860d0a62382c3798740922b44847088a471c1a1ebc2fe87c11b5e094412c8df3046624546fd837f14e6096c1308e050c1a14c4021913f1c161cfc26886f3127e368440a82db124642846f54915948e24548908e111c1a1ebc2fe87c11b5e094412c8df304620d040b4893d101a225c1a683e307be37ac7008a490c1a18647058e050de611248aa83111c1d292612887c11b5e05a41188341127a203444b834d07c637ac8908e11148e38343d785fd0466097c16d8da103ee00ec40d852f0a62381422684750b621efc4a1c59109dd206e39f81851036250a49ed1211c22291c70687af0bfa1f046d78251123e24f439f852f0a623814226861908ea13148a186930cde37aa523c7c11b5e448470882510466184c12f826105ba0dfc6f58dfb045e0f8c3918169069a446c44d8945110924563e08daf2242384412882591be638342fe87af122a1e1c70586f3186229246018a4714960dfc12a8dfb0e4605a48aa8e0f22a6225c406891f127a1a548a5c73f098a452a8a9c251069a0f8c8a951558cda187c893c68f121b174c48f8949121924563e089150f0e382a48ad1211c2238343d78daf04a2096431d871718620dfc6fd82310e4605a448a8e0107be0d3420489d1a24e225a48ad1211c221c8c3d785fd04b237cc1188311062e37ac6f083e3051618844e88914a2a70f7c6f583111c0130c66d791211c22094464e8a731c0a14c42a28c2e8f834484708825104b208cc1c582610c1a184c7058e0d0f5e1f0438e87f7100a30923e0d1211c2238343d782591be61bcc1c582511862454c3fd87b98f72161c3e05153871609446115151971a1adc2d68546a29f0c546d5514d8c5a09fc03b80790ef615a28a5c52f0a6211d47024817817608bc45588af101a205c440882f057e038c3358671098a383c38186b0a293113423a514780f215a28a2c93f0e75450e22691211c2238343d785fd04b237cc1198c9d0d261a5433586e30de6426470586270be219a43b1849d0e6216443ce86e1062614228a0c6270cd144fe224845d0e7e22fc89cc92d1281449e4a488aa8e831a3c4918815127e1d02892c3171c0143a6347832f15ca2482487c66f045e243a84ac333105720ac572c94b111d0d1e30b8233068d27666d08e0504b237cc11983dd07be0b4c7008679061e38342769124868f0e3412e434585ce368402a8daf045e4444128c23306d643a41a283dd068e09444ec8261003242547088ae521ce0b746fd83e31bd542561b58347046627641308055227d27661a390e9068a08cc30989d91bd60f8c8a1490f8176134489c4251868e0dac119825d0c2609421a3d12721d20d141ee836b04660d1c30b8263003201548738daf06de37ea1a3c2ad1c16449c8748345046638441a38dfb22820dec6f590951b5d0d1e1568e0b0bee0a5c6f08621224e0a04874834506d608cc1a3834306ea36bc02a82630c2618647068e05089242546f5866f04d2174c43b894b121d42561b5909500aa43a41a283dd04660b4c89ec0c713ad438e11990e2a24f43a41a28233224e37ac89e91439bf645061ee836b07c238041d0836306c21ca40b78e11227f0dec6d7513da24e37ac87483e3068944e6348891f101a220415f5133863636aa893c24d050243a41a282591be60b7416d8e0d1b4210048938dfb06de0dc41a18daf1c220a5c15691391bc2382c31082690bea1bcc43f8695103b20744945127a1d20d1414083dd06d609646f98233226605bc6d7837b1c221ca414b82ad06c637847058395224d44ce874834505020f741b582591be608cc1b08395052e0ab46f08e0b224f1884379913d065d448e4a48874a1d308b46f08297045e37ac1b5823313b2184c16e825c93b32b9412891231c210d161b5834514e6381412c8df3046643a4309825d04c20b9c16e8019003a00cc02a8da11bd636bc05d837b06de38446fd872906ca0e541d1911b1bc22204441880d102221dc4ec828b226143a61b5834514e6381422482331c1a2b9470885fd224e09448918deb22660984019805100aa36846d780bb09a243a487a82c0a2670d145728e1104a2448c6f58e0d0bfa09646f9860d1c161bcc3d790a1123e2034440911a94e708cc02c861904c10946706836b04b237cc1198bc704ba096c702860d00a2382c6d084ed0de613445fb8a7304a20c6438b512795ca3844706836b04b237cc119866d0cde383c6f59123178e096c70280511b4213b4189912589a229ca891c36b04660dc41bd8dfb1b5e01540b782610bb20b141b34ae59c1a0dac12c82330c2e097413080190066014402c80551b4238142768daf22462b943378deb06de37ec16290e6a24738348998df295cb38342ff84d108920dac12c82330d22248c40a88bd08ba05fc1b78dfb0e520d943c287830792)) (q (ReplayFast.packedGroup 6 0xa5c0064259928a246a128c6730d65033e0f881ef006100360b28281113237ac6f08259055a382c31085d1193e20344468df3065a0cbc37686f31c1e383412882e71b4204ac00680ce84a305941568e0b04b237cc14088991bd6378431085d1193e2034446832f0dda383c3798e0d0ce6184c37188ab122a0dfc1288bc30d660f044f090e28ba324541bf88991bd60944119866f1c1a184c2e8826300a201544ec8da11b5e3804407c22f07c244422e8c8991bd619c4707866f1c1a174448a8de102ca0ab47058621045e0a041738da101760034700831b1b5601948708877186220440b1816f101e326a006c165049a24541bf8de1055a382c310800d113237ac117828104a208cc1f0911b223a444444183951b5e20440b7909110ee17b4135805d006124566f08165055a382c31088991bd608bc1408dfb21d2220c408887704d243841cb8dab1c0244246fd8de102ca0a0444c8deb045e09641568e0b0c4243a4441881110ee09a41cb8e0121c236ac135805d12562204406888d001a37cc18d8e0f0dda0cc4364812709ea245409250e99bc205941568e0b0c4222646f5828104a20f8c87449d9913237ac119866f0ce23834707861313b1442618d8a78a1d308bc15e82bb0b9e0024007826b21d60d324ecc263063601444ec4c9f845e21d4440826b00120afa64dc013007636ba53fc3e106363802067d1331c01003653f80cf1bf600340138017113237846f5822f02ca0a0411982ad06fe382c13186210bb209a41ca8364982b38343d7869294ff033c6fd800d016a005c44c8deb045e08cc43b881111060afc3378e0d0c260dfc13140cf816a22646f5822f019e21dc408888307c60aea067c0b5182a226412c8de11bd608bc0b282811be609a487083971b563804156831b1c16383c3768671057e2204406888d065d00366f0816514fe226412c800d1bf6033c441881110ee2204406888d1bc237ac1178165050237cc13490e1072e36ac70082ad0636382c40ace0f0ccb1bb419740cf913237ac11783e32235003605a889904b237846f5822f02ca0a0460a800d1c1a0bbc33780c3057e36ac442887921c1003660a81650496093c05a802b004e005c44c8de11bd608bc1408233193a30c4134826b21c20e540068dab06c20d9406780cb07ba1e8c1fc85e70e3e1ca42cb82bb063638444428e0f102a19c448885d30bee180c7058e0502ce442423a86650b5e1ac2618c165049622646f5822f046621dc408888322360f741f083610742380260acde102ca29fe31082ad1c1529e63388e0e94931ebc706480b9016004a523c12b065927863d4825107ba10224eccda104a209646f98dab02b604ac535493f83de0fda44cc165050209646f98297055a3784705822d0c4224fc44c82db1b420c4c6d58065025609ac4b5c875129222341964899927e19fc4b5889907ba05941568e0b04660b4c00b913c927f059414b8de1045a0ab470582591be6383c376893f04960e341bf8e111bf617dc391896b0cf2383438b87af13c245524b5c89906fe37ec1ef8e01071636bc0b4816504960f741568e0b052e3784310822d050209646f9823305a6241c18780b5018e21dc6d5815b1b422044032812b12d600ec4078012927f05941568e0b04b237cc70786ed11320f741288233127e2f2c38b86130cf2098c00b82d2927f05941568e0b04b237cc70786ed1132094416e82db1c1a1c5c6d0893f1bf60f7c700830f1b56056c0958a7e927f05941568e0b04b237cc376866d07ba05941568e0b0bea0a0412882591be608cc61190e907821ebc1b1893d8e52384244cc165113237ec1bf893f055a382c12c8df31c1e1bb4128893d05ba0b1438b8c14927b05941568e0b04b237cc49f8e0f0dda22646fd837f04a208cc5e587170c26098c0288055127a368249fc8991bf60dfc0b282ad1c160a5c6f08621045a0a0412882591be619fc1898dab00ca09ac43a880d111a22ac49f832f08121b8c37987a91c1a275e30986b2927f36ac12882591be60b6c1628da102b604ac53c489982ca0a0414b8de1055a382c3108899101a21d44834917928a22b248ac20f1b7d226644c89d702ca0a5c6f08915072e38041568e0b04a209646f98233122e24fc02882630c26383418886f30e2e2f2a4ebc165052e37841168251071a0e2c7088daf0e4605a41a6493f9b42382c12889d700aa24f66d781f71619245e48b8165052e37841568e0b0c420a0412c8df305ba383437985f50c7d245644c8165055a382c14b8de10c4208b4140825104b237cc119834b222a0d242e385cf0e4636bc0058e1100aa0e44136861704c621d416e82db101a38346d0891f0de644ea44cc16505020a5c6f082ad1c16188444c881110ee241e116826904d60e5c0328e01061e36aa428c61f102f1bb431f4741928a248a390c44d068b139423a425d8892180c298845c82cf138426e859682cb448470887410066014402c80551b4238146d781650f5e383430991211c221d0400c803300a2368402c8e0500aa36bc0b28e130f5e38343d481f704a208cc0b3871f0e4637ec1bf836704ba0f7416e8407102e37aa0b3c74100aa36bc8908e1100b2381429880511b4207dc019801704a2059c129837f1bf608c40b48185107e203444b834d07c627646f54167a24238443a0803300a2368402c8e0500aa) (q (ReplayFast.packedGroup 6 0x24137511f801a374c115860506d60104124886d128a248c01380191b7e054c86880f501ee37ac17284c51c1a1ebc883c66f0d25305689d800d1ba608ac1c18e110c0a0dac1c08daf00820924437892d108621b44a2882d124621a44a48881047232746d081f7223e378488382871c160efc1b48019005e058c0b981850a5e14c47028c150c1611cc867913d8c5217c260ac5d7182a131423a511f8d120c0417e82f51c1e38048498deaa20f0e046d7800d1ba608ac1c18e110c0a0dac020824910d2252443a8689220e447c31282fb1c1d447e0068dd304560be488f51079b42220443a800d1ba608ac6f580bb057e44f42e583e121c2441c7004c158cd600346e9860501c602ec6f586791829452e16b82d2a2871b948a1513b8d120dac1c08daf07061cec70851258dca4552877c48100611cee38f85e70bb200346e9822b0c0a0104124886f125a25044368945105a1cec39e87a90f5e14c47098e0d1c0a1c3c35886b3098a139416c90ef1b41438e05d80e28d1308e40068dd3193a37cc344828105060a446f08e0b074618b413f802100f201dc871881106d14426224853108b5438e6f9800d1ba61a241418de105020e8c11c82911c1618b413f80731b5601dc03c8025004208ac64e83dd10220d941b58381070636bc70880410c0a44246f5824905a221b42f889450c1222b48718e0ca21308ac05f82bb110a2514436824890231cb42b446898d1220446f98689074608e464e830d1c1e44243768e0b1c260a848a64c3180420da2408cdeb102221a44a48881186202fc6d58319062a383c70090938ce2424a884c81110d62b941974c9b83ee44fa618c00d1ba608ac15f911b0ce20f848928e0e8d131a244a48869102300346e9822b149238441c188111c1a1804121824521b600cc022816f18623812408c2390e5220441c1800d1ba608ac64e860f068a090412290db0c0e17ec8488e051c160e9c22680570a7a433c23943458c1e00346e98033008a010401e8e051b5e3684226853d06892926115860506f2090a344cde11be608e40068dd3045621d464d868906d60e041c18daf1c2244ec5248deb227a0f847008e132212327e70786250ce2327a884c31b0f0e36ac705862121c129260068dd304560104120886d128a248c30291090cfe19e45249098a21300346e9822b1be60104120886d128a22b4416886b1296223c8a58da103ee44fc6d580cd05a60bcc1898e0f0c4a0cbc13586ed0012382c3049108a29700346e9822b1be60104120886f125a25044368945124621ac4a5888f0c0a031c16982df1c1a1ebc84c83131b560194196826b024e172c2e686930e7e131429880f700a6381284cce0d1c1e42648a1c66d0d1d44fe05b812b01b944ee0068dd3045637cc6d78041048221b44a288ad10d6252c4478e111bc232741ee90e3227a38346f58679227618443048e05056e0cbc20384090a621b8c0fb87a91b420b7c8a84c9b910221d40068dd304560e5464d82670b96189400480651c1e36ac15f83131bd51a266f08df304721a241b083650bb2179c3948e11001a374c30283dd045644f46f58379048621ac436894b128a223c456832f21c610243718e0d0f520b14359513d910221d415e82bb0b960024135513b87ba0cbc20384090dc607dc3d486b305be3682871c3dd14ff1ebc2044689910237846f98239001a374c1158027003200bc0b1817502de36bc020868921c60d8c2ec85e70e3e1cbc3948e110c0a0df4123886d10de251449689231086250453f82d3001a374c1be8605227638343d7914b0d2544ee0068dd306fa010464e82df1b4207dc0c2852f0a6244ce702911d82ce11d253fc00d1ba608ac4408deb193e0af415f8625017e383c53f8daaa1c70f740068dd31b5e010411582bd1bd6436c120886b10da252c4a2888f115a0cb4203812703ee368416280f48d1300346e9816f1b5e010400c8027110221d46f08df3045617142e5826b001201946d590e307ba446c6f590db048e21ac436894b128a223c456832f065a101c204812703ee368434480f505be383288dc22b0575438e0b78daf004e37cc11c83630bb21ca470890e31c1a00346e9837d001a374c020822b0b8a091c4368945115a20b4435894b111e19ac8848deb0ce2383c53f82baa21300346e9804105a60b7c6d081f7081a038c19787a9098a43a637186b0a1c719bc3368deb0626383a64dc00d1ba608ac1ca83a31bc20a0c13443b3817600346e98e0104560ecc1f082ba876721a40068dd3007a08ac1d989d9849218142fd8899a2623842408c383074a05cc1b243b387663784441881110ee21a40068dd3007a2264700492b8f0e384a44cc36b001a374c11588991c2224ac84785c304d20e541cb8dfb04721ca484890da925700346e982872261226600683791ba50ece434800d1ba600f444c8e0b125637ec4ec83b2986314f40ce49e1a19e19a24ecc78506f238423bbc7010cd10ece3168235001a374c1158c9d049209042f986010c0a181c1408e0d1c223814394844d0be21a643348777219e0ecc03b827e925722647058869001a374c01e822b122a0924302891b8f0a384248ac00d06da374a44cc869001a374c01e822b0bf620360b282488ba301e413f43c180ae430a0b2c36b046a00346e990db06da0de46fd8e1107461ca4848400d82ca) (ReplayFast.packedGroup 6 0x1eea160c0f9074637841d08e01072a00346e9822b0c0e01141608deb081621a44a484f390ea22048a6440b801a13cc6e942c181f20e8c6f083950d1200346e980450c0e08ac17d82f91c1e36ac312806504de21d44a488690815017607c83a31bc20e84700873b06b20e9c1d2834f072a08e40068dd30456383434b8869129221d444082c1229a36846f583f10e1a017470284ed09a22fa202ec395089a1c7c167805c8e3f00346e98e0d0a7a14e470887bf06f21ebc5e6470d801a374c11580f9072a383434b8869129222041d18de10742380443a914d1bd60b1439d42698b9609ba02ec00d1ba608ac02b803100ba09a4137860b0c42382a34bc00d1ba603e439d8359069e1a5c01e82c11b411a5e0068dd30c0213ce115840b849205941bc889887d31124268845c8583013c8968194848f013c27940f9801a374c1608da1007a03e470688450e0a3844302873b07ba08e4115870d0f5e0924436886f128a24b44568941081607dc1238daf0a5e0e04848871f0e7d0b0607c8e0d001a374c42287051c22181439d83dd0d1208ac34b82d71bd61c341f480f91c1a1a2434b82d71bd619bc42287051c221ebc386800d1ba6181439d83dd047208ac0018041058236bc44283812122251438f91448d2f03e470688450e0a384411c800d1ba61a5c0198045008238146d7844d070242442ec872f0e1a1ebc5e687bf0b6216bc23a4697908a1c3407c8e0d001a374c42287051c22181439d83dd045609244368945115a29fa1f4c66f0d2e09221f3d0f510d103e60068dd3108a1c1470886050e760f74344822b07d203e40f883ef07ce37ac700870d1182092443489491102424c88082ba918300346e98033008a00f47028da109ca0b9407e470584720e0c394836487d3211439d83dd0d1208e40068dd3045619d439783f10f360fa41b28deb1c020dac1c083831b5e38440208605049221a443889491212220446090931c1e1c144ed82e51b4224f415d49db801a374c70886050d661adc3088609098a38147038e0a81f32114344800d1ba6327407c84c502ce44c47028da10c0e011449e89db001a374c022860708922114115870d048e0924297887108ba439e48488c093b700346e9822b01c620b44a2886d0e1a092249ec0bb016e37ac17c8daa848f07dc6d78dbf070207540cc40f98e760f7434480f905b20b941fc8deb1b42091c4ed470d847200346e9836b06f224f41b24247801a374c01e8885128a21b40b2915281f303e433c88450d1208e40068dd304560bd417d82f91bc2383c6d5862500ca443435a85d90be6184430483651c0a382c1b58045050e091c13586a1a24621a207cc0f9006637ac39d83dd0d120fe4350870d10d2252444089db801a374c115830514f20af2386c845047200346e9822b02ca382c30486b50bce0d943c2836b1c22181412446a1801a374c115870d0e0a382c70781650ce21a5e434894911020af207cc0f9016a37ac39d83dd0d1208e40068dd304561a5c35b870d0e0a382c70785fb0ce2187c1608885128a21b44888165000e01042e98daf0e3e0e048484165801a374c2fd822b02c91a5e344873b1bd60f743508da10d2e00346e980f91bd61a2439d83f908761a846d0803d016a00ac42283dd047232746df89db029a034c2c284c10d6a1764307861106ca38441c08daf0a8e439c868c1f71629276e0068dd304560cfc14082b31c160aec2fd888517160912350c68909e713cc07f40f99bd61a243508da109e603e2350c00d1ba61cec1ee8689045600f405d86a10d6e1c343828e0b1c1e17ec88e46a1801a374c01e88450e760f743448239193a1ea434b86a10d6a179c2f4867706ca165c1c083830b5e36bc70890e721a22c52350c8450e760f743448239001a374c11585d90be60d941b58381049236bc43690d1128a22b42054697817600346e9803d04561c3438286a10d2e382c70789db223b19c41608885128a21b40b2c249048a059488e513189be139c2cb49db801a374c64e86070bf6381470581670e1a1ad2422c00d1ba605bc6d780410e760d7c1a9817502c600bc00c802707ba1a241158c9d21b6276c70690d12262384430788450f521e6c20588ad128a21b44208249030a181c2979132908b00346e9804104561d7c3c2852f1c1606142fd8845049224244385131801a374c020822b0c0a09244368945115a101a868c1f71b7e36840a982e501e9276e0b7800d21b636bc00c80270e760f743448dd3045618044ed886d128a248c45691211c221ebc20581f71b7e36840a990d101ee37ac2629106a23b0a1c6f05101817e383c1838daaa1cf327429785311c0a184488e4c15853609fa39dc689001a374c60a823921ce0d8c3948e1106c205bc6d7837d0e75439e1d18de1072a305411c800d1ba644ec70890e702de36bc86d8041226200346e9822b0bf618841439101049144ee89d91539256382a8a5c7870f7144ee0068dd3074637841ca8621050e2924880c8691292440288fc16f009e0652221c4431c2544060068dd304564402134c00d1ba608ac64e8473219e382c310828704d130560068dd30706384430283811b5e01041b58689047208ac1248869129221d4440913b182a447c1b4839507420e8c7008de1229a37ac063914b0cfe454617c8e0f1b561894032826ea29b0f8415e82bb0b96)))) (q (q (ReplayFast.packedGroup 6 0x24e44714b8f8f2a1f725c6c08703892e260be81c2970f036c725492b8b6e105c4954b85900216ac2df45438322150a5c1c52b0b2d2d3e043800495f31e5c3dd4ae58f1a21d2557c087038124ae3c6892b213529fe20d909e94f316bc2a14a61822a42da524c5890b2a1efa460c52721f1219e45b886690f716a42de470d95f22e244038b8907ae2abc1e18b85034a21ec5c88761079a2e0c2da870d118210f41108b4f082e077c829909b06e2276e43089d9873a22964a388a491832e241e68b830e1a3df4427838f11822e324a7c9471095250639c86b4927b1d9c3b185f092570fd443a49298f361eea1b9c42d06e521ee43d8af892371e7c3ce85f0922f14ac3ce873090f72e2420e8b8707fe21ea2a2c5270a89245629385ad0a8524462938542920f117c29f48ed8a4e14fa460c739171d22be1d98848816742940e140b18162005405945d18caa17423bbc6270c121dda386c70d171122a636b86db0be12276043849491331d1c3aa85f08e7f1b4c3ed470d95f21cfc5c8841d170e0ffc201870c912f06dc109473f95f21cfc5c3889707fe2e0a44bc73f170e2be43a88403171d1cfe39f8b888d6b15b429286b4910722dc454473f95f21cfc1c78b8f080a21ee1e68b8290db25644ab473f90f62d3c4368b8d0e6616d40ef859f0a4a089c39f822514c22abc2b681a30a6e23ac4768951128e217c424885703fa0714440c12903f121ee43d8221171121ee43d909f036e2e240d881ed042a201c223870505f20fca43dc41b171121d62da8761082e1f1a436c74f171e1d5c5c1840515f1219621481b7213d213e2d38814908b11f4255483192a2253a40ac8070b7d203606d868d1c911cfe0be83d7155d1cee475871f92a22322386cb830ea22e3a365c94711d91ad629b81c30d2f23ac4a888488d1310bc3ee441d8f421d943f8841d0fb917463b286490be21e7c36587da8b93149c3a9867b0be1170e3a1874d0be1110e48588648767254442a438f8b561fe42df43738356427a1a2c47909290916022824485ef16b422f8540847b12fc85640ff8c6e18d42b44007846a18dc2e8400581fe001c6f9805d1bf600346e9822b047a00146f0892b1c160a441d9886910d625244a58881112e223c1a2834d001e446c17b4345847a001c6f9800d1ba624ac7058291076621ac4a5888f10d2252444080051bc203fc11585cf057a0bde6f5830d102909a616485f084cf242c4274005800e37cc0068dd3050601746fd80051c020e5c07f822b076621a44a48875112e099c0058348847f133c434423d80ba24546fd40ff800a0046700805d07be37ea003c0051c0201746fd83df00ba37ec8908e110e4600346e9860506e608ac64e823d1bd6001c6f0823506020bfc07f8e0f1b5602fc1618885128a226c488834b069a0e5400885d30c3a187c60a8e0b00f201dc3bf8568800f08f46f5805d1bf644847088723001a374c1b980051c0208ac1cb834b113a24b443d8887047e36ac1838e0f0ce21894003423f817e019413482c2847b01746fd91211c221c8c0068dd306e60014700822b05f20bd417d8dab1bc2383c1cb80650c4a0d2c875826e81ff0bd41808a791bd5001e13780090585001600380051bd5001e2e1800d1ba60bdc1848df305063782002c5c3001a374c1158005128a221407f8df30506378418b8315088500162e1805d1bf600346e9886d122208f400282fd060a378470782870ce21894705891b04560dcc39180070491001611e889b10da170c0068dd3045637cc14182911bc2382c18b83151c1e36ac205888b116a24a40028e0d21321ebc48d400580ba37ec0068dd3045608fc70883730e460924002838e847f00346e9822b068a203211ec89b1026170c02e8dfb001a374c11585c7047a08fc6d78169071f0f8c1a6423f801a374c3028e110c0238343038e050b8608fc2e485c50456015c29e90c3098a13946d080bb057e2224484883101be1a246f982fd060637846d5806500260e3c0b1819c8d13170c0068dd3050604ac8a78de08b8701746fd800d1ba608ac3448de106120c5c18a8deb1c1e36ac2058885128a21b42e1468980ba37ec0068dd306da1a246f5800d1ba60ecc1f788691b56252418d8c9e800f001c2e9468980ba37ec1888e0f0c4a241c43a894910d201746fd800d1ba6170e1b683b285a719e406382df05a511d61968ae510d503fe1828a79001a374c115830308e903ee07d801701fd13ce48b886c876b08e439683b5186209fa23ac1651b55110e7078dab081719c40b243b3801a374c11583b287df019411583ef04d6170c2e5824307ce05921f7c22b10ea21dc4a4894b10d2220c12185c502c90ece1218a490482180470883451c190b060388568848f24b44574165817e0afa07cc3b50ad10176344844301f20e8c6f083a11c020e54344805d02ca37ac0068dd30456091c434894910ea0bec8a84247801a374c6d7804121b608ac4ec4165801a374c6d7804121b608ac279894910d2276202ec0f9074637841d08e01072a1a240068dd3045601740b282d905ca37ac6d084f312920eca0b2cc9d0d121cec02e82c11c0a0fbc6f580f9074637841d08e01072a00346e9822b09e625244348247081605943028898848f00346e9803d1b42139412343ef80ae184422683ef07e219e40b386b908ea430c35a85af0e1e) (ReplayFast.packedGroup 6 0x24c04d894717d21adc34685a70fde087c5f98b5f03be24ac5e98769129625242898beb047a14fc4a8c1b300612526811894920cd252e3c084a311d925261488fb3077e096a4a3c5ad08be241c27684eb0c1e12e435944c197de2c448af8bf10b4a0cfc29389d313aa169c3f7821f17e62d7c0ef892b17a61da44a3865b0c9e1e0448888ed08ce433c20181b903662f6c0ca803121920d3c0f887310b2e13042f84947895612b4422847708a6117c5f58be909621b0c289868d09a613f44a2c8df11a524e602b819c8b931d142e4492f86de43da29ac8030a6924b611791109243149485f45d18fda1742122c607048924762fa914282cb08b40b243e98bfe0fa2489c2891ba9242e118911492130a3486c4905845e4462481c22f225d240610e90b8840316dc100434b84620d2a1a6c23106990d26118834884d708b4135426f845a09ba15fc22f057d0aee11782ba857b08bc15e42c3845e0b0a22cc44908b1116e224845a88bb112422e42438456090a124c22b049113fe2d984fe8a6f149429b45338a4a14ca3e3c5b50f8d07f62db81fc840716dc10147c98b6a1f223e2c5b50f891f362da87cc8a0b16cc28245038b66140a27ec5b309f914062d98500848308ac12048f9921623e2409c90b1025233648588cc802725140094841928a210245dc94b117521ae4a5886a91ff252c49048d99272236241ec939107923164a388c491a3254446848d592a2235247bc95911ed22d645a892e91fb22d448e48c3916a230a23dc90908f520de4848836904f24244134843925a210a405c949101520d64a488348ba7244c2e945819206160247dc9010b0123e6482858091ef23f42c048d191fe16022adc8f90ab5231647b855a902723ec2ad44b591a212d223dc8c508f5004e4098012a1331e4c0f3909884db1884116826ca2df069c0ffc5b703fd0e961c1872902e60e941b249078b5a241a8b6c1ab04251f2e2da87ca876b18d41da425d80860972205c22f0815098e119826284c308cc130446d889a11b2239c44d08e51cc6295873082ef14b40bb425f8466097a12dc23304b509fe11a827e8a8f149c2a345418a4e1502261c451098511be226846ea29f03148464471889a11c2243c44f090d0d9e11c836686d308e41b4436584720d921b0c23906c10d8e11c8362a12308e48484e498852392285dc79521751fae20f87ea922f1dac48b42d3846e0b4a8a2c04d015d443602684eaa13706dc21982189ec311fc2b44bed88aa1252475c4b709dd217602380a88a7f11f42b445358b4e149c3c0877b0a7e4354305914e867f457c5f88bed067e14d45f79171157621743f78bf3080a2f0c47583bf17a52e2603e8453094d255e250856891d71e342da856d034a1d845c4884712b2255c57287c516be1af4361915717d521765f69171157605f42b6915f067e14d45f890ab0b8222f410f8b5f0b76161c0d181df080a070c5e18847077e25645e9885d1ec11cee2988d4e8a6b2fb45f888030cc21cec55d8bf10b4a14d40d28bd3077e45d229ac17d0ada149435a8b890e6621243c489510ac623ac25284530a693d862db8de521362fcc20790a4917b2fbc8af916f0e19215640185c08e831d0445e433f97da2f9c2b5852522be2fc42d2870d22e22aec0be808b228a2fbc31e8f61221a254442a88eb11fe14d4229845517d216a485587ef17e616d43c6916d03be2d7c10f8a71067e02c419585231be545b62c081f9095e0354275510d919221240e08557034612645af852322193d863868be717de18f45f68bf113aa3d8443d8be8a28b200c855914508aa2fa28a2c08b0ad6149429a88eb12a221240df4f61898a1a3422a86b71ede45b47b048cb83be24aa37ec6fd228a232a46dc90b11b545de4788954a2eb10145e1471f88f2239424a871f11a945ce3b287ed0d1145c68af8bf10e77101439d46898f421a2239dc3d31785124e39d8492a2df29c419f832b14e22fbc5f88be90d6e03ec34680db1cc145b6305846ca2d712dc2d484e8a2d316dc0d181fe8f331e643cb85f0a2cf251c46551658be2170c8b1c7630f1122de2b781c490b722dc42d51018b5644023f3c7e70f2a1cfa8b0c5ab0ffa16fa44dc9451135457e2d587f90b7545763c985b508261d843e3515b81aa13628acc8df118d03be0778030a2af048c85751558a4a14d28a9c21d0b7d45460be86b4a29f18ac334514d88f212626fdc5a31bf545164a38934a277088c2de48198026242440c51338c1217c2896c1f10976165a890c0850389447653b80db17f52f5653680db17a937962db8417213523c648588f09baf385c6eb82871bc9237e4ac88de838f1e6c3a887ba837f071c2a681bea21b087c53851018ffa16ea87cc21d06e543ae436893094f3149c53c49078a4e241a86dc0db0a2a04fa17bc52705ed24de49c8936a1871d9c3248788a1771f94852c7650fb929e63a78a78a14737bc7e782851f25427e2b68b888a87149c2a15099882a2e3e2da8b8e9097168c06d884b217607e2829c193031600c2724c1b71c0f07b410c4dfb81b607e26f0c4b70b2d374e1d183929b57167c0be81a30d692e3e85181fe8fd71dc43f58b8e9b43161c2c483f6912f162444b4c9f8a4a115429948a192b2228264ec6d7182930c623c88f592b223d42ad4c158ed61dbc2f84bcd8afe21d25c8c95f11c7)) (q (ReplayFast.packedGroup 6 0x6fa0ccc19f003206625aec123216d25264a48860963319842524941834a250255cc405079a2f2a52ec941179d23ce54d810b11e6457c1108b6314ba30040ef8bff12560f0c5eb4a5d97fe10745f048f382162a6c1e18a5c9103068c0ef856d02fa167c5af853711d223cc86e885b110207f252ed15f14b92ade2b5911094ef200453ac5ab0b7529761108a5d156e2aac0ef8ac512562b1c537c41d157129b62b6841d177d29ae53a8a77083a100c5374a5d8442089c535880713aa42ac52e8b650dc61adc07d919716c127562b6817d0b3e077c0d18a6d03f2275442b4a6d83be29b406d8b19125642ac5fc4b19a1562f52536ca75125629b2535c227223a2c64403856d0442089c3b28bd9079a2d745358bbf08062d92535c56d14ea46b45354b5d8ada2d745df8a6e97b323a486e8bdf08062d948e18bd897bf2d745e88a6f03be068c0fe810317bd44763718807083a301485586b7223a03ec8f38bfa97cb20645f2522380a203d2910c0cd0061487e4a786b2a43b12dc091850ea4370f0c55b52198d1a13625f2c6bf0ba5275e33c89d697932ffc20283cd17912f862018be09573100c55c4b19980a100c5f24a9b8216088454d8b1522be2c628fcc6d50e352c6658c8ae8a32746542814b19963216740d183cd23f2464c58652178b0a16ea90ac06d10b946be026914897c702240a04bc188a613aa5dfc1a3079a0f545e08bbf0e1a2f6404291ae9783068c1e683d50e1a02140e2884721ba470c5f191af1781484e1fa87ca97bf470c5ef921188461b7c3f0520f8c4e246a906c27900612f364ae8bcca4170144131409f812e027c018465f8ca6197c2f852098c1e481e33985f0a40b10f485d52038ba6439c22c51bf820646fc280520185a20fe28ffc10303f946ee0f391baa3fb09248fdc8c310e53b5680f85311da947e65868739163147de3088470a3eb11540c089209bcb077c6f2455390ce154c0fe51f383be07fa8f8c4870ad12fae0d38bea8a6714cc87b84daa3df251426c48db91b625828f6c1eb022e08428e2d1c503f947ae24281212169436e86d91e98dd213628f3c68d1ced47963d087e2a3c711f428351e18ec61cc28efc05308dd47762c984eea3b7040c10051d988f229c28ebc4730c2213ba8eac21923a7045c08e8030a35346a43df517184e601ea3f2c7e50f2a2c463b287da8217042c8b88b10a3a30d6c39851cf8412165a8e6c761219d472e32e85f0a39318648a451c79eca3c5c1438f04a38b155c27f51c38822079c8b751c18d86140c2808557237f15f40fe51bd90da237c3c686c30f8a155428146d78db61b5c2e1413d876607e2040c0810279462e06d918aa37710548b451b980a611c28dbc72f212145de8bb87b0a36b16d40d28761102625843e251b389fa2e443e251b18ace084a5afcb5f0a6d46be0bf8b5f235b16740bf87390a6d46ae3a788eca353164427851a7809a02aa8d2c75308ca23b28bfd17f213d468e333865d08e12fae0f38beaa34301a405551978d1a465a8cfc0ab233b00840ca519b886e46663d087dca32f036c73b519591c6218a8c9c17f0d6946463c687c4a31f06c42b4518d809a011c276410ba2be042a8c5c5a3076623540fc857d09a946262bd87c4a30f0b3c1fc5185a1ba21b45e6cbcd1bc9460e33685f50c821a448c0c8ff12312fc602480aa82172c440858bf0867f009c0ca410b867e042a8bfc7c112c545f602384eaa28b105c8a28874a2f711e427f5179824614228bac4b90b2d25460dc8950a28b25842218202a287200c2dd512f822a142a88cc1a303be07f288ac6d50a15444622a915509a643de46c88ee8927166c22a849322a923e647c8960903f13f437c881f127543660d88030a19f1e343e350bf8d1a1bea85cc0d30061375630a847097e71af45f7c4b70a0d2fae3c98411171d2fa625884fe97cf17ec8474bdb836205da5e9c7710fb92f0e37284fc96bf1a5c0e04abb80b218641314a71896213f24eac94f0385274e0e0894b8d2e455219fc405067d25264a7909e917b1b0c27e46b3834a427a29ac66709590cfe1e88bc28027004c41642f788fa1292085c10b14e22c4419f82f70a7e200c5f788bd0a46146c5f38beb08be241c23e878109490bde588833f0b4e1c3455d810b14e2021429f8803117a0014058894b08be0bdc252804900de02a2085c94902162c4419f84c1900614fa085c70d157613045f3808b16220cfc5f7810b0292053c29a85170a3a2fac5f490b50b5a12dc037914509d514d6588833f0a7e2c44260870d15762f9c045810b067e1acc3c08535015e012402685448a6b01ac29a46b38e1a13045f38bef0c7a2c448af8bf1067e1acc2d68be90d6e1a3483346b38e1a13045f38b111576022c085833f0a4e457c5f887ef043e2fcc5af81df12562f4c3b486b3015e2566024804d0a811ace0dc814d80de15a2085c70d17ce2fbc31e833f22be2fc400285170a3a2fac5f485ad043e2d7c0ef814d0d6616ec2d689d313aa1fbc5f9892b17a61e0429a88ed0aca06e40d9846b216a042c01846b38b5a37d437786f51c2e385433986b30c1e094623488ec829b16b425b8153029a13bc275850b08d20942260c4c112932c4435d833e928f1df42b444c196220cfc260853f8b4e16ea260c80316220cfc293915f17e21c344e989d517de13040a4814f02aa) (q (ReplayFast.packedGroup 6 0x12d290ac615258d0a7614e9214839701ac0e540fd818e03f2122c22b04890fa601f83e8843706ac10d4425844210928d8c6c324521f2285dc50d0a1612148d84a7f844a047a10dc21b14fd3fae037849f090d279621190ba93c71d443dc49dd93ca277434689e29f7b256c41887b091b7144c46d4f898b4e23b26ebc451089e04542844dcb9b96375c14682931f113e663d385969f0f419c81086e920d1378e153825e9b97385c7f582851f79244e6e58f9912263e1c1478de2a5af10543e381ff8ab207fa1f5c3eb0b2d4b563cd87bca3b71e6c2cb4fd3882a476a7cccdcb1bea3e641428fd2963311342278b18a5a714a42278769035e15a2968ca0f08aa286a967c7ed16214b3692c86b10cea1f6a5e1c4790b4615bc22a817d22aa124c47488df178545de2ce91770a6d42fe29090bea5971af431d8714a593169c2a052c78a7a11ca962c2c504aa0ba28e5c65123954b0e43389630f911c8602986110e414b0636786cd0be12d4e5a98ba0a57f0bd431c52bd847208dc1fd52bb8d0a17c2484c22d121108fe11f834ca42b054490a52b98ce60c8291fc051247d4ade306805104bd4ad61f3839aa5670f4438652b18ce20af2957c72306994ab601e9296a557079c8b4528d8c1a0abc025825e85470a8c94652a9899a2c4a953c08f104e21c2952c53116914a8e0fb853116294a1e3029286a50b0b241639295250a09fa950c31d0c661b8294fc2c700614a765948b3108262d2a94dc63304fd326e01d8c9aa53300f405b92979586092294ac5e304fa00c2949c62d04fd4a46036806906414836163920ca5034a045c0528f882a30d2487c5ff121d4a36316928b80da09fa944c66f057d4a1e01e8248916343f445846ab89f21aaa5f5c76117d52b0e56180dca50b00942f85283882e104c5b8527180c249c2940c41118b949fe05f82bea4fb1244320527b8ce20afa7a6c5fb0dda187c7a68242a4f3049c07b527780da00c25a9c41516a549d6032826aa4e721e413552718c4a09aa937c6e324b149b634f85f0a4d7030c092526980ca1884135526786fe0fea932c40f07f1498e5dc926188062e9a43fc64111fa21fa1cdc03d04810e661cd85590731072e0e58ac0a4bf00f4847525b80ca496a92ec3311056037a92dc621066244a41354a33844621ea518ca33146200c2919c047028a48ca92cc6730d61495e03581cb248946ae2d791aaa4ab128c305804d08e5494e29b90bd1bf514ce2b58532a4a318243078788a24b17d4892524f809a182c2518470a49b3ddc79d86f31ee103f616d805101f9492e0a784eaa4930da41c94f818b5e16c48a44ddd83ae06526e7c01b005203d26e5cdcf05220a2c14a8dca9b9f373c14982871bb9373e7c08dcea48f006407b5245809202ba921c1d70331490600a8021032d48fe309825e9f270a1c1458f929ff30f8c7fc523d81b6050a91dc22517093e061468f80a473009c0ce5237809e067208fc5a70b7d046608f8119006148d60299233818603da918c23504660ada917c05500b21502916c64d0d9e1c6a09ec13d10bd48ae42f80db0b4604f2914c57b09f9236e25886c309b2236c3e252278b4e486647692191221489634e87bca4372444476816f2433015c0ca52138b0e16241fc51fb858a0baa8f3c417242637928dbc6a9036a08648638593090a14220dac565036a14248d8c4bf006146b6286850b0aca164c10c51978a42036c72f5151809e014c2a0511d87f246dc1f9511184e60c72862c213042e08540da90c4993b30543f047df82120434018426380a2098a259c521243111ee3ee8c9d0fbd018e2ba84b1096623d42e9806308f543663d784d8a16f17641b14f4d8c8223f44394eb59e5e0f8c7904c318b2213a2602c1ed0429043e242810f0a111a862fd908f0d4209aa563cc0506de2b1a602ceb506ee3c02109c1e90362084a601d1fb08b12f6e0f48bda8d6b05ec35a4c01858a0bba5ffc37107392ff62d886af0f792fe60f4859697c3011c07b4bdf896214025ecc6a50f792b160bf8ac497af0b141f94bd583de0d9235ac59f0d692f3e3978364979706d486c48bd8a3a12c423c88bc978714742588bc322212f260be856d03be02ca212c7f50b7e16242c38425236210943ee4bbf8b6630c25c4c17d1d852d962cf81a522a12d8e0ef916896b711dc5c4494182fe25025acc4230fc114ce2cd84550a652b1e1b68eae958b167435a40b3834e02cc8b74ac3971620b2560c16b03752afe35282ea957b068c05991688c5718ac31485689573142418d850694df235426c44f389e61032536ca6f06e229b2131c61305ce098a537ca6f1e992aae22a9154928316744a04a9b817e0aea537c36d1e1529b61bc8f0094d710648584a5d858a0ba24ecc2cd0be1220e441896293ab1d844ec895c91e738946d281351d0506fe0858a9b11e606fc5fe9101179120260bd81c2837f23cc54d810b044206fc5618aab1012457c5624809a436069c0ef85b71012167c29290ab157e29bc563878d082e37943b0885f10c2110c4688961095e12c43e68ac10d7a141c23b847d118a15ac55e41bf821608841138a9b11e606fc880810b14ba0f0c0be859f13aa2d945ad8941079a2d624eac80913a929761e183cd02fa167c52e8b6516b625045ac4a5d82fa167c0d18a6b14da297460241bf9572457c601419f810a) (ReplayFast.packedGroup 6 0x13629c4c2250b7d22fe46f90dd03be4e2222ec8bf08b9060e0b48182a7df0a141478fd89f4b4fbc766836f1f494fbe1bb836d1db14fb61c49090a7d71bb43799086a7af1b0c9eb53e994e6098430684a8a7cf4c14177825aa7cb012c9f1c60d04c14f86296852703394f7e9ef90310dd640a29efc6ef0dda41b2989c72906c50e461c89312917717d431084910de2190243bc5f91212116445d8876a7bb076405453dba0a623029ecc1031d454f5e46f886d0a014f5601d81f701b94bde1c692f6a4bf0a4492f53d383ee2c4a9e8c0ff23e14f3e3ca85ab0fd21eea9e6c33b25821c528c4c16d0329436e293852b0ebd15fe33380a71089140628185010aaa46222abc359074600c412682b68a0b044c983821f0b0a162428485650421080610182010aae15642be857f0a0a2e443e648e78962145408185a301b6077c0fe88e710be218c46a883d21b54f2e00c801506ca178413f53c98b5e1d3c49453c78fde16fa9e2c17d157927c61e489f0a7871d9490850df9236437a9e0c65b0c9e246a9dfcc55082a31f29decc5d0d8631628dfc8df21ba46fa9ddc071158109463a98250a60f087c2de51d18eda4742555c4dd260d26ae2b58aaa8ae705144d540638ae6018a942c2352509494e2cf9252836b06c40da51f58ad647d25afc56d16bd1c7e288871e9787144c5e153b98aaa1f329dbc66709514ed61c392d78e521d7a827c1e710da43743c992d6a09b413c82686e520952e3e0d38b8e91cf040c4738500a7671a9c27753b188fe12929d7c6dd0a1d479621791e4a75b1b4c96741ffa1ba21b43e487cb0afe07fa9d5c2ef260a0ba29d4c60f0ebd4e9e162833905dd4e9671681351d2d4e8e3e5855523614e863c687c8a73f0b3c069539d908e07125c7c761171d4e6e33084ac8ba71cd439b85d2a28b040c8a253998a62405232bc6572731225644a8330a733192c2f853978976034a9cac4b70a154e4e35787be917f210c45f53918a5a14ac1b4446b88d615028e0c10323814e3e3d79072a5d7046c9754919917624628dfc103237e155c281538d811212629c5c4b723c52e0e2f890c917054e2625891c582064712705ce0b1f620a147ef5387890615a29c2cc1f07fe31529c1c3e31e51461e0679186831306a40c481daa7031b0c59c537f82fa14da9bec01b005a06529bdc4c7132d3c7e30891489e1b3c341418f1ea6f305bc9bbc05503394dd6891826aa6e71804121521580ae4852492c24712494bc621392f0a5bb062496e534586720b1418e4a5d867229721a7c34f26894dc612982e8a5b70a2493841b9812606e496d536f847208dc1f9536d87fe316a9b5c1f71c954da65a08405184d4d9e2028c20892b11e42888494a6cb0c8c9b1c07304fd4d86308860f11d94d7e0278196a6bb14747ae48e791ce219c0fe535b8b0e1cfa8fdc24b23f54d662018c52a6af2cd49aac40318a14d4e23584ea858301d4160535180d200c2568c1a3034e2b429a7c0db08aa248296ec1ef25b9475e8eb84eaa69b16148565187a30e00c209fc13f04014d2e3a58730a69317ec1245347885e2f5a2e3c34d0b8e09227e9c1e71fa54d162138bd6a687425c2615329a2a203da991c4d326461ec23edc46712b24544917805a8da34ca436885850b0e141c2b187daa3b314448ec50df9152437a234c4691f114d0615a8f6485a312e41688684a67f068c0fe4dc99e7e37241478f0ca67b0b14176533b858a484a947c417251d1dce3b98f60a32b040c25891948ee31db42b4442b8ee210ac8f253398c2211b299bc87910594cc613882b6a2b70bac174868722b54656101919526611a0e34184c2a66b1454472533380fa4cba998c51509fd154e47088e70aa62342997c47d094d43be22790ee8ffb1ff45ec41419072050244ec51f11394cb68a88570a1bf1dc421a87e2827f437c09f532b866a042a994c7f30b754c9e2db84b10206145497281fd0a9e4c96468885ea647114c3998f88a6431e343c78c5ca2df12c44cb40b3834602cc8b7931f86de276a98ec05125ed4c6e2c5850ea63303fc13f53018baa4c027ccc5ed0bd211447cc531788aa41528e4c05923914c561c5931380aa0982988c16f06cd15c64608dd52591136e119823705d1135e26b857109b54c3e086827306414c3612582e8a6174c1c30885970f4a1ac2984c16f07020d92983c6110cee1ac2982c61304c14c0e33c86b0a603177c35852ff84e60ada5e9c0690151107e3fa841f17a51ade17386b693a3274420352fd85ca1ada97dc27106394be62ec85e70d614bde30b8260979b21845e652f5890a143a979c7950f794bc61628322a5df1b5489752ed858a0c7a975c12100614ba634c85f0a41b0c949068322a5cf0fcc1d1831ea133068c84c52e58962040c0fe919509fd4b8e8388ee50a62415a326c64d0cb2246a6c5cd4d1b061bb46c552e1889e14a42b452df81ce03b401852db821a09e496d52dd86a606a40bb52db890201ea96cc4ab094e26b63059148935701a402380ac932f14942cd88d0932b26ac4d680308d17265c4ca803088af1474345845709a527264e489cb006130162168c04a58f08542c485bea52b06dc21982169557166c55545e58bca08d411b85eb0dc20c7a7a6c2911e99496e145925a958b1ce45624809834a20228a2c1a72289124e2b58492a45308d494a44b58896))))) (q (q (q (ReplayFast.packedGroup 6 0x4bdaa2ac2eb0e02244a8acc12b1b31236697b878887df0a0c1f744ff9b6e0f8c6dd449588f21154258849522b213fa26ac8d909a942de85b8260a8a71b0c547488388261d84441915ca8a3087c1c75449843e43ca979c7e925e543be25584ad08c643ba84ec59309d1220e441909c8fe71d5c2a246d18fe61b4284ec1a5213906460c88856a86f042ca248807044a50daa27c75711814e8e43688df0d86146c9d1544d91a61362100c6c30a02040c100544b82463012a24d4290215511e36194458d1a421aa21c17d13554f4610f8854a32711e43618103232647fa557c56f155d46be30a91aea28f451c9e853ed8e524fb28cfc049233d5106061908c915f22bc84f543f804a00bc0dd92e08a6f15ac29b520f8eca171490787dc916f022c45b471f88aa1c7a77dcefb05223c62a1ec28f1df550ee1488f82a873088c42a54378b76169c0df53c583be15b49e240b3882e1d840595121834a4482727cd9d1c9e0a3c72d4141820646fc0a0543584461702059c1e701652af60ef8abca867182c8dc51098086442212dc0550716096aa17c06b03a202a2957c169255d378e0258de2a84f158c3c454218bce1d7aa0fc48901554e3e2988043103705a4391837510354dfe029932ea5ab474c8635295866a0ba25ecce0f091e4162280c86712c6218c47181030d8614022a5d21723c507162a581c4959f2b3c4d547ff8ffe2f62929c111252946665e58568a3171e4c3e451558eca1fb42e887889897312c6a64c4d8dd21bcc6c24c4b8f5e353a624c5b10d5e4b52620c17d22a907f60fe942918812b3e47488df23b107f656781fc96df1fbc3b291989657089c40a4acf844e3102541d38f20f108562ca82149103167c9bf41fd83fa2a0ca108acf16563104403942b0a7e2dbc4408c4c838f16ac0e34c4782fa15b49294bf1900e42aa44ec5a710b316f422285ba8fb7064c3ed48578eae24521a2c01f01ed07f65419421159e215c0438c4700fa507c44e8b6f0e6607f4624887b285e42aa0fecb2b03be508456780db03fa31340be856d124250b42298853265e22fc62541fd9656036c2d181df28422b3c0d18f891182114c0bc918b1bf6217c42c834503fa2364625810109aa12bc8564857a83e2cac44e8b6f03be508456781a30e662a0ca198c4d17e231242d180db1f1223042298179231637ec42f88c910b20d140fe88d91896040426a8857095e14225f8ca83113a2dbca198c4d28422b3c0d18733120e311c2b78bf1038205e4a134bf1950622745b7941f2866313439989071656077ca108acf0346211c86e91ff03fa312c08090b5118212145f88004a8672cac0ef9421159e068c2cf817d0ada0704423884921ba0ecc32391ff285a37ec8aa8c4b01aa312422984b7286316a4275541f965622745b781df28422b3c0d187331506507ca188c4d02fa15b40e08847109243741d981fd025a50b2a18c89d2842169c2de85bb285f201c114541f9656077ca108acf0346021c09b8131188e07f442f83b3285a31344838c49283e2302a16c59f02fa07e2a15c2212853201c2e054278e662452605c221170922766058c410442213a42bd421159e11dc23e8c470ade22721a2c85911b2215c8b39421159e2cac8cd8c49120e311c2b780870a320d128cdc5a301b64cd2605cc4d18163102627c7650fde466a605c221102a16ac6278739181550962d78596a8371d3ca0d4c0b879a302aa11c7570a8550861eb8c40a83f05e46fd47e58c5619a236bc6d70fc946a622a9014a1e7044460250e18ebe1e227fdc5b10d5e46a21c8c61707212a6e0f687a108620fe2135c6250ce209aa2e5c3e30e460dc48798a9a82cb448c87a90e10b960592705cffb1f0a0a347054ffb84760a4c7054deb9ff6123c6f547f78d4a1fdc96a541d8c121ac2389c5d10e25506e08f81d511815066174810aa82f474c187821287fb08e411b83fca82b06ac1084fcf9c7a04a46dc4f939f263f3a9a1d3430b2d504e13f81d101fd4a5e3009296a82308d411b8320a81f15b40ef81811579429e042856d214e4aaa0f5c1eb042147f602291fd08b150362d886af2151502e10e85c0a81317c4864874706aa478248cc2a12525190e48c8642a80f501c7d985ff1f59501e303860120ad2a5e361851b0f1a42fc4988a8f91be21b45388a7d8aaa1f1252cca5922be2a5a52cca59151e101453e4a8f879a2a3a967c1ed259d501635287f713c51f1e4ad87c68d131d943f78688a80745d42f854018e664f3a967c42d216517462e8879d259d4ffe181831b0e35206640c88888ae3169c4ac8570a40703ac07980308b9f112490145c58eca1f8211fc5c50b9e08fc12452bb8a5214ac2c5858d257549fe337927ea7fb0ebc7d14cff99fe15a22e3c8851716226c2e353fb8bbe19a29e5d3cb04c13c961ef83e31e494fe633782c2a7ef18b47d153f58f0e3cfa7d1c00704fe01dc2b44ed7803e005c0564ecb85ba4a32762cec506ee0de41b68ed69d8b3b141b7837b1f453b1676283711d951c960968e3c84571c94396839281af0df4115860301ae092222ec45d0309035e298844910d221bc438880b1086439c0c280d704b94fce00b82c704bd09ae1358009057d48d691a9233094d080e0d38202971b15bc5c653f183d2084245ec68d09621694361878d0b6a11e445e91b311c2154446a88d103ea) (ReplayFast.packedGroup 6 0x10744da81df0d9615545018b1914720894517847925ca25e411388548aab1404406841d0aaa1b2e0d081a7135227da2aac80d083a14044da8807023e1fac00e802f005600942aa8b2b271204944bc898f1386040c4bd81971cf9155652685a91472239c75f89788a03203428085550d9617b401783c3079a10f41b28da08d9750a42aa4225900e113400e844f004a170411382250d9612944fa84a68d971b2c51e851914551b2e28a851112e1155628085a90fd6283c2aa85130a22288c58c8a0a8aab14042d38a1b0a4a16644d181df0fd616cc2d58a270f1a16a450784b111f61b2c4cb895b11c2155451188031632213c505943925a215ac62089828aab1b0c5388555232114063e1811f0fd617a401585e3004a21642dd880314461b843618501024a25bc081851b1d451406280913b12cd14062268451089e144c28b85bd141e140450549678d8628c44c189a30a5e0074017817d032e3b9a427c7eb12de040c012811f00560494226884f14062c6450592d11d3d213e3e187eb0bd2178c51186e10d863ab2406c41f13fe201c2dd899b0b56281c20289e68fef114429485ab23b5140692584a68403146c100441b8b561fda10dc51b0a01047e50487eb0bd2178c2ed811f13da088421288071816205437085a90d62086c4b9897912ee511c4ba421b803a00ac4f68221102a16a407b884f023e107c017841b140a28d44d78a410436036c4c5819702fa38c220dc9ed1816176c2f4811f044220542d486b1003a00ac07b8425083628fc4da880d149d106e00e802b044220542d480f7100e107c3f586c3083628045c3899a8837302c2ed85e9044220542d486b10bc6109437094610836259c4ee8f7693db107c4ff8a3b06e6260c08f8a230fd600742f4802f0bc6268c4e18a1b032e05f42168b6f14521b844f64a3b92de1fac08f8a230a360074017802b043a260c4e181971346286c0be8a3b215603dc50780db1c6d28ee51187eb0bd2178c3f78a290dc21b0c773411f889a007401580251006280c58c80f7285625bc5078a0b1346036c08f821d1306270c055808725a2367a08fc96f141e036c226811f25a2390a4b3c5e3004a0cdc4b392ec9413107c51d8a091452313c4ff4a09843e107c21290f3141128fe51c8425141d28ee10f887b27a2107c3f585e90bc61f0c3708a3b21e6280251dc21f071e176c2f4887b27a21ac48798a05140e27fc3618807288928de21392e693cf0f344f34a2d93821a344e549f58cce02a24f7c7831ed5272636187610f89265631e914c92f705ec4bd89ee8a8316bc226801d005e26542a049b39bfa0dbc6d849a78346429a4d2c2ad26292656476875b03292636044800493131134227807d010e4edc50549858eae241a4bfcf251e81140e08187930a36140a4bdc44d02f205f43f98a4492cf0f5413f47cd8eca1fc45ac47c7889a0074017802b004a27148d589c88d170c143ee441f930a107c1129428883f0074017802b004a107c4c289c30d1627144ca8c0b0806290a345c7eb083e26144c687c7098a00744e1802f032e00ac3458221044e264407b896902fa145406d8e348d17107c4c2801d005e00ac0128b850d16264420189c88d171fac20f8985100e2e144c687c7003a00bc226802b004a1094a3087cd0d1626d4209897b27a22c644b380ab134a115404384211bfd25ee4da89b3098a1fac2f485e30bb61b843589447135d1f365c28425147651842cd8525096216cc0f2817d132e23ec4ad86cb135625ec2018a4b149e27d436184130ec21f324bdcb19080628b23e3c4b1138616cc4c4897b12fa07942128c0b28c228ec4c7897f132e104c3b087c6931b107c4c28807215627044d38c0b080628da4c2c9a322be100c513441f8fd626148af8a3f083e2634201897a883f45a400e89c3005e065c01581fb07ba07cc40381e7089a14a420f8a3b1f324b842cc8b19142e25c452c896708aa05f4770441f900e07ec5c4841ea5c313142ed85e90d6200ac01781fb07ba07cc0f3852914763e642cc8a1712ee25d452c89670d1a05f477a5169900e3afe11385c0883f1d9420f943e947f289c2d981e70962260c51f885f237645a4514840f0eca1fbc3ee8b898b0e16ea51fc78f132e28c64e18a1a942f068c993498583ce07ec1ee87eb22be26140818a17140628c44c18a23144e068c28d878f23fe140c51487ef215528c62d48529005e00ac0f98f990eca0f0ca1f4a17946e100c4d34985803a00bc0158025142e26145078a3d100e047c0cb89a7171228c250bc1fb07ba14a4017802b0b52285a51eca0f044e25ca281c86712c6218c47186c3082a4ee42814a1783e6285c2dd4a3b8f261e3c5274a178fde3e62501c803215527ce3c986c30f9127b63618ebe93bf113400e802f005600944ca91ab1365270e226801d005e4b247c48757032926a63b492e08fd7285c3f583c313e5261e15793e48fd7261c4ef8a3b13520e541e689ed0ada25044048a3d108e302c86e89c30fd628fca07498787ae261a4efc44d235628f4a2f8757135223b42c385890806280c53589dea8c31da4a30545f889a46aca2f8a3ca8c306dc970545f93da10144d447eb883a1fac50191c313e548ae0ef922b23e528fe51f841713e551762c68568a5d31a8c974545b8c1e17c245ac8b5111551663f78788a76b185c9da54578556)) (q (ReplayFast.packedGroup 6 0x160c69d86f313ae21f460d8c29178a1ffc12790db18561ebc6a0487d8aba12aa411c1871a16098c4118d3d030e342c2c685270b060aac341823b14e635043df8ce11a6e1ebc2988c2e9047061c68582ab0e1d096e1a381871a16035412d8c9300960aac9f3425b81aa14ac29683671a660d1c0c38d0b1046347443e829712e201549d5825a92e3061c6858297068e34c406a8ce103ee2c3457d93ab052a00549498d3a9177149c296937690fb061c68582970e1d208e01a83471a6204d406a852b0a5a0d9c69981871a16149c411836f0e1e338402a819b87b2066a411c3471a620a2403e81871a16149c2ae887d104612ac88248239a7618841a38d310512018469b848f011e4dd441148b99a7601f40c38d0b0aba29cc69b84a9091e2e6243ec1871a16149c306887d055a1e1498a8d37173627dc6a0487d868e061c68582330a5614a429391c9220a2aec539865f0d3e0bba320c3471a620a2403081871a16149c136887d104e023c244848f220a34da1a3c1871a160a940c38d0b0b1e1634295852d068e0dfc1b3843b86ca0e841fc4347830e342c1a382e31a7a0b84658858b0a4e160c699843b07160e346708d4103ee1ebc4bc86408877061c68583471a661c3c2c6858f07f60b8c69e82e11962162c2c18a731a6e13c42688c1107be307421d8d348e1f061c685836f06e233841c88d40868f061c685870f068e061c1528d0a8e1f061c6858d410e1e0a940c3825b1a151c3e0c38d0b0a4e33841528bc71a6e14c43878d3b256e4344658470f99c2061c68582a5178e34dc298870f1926149c2ae863b091e12a45fa470fa86e061c685823b19c2012c15392f71a8216342c585270b060b841718cb11a7a1efc3d781f7169214c4320cd37053713bc8e4423b8096149c296838b03ae066a0c3c187117633820c3ca010536061c11d814919f10bb60268f1e8477061c02089ed1a7617ec1be824910e2439c176823b1a6e25c42458d3884770a6ca1b858f0b1614a4296804d0476347411a806d25be42e2176c339030f01044f68d3b0bf60df4124886922460a6c0c38d371172347411d82b10e1d08ee4f68d3b0c420a1c14d804d10e623f44349123286e08ec2938d3124ea332c17684730912190437b8d3885db177430889cb05d91c3e4f68d3b0c420a1c387927519951c3e14d804d0e1d22e614d804d053e01b44ff80a88c8317ec14386210c81061ea1b804113da34ec2fd837d049221c4873886f108621a4891829b047614c412e89710912061c14082b1053e34743109275199622e48d0804705d122e614d829f056227b411d88b919f1061e262852714b202c476b81bd030e036c5f08cb091770a6c02489c68e1f27fc5e94709891202c214dc29b192634c401b828f144e21cc47e85831a7216ec502828f0dee1244322429b992600dca1b8709140e0a04159829b144e34ec68e887110e6018441388fd1a72124445d899b1a7a0b946584709806e1b8c3878d3d0c02282469d8293144e21cc47e8d430e1234fc69c861f24f928262c187110b75281e19c8d43192600dc5038a09144f423c30285fb1a821e1469d4a099a72162c2ae886910e2448c4138a091996142402f813114ce29a428b808e94130c1c17f8d3f24e234724f3c62713cd0ce619c9436940f324c1498a058f0e34ea43bc48f10ed1c3e2c1870f0b7528066a087831a8527fe0ec8cf893ef14c467049f58e1a0f5408549ed8f0e350a4f3c52b0a52182490349dd85d206fa4ebc4911a7127362c585270b06475c23749c7938e33e24e5c0470a5214b40619350938f149c29681d3032d27162d684ee9383022458249bf8ada45da4dec4cd1add26e62b58c9e936f147c70249b598d2115464049af891247da4d4c5a90b5649621f6c67124e2445c15f43eb87da0faa4cdc035026e023a4c8c76d2279263e0b781969317123c706445b891e116a279c4f3049125f62b393fc81af010406b497b807a4a5a43bc03910ed2036022880c92f3180c9c749778ada31024bac2dd13ad071e3fc81c692e71d94a2c437586ea4aba440c56d110125c6301910892d3375c08f46838096515a225c2e7247d0346068868284a316b412840638896018a4b3d411241924a628d91c091f714a47cc48e78b362ada3fec5ab0ff9230e2d3932c9173076415b484f8f464742419c2ad25ed206e3d7881a8e8319bc05d88b921ce230c87a892710660b0c349840301c50fa62fc84d107d21bcc3a08694901b181c60182448fef41fc7e382931c411fae02984e5095647da3e3c601211d11ae2d6846a8d973b5481d46898d121b2c7cb828b1f611b2e143828320411a267ef8fd105223e122f1c5d72841155692685550dd21bb47b745559e721b9479b4501865e44a488144878912121a20fcf7b1eda1b9c7bc441d8ce20f8c15e4227866a47ea112d06d20e61b9483b41dda11641942988ef6823f107c226801d0bda00bc2ed811f044a26e42aa8991044e280c58c89c1137e07744e5841d138a11541e689b7033a1d7c39c81811dbd10764038a7f1385089e112811f0aaa107c4dc841d139a201c3f585e90bc6271c37086c32156271c40385e90bb6270428081dd9322201c3d4838f247616ac3fb89290f8e089c4be81dd0e66311c4b44555823e08944de45018d6228b48434225901a1404112868914510896280880d0fd6) (q (ReplayFast.packedGroup 6 0x361a030c03d00763372005c5270aba1332000c00b0472018405d80d50b1614ac2948583069233ac09c834b0ce6279c67686f7020a131427586110be218743198cdf05160cc492e8891000249ca082c00b047201841a4834b13ce33ac15c80d50a4e157408284cb19d2133678f9339009a12aa082cceb0472279c67686f7065204145fb870319e90d2e67580d50b0602ec15c83290b160bbc67784ef0cde133437a8cf517ee1c1c66d8ced0bea1a4448f90f527f20f841a5810a8b9b132c4de434981aa0ae41948349087f0bbca1b443d8f5e35fa1a4c00b05720dac1a4880f1aca0dfc19480d51b02340421f94188693002c03081f7017600ec09c80dd105a2e2c06a836b101e0d2421e86f7162e1c0c9a4837f1a3510f611c89e706d6359c1bf8d1504820a0c18b8d2686930ae4194810586fe0ba2005c061001602ec15c832901aa14ac2948ce503ee355c09c93d521fa224c082867306920ba412a82330be2279c3198d591a3e1bdc14583308693264c6b089e70e06356437b8b16820b355c06a858b0b06356c17784ef255101861a48105001602ec21e8d5d19ca347c93d803b03ee2214444887921fa4b6c9ea913f192a33f40938ccf00d2018221ec37f06910d2e21f8ce6869302ec1a48cdd1a3249ec44490fd27aa04e468943498652035415c810506d6002c1a582e90a4e0e0c1a4843d05060a441478d2d1a4e32440fb9255162a14c4691443d86d602ec295852d07361c3443483bb21ea0da41ee82ba869702ec6ae8d1f1a1a49ec14192b48693002c05d836b19ca33c493d837f0706221466e8cf317164a1a137c60504910416005836b04de04141ee892c820b07dc1b5880f007602ec0828d5d1aa649ec44490fd227e0c54667426f84de0ae42c7858d07f210640058ce505720ca406a837f283109be0058ce5020b14ac29683a306d1002e1f180d505720414194852b0a52149c0058cdf046a336c137863306960f2c0df834905d10d2e2958529021650641a4c255240e0bba137c3e3020a0d24662812b01760aec87a888d04de33c21a4c3e3020a02ec0058cdf0576336c87a888d00e60c6467882b906520354293826f024e04d4646806103b22772137c3330dda33b43c38cf4820b0dac49640659162101a005c3e306d624b41b583e301760aec442889b10f2002c1cb826505720ca4673806519e24b6c646810519b60764190820f0e1d01960328105887a336a032c36b07c602ec15d8885113621e4005839500ca049c09a812b191a331466d81d921f5002e1a4834b00161734137406587c60aec44488370b1a163c15c834107f60c6c6628065020a07ec21c87d719e91c3e0a482288d6f14ac29492088d2b18948814641851634522e3c88511360dd211fc23f0b8e0b0a206c3752226221c15d4347837a096a0c3c127025602b40348cc480c3012c15593dc806b061c68580350716103401a81871a160184125810a84db1b8c35b406184da061c685806100a2112c69e87af25ee3502136c347030e342c01a86410b0616341c687bf286e092c6a0837f1a6610346708527190209b40be89ff15c10d1e2068641068e34c401a81871a160dfc699858d0b1e0fec1c685830f7e50dc125870f1a6a09541198c930d2a34ec5dc82891a3a18b418b92ba8e1f0f7c62d469599260d1c698863b052a275c43e8bbc8c83103403081871a160b9c085440d881a338221dc9d1121510360308035030e342c2c7858d0a4e160c1bf838d07aa0f2c69983fb1a82112c69e87bf0f5e09b467c843d1a6a0f7c62f817d15a909b61a38d3100c2061c685844b1a7a1ebca1b85fd006a0dac2938979081a34dc45991c9103a1314078869514b60cac5844061806a0f34030419ba5b60a244b54061806a061c685806104a6042a030c5270a5a01840cb819a84b705245e9419b996233840fb8583006a0d1c69881871a16162c293838d1a82023469b91c9033649541558d3b1a7213bc5e386f70d4e2cf20cdc527030e342c6708cb103ee00d41bf8d33071a35040468d37239213143918169046200ec03083471a620dac1198c93026a0394416882911360d341ef8d3504b6066c67c425b868e34c46588c93026a332c02f80b71016056c4b2419b8a5214b410787df045102362988b3a80c30d1c6988cb1006a0dac0c38d0b037a0184670803b03ee0dfc1c68d331a8205a40c18723107e210c267882f104a0d3489f83df199634d44ff8c93026a4f540048315011a0a2468e4061806a061c1c58d0a806b14b4295858d0b1e00d421d83fa806b14ac29683671a6600d469a83df00c2208c64981871a1601441a38d3112e234ec43e829513ae2ea41ea8c5080c314b40c38d0b0a4e4ddc658852b0a5a0d9c69980351a6a0f7c67081f706de2c7201ac52b0a5a0d9c69983471a62061c685819b072a018465883a91a3a00d402580551926338414481f706de2c341268afa806b32c41a38d31030e342c9f38971055634ec6498135006a1902030cd331046324c0c38d0b04c634f40288395068e34c44b883a91a76347414a86f30bea275c030862110fe09b20cdc52b0a5a0d9c69981871a16149c12d8cb100a21ffc1b7870f033633823ffc52b0a5a0d9c699825b1962208c64981871a1601441a38d3112e234ec14a87ff117125c615693e28fff324c1a38d31030e342c1318d3d0b1a) (ReplayFast.packedGroup 6 0x37c15c81f7045a097c6b78527055a2c14298838d1b19097e26886e91ae108b6583824b162d037e0328013030603542c1858b0d6e13c411680df03ee33c46468cef0dd2097a14dc34701aa060c35b80df030f173414d8d6a81bf0abc02580d50b06060c2c586b709e2004c032822d03ee33c46778ce919b617fc082803f1246249c87690fd08b212240c38a6501be052405b8cc4868f03542c181830b161adc2788013068e323464c8ca303ee134411643478dc603540c186b704be17346b580d50d6e173414dc4d11af9097e06a85830306162c35b84f10026019411681f719e233bc12f8ce90bfe041212fc135103a2252116cb0304962c4a0c1c001006a0b7433c8013046e14ac29491cb0e19004e0328001006a15742af82810026060c144822d04be190416e8639251a32a464681f70f06101c653425f83060e6c141825d8f0e346a116c18305120a0c19480d50b16149c2c1822d19ba0e6c6478d1724aa13c468884d105e64f4a116c18305160a241168065000200d41bf838d04ba33b46c28d591b0e07dc31287230c0909762c1858d0f7e03542c586b709e2097c6468ca3194e07dc12e425f81aa160c2c586b709e216343df804b251a097c3c38d8e84bf08b412f8cf119d2339467986250cda11242ff81050e46243212fc2370a5214b401d81f704ba36446b985ff020a249c16390fd006244fc0348cd884bb08b43d785fd13622d142688d711aaa1894374866d0e46449a0c1c25f01aa162c293858308760a6c009843b1a52097c66f803b00ca34ac14080d506d6162c2c18d2309e217fc26881051246249c876884121fa097469681f7070e44fc0728b131a3e332409a8253030632441a38cf68877097c0098cdf0502019400080350a4e15742af82dd0c822f1c31c8d231a5e1c2c4ba87b5254634b212fc0130a4e3424148828f1a4e324492a8d2304be132c692425f86d6342466f803b0c0e092443890e704ba1e1469641058dd219b426886908027004c0828065000200d41b5825f0baa18b40fb87ff007616342af843b06160c243f184451a32345466386ed0256425489f44458ac20a04185858f06120864295852d052233546b3913f088a20b49428b8b009a09243038d6c88770e5440583a30752343421d8d0e90170e5414883a3075235646b3843b87be10ea3ffc7ff05220a3c65047ff991e0a5468a425f8026163c06a8105050201940008035065216342af856106160c243f18219077e09fc036825f046207dc22242318a5614b41628231249111165878b1b082e2ba212fcd0f051e325a118c2370a5614a4164945b05e5004e000803504be04141408013071a07dc11b852b0a5202342f893f30462329c1648406846314a4296804b24ed023612a9436802719041c681f700760354046837f06161adc6af8cd91ae608c40b480b700be44fc2248012811b160c2c687bf01aa0c2c35b81f70a4e0dfc0468d5b1aaa1ebc952408d826a01f40fb803b06520354293823102d21ffc298860314b2206c0ab8d8f088a02323ffcd6f19a61ebc05b805f227e26c400946b78b16149c2c1829a8c8308dc29585290cf2184c2f8425f820a0a040328001006a149c30e862d04be0a546c2837f071a35646c382310e4607dc30282dd178e2c542988d6c8c0b361c2c685830f7e360c374866d0f5e17f434789b11219097e31681050502019400080350b1a160c12f8ca5194207dc1bf838d192a329c1188723080e0b7465187bf0f5e26c489244078a4e2f1c58a85311931097e2ea8281000200d411b85290a5a097a082c281000200d411b836b0a5214b408284070baa18b46768295191a097e025806d253e097a203c36b000200d40828065050208dc2958529080e323414a8ced0c1a17c4266c2c9286d101e11b80d50b1e16342c585290a5a157c2b08583009601b4018830b06120b3c16393f30fc608646738bc70c260ae42788bdd16c210545fd4105846e14ac294852700c23374148828f19da3234185862d24aa331467480b70256181c124887121fa037c15c867922650196000803500ca041466e840705061332203c06500c2041466e8407198a0dac120886b111e291a266c30d19bd101e0008313006904160008035062604121cdc2830c810d2e3c18392820b000401a81f706960e6c203806500c2000401a836b016e04ac89f882d171604141868d0912f634a2082c23713ce041435b86331a120a44693410586d60414266439b869601940308001006a0dac203913f105a2e2c1cd84cd861a3422203c30d19910d2e0328001006a08dc19480d5099a0f34000803500ca018411b860506d60a0c120886f048e21ac447887121fa21a48918a4719aa1884188858f0ac208641a5840715e21044881460586520354663913f105a21e42668d15051649a2266c9e7072f0bcca1b4065800200d41888064869343f444f406586fe000401a82370cfe13341b5855f0ac20c4c18683b90692348466f8d1f199200ec0fb83df00ca44fa1a4c58d0b1e0fdc3ff86050692339416e83df072e2f423ffccd11ace0d2c387c28b266e49a2302c1f70c0a333c1ef8397164918160fb803b227e20bc87e82471126101c52383df05163562266c52b0a52189c30685f086933314676834919dd0d2e6738c9b19a10d2609586f324b50ae667784d119d104169a482490c0a)))) (q (q (ReplayFast.packedGroup 6 0x1b0c8f346058a361b0c9d1860493bb4d342dd49d7866a4c324e3c24b058a4a524dec0eb01e62f2c8ea49b98b5213ba4d8c1232729266e0f6842d2161266623c851111be2fa24cac56b269d264e356926c92ff4d94976449388f2144424948eb8b5223aa34bc59f213e1a5c4bb497b8d520d9244ac515112925d67888f37051a36e24b5c0471dae03da4b2c2eb05360bba49fc2eb263a0bba496c061275922a636f811f115123f648d8b109127162410848418a2e210221ac7ef086a224a45cc7ef0dbe44bc2c88b10912f144c5ef482198ae06fc45c48159082022c41088ce884b069c6f284170ec24c7c91541bf87ae06fc47e8425102a2c52212c807037e23f42128421044216fc44b929d1eb523f653b81bf11fa2cc44038419037e2c541628927a42616ea47ec1bf169245a452c880717e221fc0df8af303ce1e3c2d08aa5142e2d1c9e18b4b078623f220dc41b286d0d1600a8344917f1bcc7b24815844207b453585871029225606d85a3096222fca2641bf837e225420c8923a86e0b1490985bc837f225420c81bf10b30b149098858917b144c45e4143907a050a44aca77112922ce28f8004912b22cc2018894916722cc62f490d8eca4944966490b929e4482459c3cd1165140e2818fd2912b0f3444a48fd95e62fac59447f18b0e1644275442388461fc245cc403190122ce1ff8c2e8fe31fc41e6852891631014640450f8a1e047a457c0f326e122969b38c8085931a7c16482ee81df1d943f140e981d203ba44fc50f113715947034895880a304a449c3bf0a5121fe5a1915f191621fc1e68c6e90ff1014616487385e60ba49b0930290631e343b081a7082e21d44ad895d106222945ff87b08aeb46cc2ba91b490a31b0c3c685a10d1a12c454788d3129a4c8a425c41513e521062b7808b132920fe10e81ab03b520de2d48de0905f27ec5128403133d0a6e02893e2820b0a6c0828aa0905b303c6128403163d170e2e187b8905716241fd48258c5e5172411c79b07f5206e22784510a0e047a40bc353127d192e367864b0e35203e2cd89b890171c64313871c900b16bc3cb87490f751fd636a811f25811f760ef81a3115e50b23e7c5b322dd1f3629394248f3f0a3c818476f9ba20a247c1435d86ba0ee2386cf0d1e7d1b6e8e990c48d6f147422a84d68a8f16bc2a34017802e48e234ac04903291996194813b025e4e92320c6db0ede4792303c027248d181649886fa8beb0fcc5e783f88b6316c49c945cd80aa4c442ec82608b8b25fc79283e11e4514a63b280610fb913c61aa8730888b16b447644418c8e220221dc17d1096427a203d19121d61be21f6c6e70dde3ce21f2c55f0cf624f21d5c5ff007e11621cec39d026604ec6d2439d9b7204c4741439b9e6a36fc09a8e448553184c1718de305c644145e382a909550e1e2fd8293211d0d2e05d828507d90d1e3a18730867f0eac2b443318f3a1e7c4548c9c857308d411b831e81bf00548ce40658d4e03c4277406181be01942018060853706040bd8adc84bf4d84358422d802e0cfa030c7a1045a0184607422d80ca101406fc7a101be08b412f83d7153d097e11683d701be019412ec401153908c60ea8ec4845b2c7c3d0822d165d037e03287a10462071421280650462108c3f88765242217142008231037a01943d0899915de037c0d18ac51661037e36d811f0eca1e742ca85871152172406f89108463018458f422d880201920e2c401165d04160bf8b3a80cb01943ca810507862cfa032c2310f2a04141168aa70f422cfc032879d06c61e543d08b33165a0f5458481c5084a2bd20e2c343034a10448e18f4110c211044a788a520160e741cc8289038908c63ca810508462cfa116c1050f2a0f5c59f4105820a1f3403287950f424db2082c7cf1711037e2ea858d0b0e4864476802102d611948f840658f2a3094030c5870fea16ea009c05527c5000611680df000200d4009825f0695004e14d836b0026037c0308105048221cc47e8065046235a46b385fb10a108c6032855f0b1a1f8c118822d0026037c00080350a5614b412e8331072a09d415c836906950cc613a870d04f6163c2b0830b174a08641628b5284bb004c06f825d0462000401a8679046e14ac294852d0be2183c1c98dd306d20f4415cc2c50e1908c614d836b0026037c0308105048221ac44780650aba157c31c82311a561994693423185360dac00980df00c204141208869224601941188695220618846c242318026037c0008035065203541ca83d104621c3214dc7870459097e295852d07ca0e841b4425d80260ca406f80d505e64aca116c06506d6004c06f8061020a0904435888f1b260cbc3778d80820b037c0328d19020a34543768cdd00260ca406a825d045a0bcc0fb8b070d4e344c0058b0309963442116c25d01be019468c81051a2a1bb466e80610026000401a832901aa15742af81f7045a331c1dd830b0c7208c212ec01313e908b6095822c820b097406fc3d101be004c0328001006a1c3416e810519da360c0fb8c4d05710416032801301be000401a870d05ba097c15c81f719e233bc14d861f0bea04148c0881685730ca45838715100a2c0214dc52719e233bc674861f2392441426284892305097e19486f31b1508b689f882b0661060e6778d8d0a6235ba06fc0d503061adc00980650536) (ReplayFast.packedGroup 6 0x2b9260cc28b1b69301e6268291051e37025b3cdc70f5e370a565cf651e2e0a2c79a42ef85de101460c88cb180d0bce1ff8aca85df10145b342698ce61b8212ac2f305de09541344be386562f8a68bc07d094d34562028c729a2310145494acf880a3212249cacf2596124a687c3ff14f534362018a929a171e1c48949578ef6255a684c6e5204933e69b58ec299ef1d9c7b04b9d88062e72678c2cb0be9042e967810a99db31442018c6899d34d646394ce795a6100c5704ce588063162477c5a511dd2f762899452968f0a845a341b5939a06d25bdc9cd236d2dbe0df8b7a96931d8c5ee4b45828a2d1251dc2b116dd1e5e2728b48868f1e5c1a34a278abe289a4b3c44f147520562b7881488f711ec4b34ce18246047c8e947a58f4a480266ec33d2221336e319871a99ab14c47994cd184ea0ada667c5250b3a23425e1caad16fa2dec5bc8bc316e9332e22a85111eb926664cc88d291df1e3c66544d591de15f426a4ccb83ca23da4bdce4912f51c7e2b5871e875b0eb47244cc990aa19840ec8844998f0a1c6f34bbd8a5e05f45de41e783ce2cba35ac1a50d692cee59d8b3c9963469c8be4ca580de42d2614c59d185132864ac8c9b0155327e03680ae993b4a841914c9b80d601bc86a4c9790062b7a64ac7f915c1324e2b6817d038115c69648571093e4352648c5a728452f065e08976991f2b4c8ae8acc8dfb18f437e884094ab077c5b84a5394a6100452a4c8b8436379227ec47709f931be7388e11026a409a62fc17f1de531366dc8f3705263bfa3d3c7a702cd30be617928118892c5658a8c8898832dfc20b8c42962b2c545bf4c2fa51e30ba58dcb1b16f91b6e10986da9097212c8dd4c2fa5062db23b5c641085e0ae48f2897f0ed6264c16889930be2093c99e4aa38d862a8a1d6c101075930b62ef85e10f4d0eb628d93d6867f0eb419f471f8b361c7a615cdb91e66123c79b4c298b4221fa609c1330272365a608c1371c51302e1ab81769807142c2c285bc97f72fec71781371d452ffe01b829309224a9c1c34bfb826204a47374bf797ee39640988e2697ef04a409b8e90978f0b745e34b53875e2d4a35cc61305ce1ae207dc69d01f52fd6036941288b701e43f540398072116a5cdc6df023e08dc5cd4bf182e60d825e9c0b117a601342524be9809609825eec7450f1128160d893f0939b113c2288a04916b00641b0469b8946013433489cd24ae18aa07dcdcf0d3603ea364c8b50d911aae45a86aa97ab031c16d92228d2313243484bd185c2482a5e7c0af029b01ac0a64bc58b1242724a1c58712851a2e3b2868b16212ef60828ac8975316248ee4ba58c1a45025cdc31106612e660e78568971f08cc49e889906fe1cc25c4ca9314f62a044a08a50970f4efc5bc43f197960862072c3f10e5e0da2070c0e1000603925c2c7890ed20f6a135d0f504d52d1e3168b4688e312242384b6f808e0544a174b61807a438a586c0bb161a038a5acc03715860e1a5a9c3b10ad1023e004808e9697184c1718de282cb05944348244969318448dc4b478efe3e8a5a2c04717a52d0e10f8111086e4b1a59dd38116812cc65978b4108262c9a595d21725dd2ca65288ad701122ad258dcbeb03f92c5e5bb868d16fd2c162588b0496272c4c63a4b15882a316a589c41518a52c3e0f39324961b442c93d46818d021e9a583c5a30b4a31ca53ec4b10d86144c470c5b511a223844ad8a7d09f92c162db88d110be23848e24b0385123e2a579cc1d08aa306a577cc6708aa31c2574c417171d291e2938a46925303542298920912f1b0c44b455984361b0c8ff89290ab2238c4af9190958b2aec531808b15112aee0438085175d27669de8c5490a343244ec44478a2e15bc3b084468aeb144c42844478d8611e42ba4421884208842234ab781b62ec2552c6a70e2d2a7644282be94ff167c2d1887e94ef114c4bb465fa0ba477c739409f8cbe027c87749d993b20fe2535c8e314e1230e8cf8570845b169c8a880f7045a230a389c7ed0e2529a640d90ba85a31e94168445b8bf2116a355c6eb0d5525f62b0897c8b9b0e142e64387806e0e1a1d5c4d1075513c63d184f0868f1d8c1a349778b3e25da533c5fb24bd29960df8b3a8aaf48c42ab4a5b8a36464a527d36f230d1c4e40d8712949b01f47054a4b846e505a479c8f31f9e04bc8ac4a47a12e4ca239fc76b0e7d1d7621b833087fb2f2c1fe44698eba11a2522c2c513ae1394113446b832611aa521ce0b0009212e1fa884a81a303441fc4a3b906e121406740e98b4e149c25b8837021e07bc0749353019d143e2588a3a88f7113c228850e86630cc423d4a418f321ff251fc7f9283528f611186ba93531fbc3b29251135125fe162897e947714448bd418f831e11aa51cc3f317aa0fe251ac7450ea622a48f24a318ff24f22517c123242e4452516c523169d28ae25b889b885a048c44d85088b5b42ac22f89070e8a1e049d885ac87fb07b421683fc9453245c45443fd87fa47522d6c52704a216b48649402944f1d9c49e90c922e9285e6f087a5219224f49c34a098a4e4d8489b4a0780b212b2502c509023d280635789e2863b08d411b831c9127224c2de44958ad6144424a47df823e1f7a4ffc7670ec64ba24fbc58f04310bde33082f693eb1d848f349f3a6be013c01380f693db18c486649e78ec2)) (q (ReplayFast.packedGroup 6 0x1f921eac01d07a90f5e00e83d684ab007412a4abf803a4baa55ec01d2405046600e81189573007486f476b803a1daa36dc01d0db503ee00e80fa956700748b24ab1803a2e3a553c01d23310fc600e83f091fb007447e4851803a21423aec01d0eb9290600e8a40813f007404f40e9803a03a254fc01d25a927fe00e89fe932700744c949bd803a26f22d6c01d0b59289e00e8a26942f007450b45c3803a170a49ec01d12790f9600e83e4953300748ea4331803a0cc24c8c01d1321293e00e92e8949700749074a23803a2f2a50dc01d1495286600e91548ba300742e84a0f803a293a505c01d2811155e00e855693e300749e649eb803a4f6a32bc01d0cad27a600e93c0939f00745c1464d803a19324e6c01d25bd254600e8950938700748e540cf803a033a4ddc01d21891b5e00e86d68f3300743cc4899803a22624d1c01d20a5172600e85c89313007460a491b803a246a4c1c01d219125be00e90c692d30074865469d803a1a722f8c01d0be100c600e803085e7007417948fb83fa310c3468c3a904712243344071803a158403880cf21ae00c240dc01d0ad2466410590c08fe7183c96b473b9a8e1cec671474f9cf239ac2988e368d4b402476885311ffd17b618581568bd32f6c67045af8d4a50da26dcabf286d11369a39436846302cc4f482370472267c11889bb080a0ffc51289fb03da208a118c0b3133e27a42d78233047217a42268231071e136a226c0b30b5e17a44f881a7133e27a42f785dd0bda113450c875f044606043fc896d245642ac50645ed8166267c4f4874f09b517a6059899f13d200b400d819513021014a078a2514f2286219ac335286d176e07b82f08b5f08dc11c840f07e602cc4f489fb07fe267a26dc4051449114626d943685d70baca1b444d8bde17741c7875e858b02cc611402f8b0e30c2015c01d046e488200ec96900390096427885e803b1144015801d004a00bc58c80ab058a02cc2268a03100614fc5058a0f25a216ba228c0b312dd1066a029436858b02cc0158982805f02cc015802f1305047e3c692c281eb122c701402f816625bc01789a302f211340be817b14361fcc4f5402f804a007401580f5015202cc51189cf010a00ba07ac02b003a009407a80ab0cce106207ac0b314462624017c0b30056047c226801d005e270c99781971416148c6d740b3816650da015c02b01e907ce162943681eb03d408f85e90bb6273440d915f0daa0c4c18386b1087d03d62268451286100ae00e802f005603dc07a85ed043a07cc86990ab22be1fbc47d45ed803a00ac43d80f6889f31243c1940c81eb007401580f50bda4b4c01783d306ca047c228844f15722f5a543c439185e3cc2178c2f1286d294e25c913509d1279636e8bee87fb342c42c42cf859e0ff245ac329116a242a4efc51b0a32319a4edce1b050a3fba373c6eb0dce3eec7f482851c2926fe37286e720d926de9ef903921061bdc83b49a796022e5c1ff8ba692af2504810902b0dce40b24a0c9410de21bac81949419a12408a485cf870dde1bd483d48b58dda1bdc837489d8fbe0c8a441d06b0f5e419a427c647076650b49bd8976827b077c09e8b62900f144c5ee86c312621be2402c6c311c120063a2884e888b1d5c22247df822a1f7a3fdc3cb16c50d8e9898af906c51f963cc92248b5f021c4db417f8e7205fc4df45418ada0d0a29bc5b7161e4aaa210cd951aea14c467a4419889e113425243d799e20f5686480cf00620fdc1af8850879b16940c087390a6d0f2e0d18861129e324a1e1c52317c50cde4ab87e485e71e8406783f884bb08f45f040b3a2d202ca110c8b5216d02ce1ea83cd05e60884059825d07861502179c22104ba10641e18ba084430f541e683cb066e200491d80b304ba0bcc1c781bf240a08841eb817d0ada0ffc5cf8b5108262af21ebc3ff15610f2e1e6841904ba02cc19b89e5175a48ec5598801172a05ec179838f037e08842b68b55082e2af219bc0b304ba0cdc1e683ff17390cde059825d08322eac1e68405172902ce1ea825d15ca0f341eb825d08322bfc1e58a9915f60cdc4f2838f0ada2c2c11080b315cd0f5e12e841915fe2c241e683d687970f2c91d84208a830ffc5c9442196120f5e2008afa84bb457c12e42f38a4e16bc3a791ab14f220142a082f2866f1fec3d481bf13be149c2d7874f235629e440282f38f7248649be80570d3a1abc8fb816b19ed0bbe7fc903e84bb0cdc12e8419079a0f0c1eb880705de108c44e82f307fe10845b542f3879a0f0c1eb82f307fe30cc60684151792220a44eca8715aa305c61b8c6102f6067c42390dd1bca10845b942ef84ba10642118403100e10841e183cd05dd0d0e485915c84bb0cdc40383d707860f3420c842308420d0c1eb83c3079a106444e8b231a3e0974441489d9282220e44e81be84bb0974529434396662d345908aa7165a2bd45688d1f06861d844ed91ba84bb250412e89a715ee2bac4418aec92832a7c59289411639347e20a841315d92c8e2008b229217242c4ae4c4d8b26162427582e709d1301e6268c071b660a547834d1d87162442581ceb105163aea42ccd1f1a3a4fbc581441988322162690ce231c1214c46d84d1f9a3a37641418de69a3b37e49f78f9e99e307c40138cf09a331cb49844afd80420d92572c3c315f927560d3841713aa) (q (ReplayFast.packedGroup 6 0x450c6138c25119620b46048c3383e6109c9094c3187923022614c0b314f5308e23b850c982f0184588c7ef16211abe19c86ae975b109c97d45ef8bde2eb2606c1a7181930562d38ca0803b08dc00e49678792259a609c10d19b922de0d288b69823051ca204b9f846a2e7a5fac3a71a312c1611c87290be12ac62ec8ab09333145458246fd8a2e1bf24b3c29f17e921469b7885091cb15744b348158a2e205238fc51508aa1c7c09a812f133223925c7c455171d1ef63cc87bc8e3f1254095871e981b30342bc857715d130362da8761118a2f32600ca2106760952415c58710552ff61be843e972703cc5c94bf1850e377a5f1d18d04b52f860938ac4815712dc2d480aa965318b466d4ac5958a2ca25ebce230f5e38825e5cd15166d2f2630c8f8897832cd42028c6896a310145b44b2580d200aa392cb250e4a389409c8e828e4b04cc392439d873a3cd4744812f1b7d269e9b48c888ccb269c006866516a12eb644c84f096a32d446d34b93849a0e5a5a6cf351e721324799437d8daa0df44018baa916702244594b19934e00145a88b931b4d269e58c8b4c8da32ebc28f8bb086fb2eb417c812306160c3c08a86d50da202cc0f988551006457c11487190e360f6416983d3079202cc1148c2f0f0a07640ea837d2146269a1bec0b3134e30bc727882d06fa04e46888a5686bb033411b802b12a20d725dfcdb51b720a0c6d94bad85f21b5416e88030e312eae90b850a974302cc9958bb8973f030c0398030973b033c1fd4665972619940064b959a96165a5c9c66518252e3e288905c8d37182c34d40ab971e32c40554b8f80d2329251ac765146906de0db8bf097070a2ca1d4b73891202ba5b5ca59151211545454b5592361f8a5a8c133025a366a58cc13116312d369d2813b18212b0e561908e96670e8c1d0831e86fb30bc21c90511db60df47d34b2196420c8a596c6270c5a0c7a592cf351c8a04ac7444b23931247923b5c42b0ed52c861d48320892712c4473868709252c766738aa0963700dc1204b198cca4e940948e5e961f40d481386f1205d2bde1c5819c95db17fc8834aeb927a1e224abca230421242e1639396916b255c45a86f312152b7e49e90d4959f0c4421f4aaf8c7217c250fc38b06fe2f6a43ac2c701a50f960598ade80c702cc0fe8c23167a018c56741fd83fa018e584806283fb321459e83e516fa321c43a8961088637942018aeb03f921d66438c850f1a0f945be887515da07f21f2cb3d190e2bdc031944f19222c240bc8adf190a100c62c83bf03fa06941f28c67155e211c4368b0e87cb2cf450f8b09190a100c62c81ed0eae3e24229944f0316015c2d385ad234a31c458c895b11aa466c63c847d023214340da83e521a92c661df81fd161f473420783810d4d2c2e8a882f096131fe429f4afba76650da1eac3d5286d0f5e1eb943695f33134a1b4abd957a50da032c065286d1dae3b5943690a32144a1b4aa5954a50da4bfc97f286d2906520943695df4d14a1b49c7938e50da522ca45286d275e4eb943693ff27fca1b4993932650da4dec9bd286d266e4cd943694032804a1b496592ca50da49fc93f286d2b965fe943685930b24a1b48af915e50da52ecc01286d293ea2a94369443293ca1b4a1da2b650da4f8cffb286d155e2ab9436939b27c4a1b47fda5da50da363d3ab286d1b169d394368d672974a1b46afa5e250da356d33b286d1a9e5eb9436844f089ca1b46a38ffa50da23dc47b286d1a7e4e694368d3b4b14a1b4699a50a50da311d0b3286d174e34e94368b631a7ca1b42e785ce50da171c2e3286d0936126943684a7094ca1b42db85b650da170c2e1286d0b96172943685bf0b7ca1b40f381e650da16ec2dd286d0b5616a943685b30b64a1b42d785ae50da166c2cd286d0b1e163943681d703aca1b424b849650da27dc699286d0cee19d943689ef1a9ca1b444f8d5a50da127c24f286d0ba6351943684af095ca1b42cb85d250da073c0e7286d03b6076943681b30b2ca1b4081889e50da031c063016631fc57b8b3d22be321457283d3190a2cf467281270b52321c6428adf0b7a08a42b68b3d1442287426285250b6a0efc0fe8761034a16c48c88a2b18f21b143638b65213e1a5c39b85d3108e213487388f5177e20f422c84f709f6036404045b18ada05f4292895b12ba191c4a788c512ee2abc0e0847708a6345c633434f8b6250da0e1c6af286d018e0598af9016631fc614834f01662bdc6438b3d15ca2df403183d315bd018e59e817d0ada0efc0fe81a500c6211c0e14063967a31c406d856d077e07f40d28761143a1e3429285b510da23d48c886230d7a018c2be86b310922354323897715de2bec57fd0d911012bee28a915718f1018e2b6817d0a4a311c427899511ee1cdc39a884900c6324a1a7c0b3190e2cf40ef8ae5286e24ac201834f03f91dce0db87728fcb1f94a1b487390e650da29bc7930a6d2bde0598a910166321c59e8af7058a101457cd15f19092bde57b8c85038e0efca288b1b18b12bde57681fd167a232c5be944919c90d3e1a78c5895eb191c5e04aed967a100c57540f181e250da409c81312c21f2a12ac255286d2bae62c8ae7869e50da572c40505892b56967943683d707ac0184ad18b561efa167c38b071a1512135d12304d5037e06f9244803b007416747e5803a) (ReplayFast.packedGroup 6 0x14a618885288caf4f1c3f7842306ea1d943f08b11086e0d261a480608c4f054c1c68c1702a61fbc1c68617278e0aa421183750052189c21f931d07b210f2313c617173510f63ae8228855310f415445ff950a176e549840314ad10f61d5858713522c4221acae108022b4a1e6cb1f159230845b28c0886eb0f340598374879b1fbc29f43758fde2d0c1d587ef2156176c486843d06ea0bac1548587214a0c4458843758fde054c014861706620dd41888b11071a01821bac1530fde0eac85585db121a10f421f838d02a64c741ec87ef0052054c30b8331263a103c85591c9117217040a7853506ea1fbc21a88b921560eac2ff83cd034e068c56643cd8bb647cc42f8647079a252445243cd95522b5c56483cd15c117fe5e18b768bb7054c01486d68b9716ac979442196fa0f949e28c7e82a725cc9e7802907561fbc21e8153055a194432e8a4b11fa0c448558420899319fc33982ea884324341754153887a054c4b9842107561fbc8528b110eee2e94224c31105d510f63f7868b0843161c154c7ef0b75054e4b980290fde27a434583ab12e6196c32780290fde292c47e83110cce4f3c855890d05d610fc154837f145100a61d587ef046608dc11890ab0842243417882eb0052054c2e044218ea24f3a014c2370466006c014890d0bb510766868a8487571fbc3b2935b22850dd659c8b3714ca2e3c59a434f88021014597434987a608a2154d31d053625ca117c0b314a107f60348030837f079484f8849109e28045454187a21e10220c1c0b309a22cda071c335072101960df8c5680bf08bc1a7838d06fe017c05981870a4e4724119858f0b1a162c2c180e309ee2bec0328c4b05b600d41fd82a90f5e35fc6af83e3150a04ec099818313963362071c05f069e0e341bf86190166061c29391c90466163c2c6852d01c61c8416d80f1157a00d41fd8c4b03fa0aa66ad8d7d07c62a1409d81331946272c66b41fd887a1bd40fe8a91027628a4948818281c70d3c125838d06fe0aa40c3852700be472426288210f5e0eac6718d4d1966351401d8bc703ee00d405d83e301c60d241ba43ab869e0e341548821030e1ebc02f824b06fe02cc29391c9046614ac0008cab197a32d45e38993006a0f8c1ba9113110e107465f86270c6632ec65783ab05162eda1a7c05f00b215745398971055612aa154c05f00b2149c2968af6845f08bc02f4187830e017c02c855d0d0620cc2554187830e017c29391c904771e1c855418780be186429391c9046614ac11781870fea2a920c3c05f0a4e47242c6834f10fa08bc1558a73047602cc64283d3030e352c6bc80010dea32ec3908d82830f149c02f82ab00b202cc642818704b608bc539837f04760aa439082dd104200d42fb83ab1a8a172c66643ab80021bdc65c42a985521bcc37b8d7c855335243788d4c845f149c8e4858b0aba160c15482e109dd061e293855d1a02340c37b86f119f60aa4682405f88420e2c02f41838f5e329a07ec03f0bfe13443a083aa80bf10841c686570306061c07e8d4f08420b9c6c6824b1ae61124679804300a21324653837f006a02cc2c7858d0a5a0fec6af83e302d2017c66c8b9f1a5a0a245d3405f845e02fc93f805f1031132632b81831ae6061c07e803505ce36342ff8cf30086122411989cb19b249fc44290ed08b213246bf465785c2061a0c1c18703061cec059858d0a4e160c17387bf0f7635320c1c18701fa00d40288421046616342c1818301660b9c12587bf1ade17f43d788bb15ba428448f90f524fe195c6694add95260cac5dc46578a5a272c5cf8c9915ba348a0c1c18701fa00d40288421046616342c180b305ce092c32b87bf030614c43d788bb1696272c662927f1116207457684c919d52d2e2968c8d152604bc6628b9f19be2b761448bb8917714b42ae8c29094d03f656e80fc8caf061c21082330a4e14b405982e705b6092c5a58c2914b222ec2c6858b0a5615742c184a50cae1a1438385ba9853024c34f4b4b8aba129a45dcbb5065631fa0c3c55d030e129a410ccc10002353a3ddc7af1901061e210818716961eec410873b1852000466048218a4e29923ddc421030e2d2c059858f0b1a149c45d8c290f760b7493388208f77160c2c687f90f7530a639d80011851061e56e858d0a4e160c3df80b3186e22ec62487af190231cc0c38c28989332f40fb8cee986f149c532858d0b0610843df8183091230dc3d78c4781662cfa61bcd73198200fc1d585ff09a200043a0873b05aa00d2614ccab0a6232da5e9c0d300612bce1638030917733cc0fb8cc08843157457984208853163c2c6852b0a5a0fe41fd842906c910862ae84a911762f4c3c287870a4e330c2108cf503ee29925e9c0510aba2f4c254866727d12f4e2ae8af3930e12920e2c1c5167d2b762c5858309d20b9c2754aa9837e2b72551c299064127765518aa893330e8c945489587263b142a548458a5a05b40b34121890a048428446d5837e30822a5c0b30a950bde401853f14062774664866108fa211417b923517a60ac48e482ed072d152e4018b1f1852280c60e80db112a1b5429f854b1842306c579851f0cbd225660f8a03183a30a458f85bb2202161c2d38c25184214943d68b69133620b23d6c5a303be22543d68998804b077c0128b629853215461480b3043e2c7c5b4892d22be)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3be24e6c0130a9608c436787f5169206647d28b051383281c4f449b387462bf413f48178166093a365c1f3102d093e0f9891e8027004c19d82310d96198c1278715139a1b3c366876315661e2458285bb142e1ef6059891e8d97004c19d86cb0f7a259438e493f81122f5a3dec013046213340f9893d0caa24fa365c0b300260cec11886cb099a07cc49f86550c921ef448f493f81660cec11887150d9e205e2e1891e8d9724fc4b28788802716bc29f823113fe004c3c493b505ba02cc8a1882b123d004e059823113fe0ba416e853f0b5e22ec27b91c927360b9c19d854b0cc6192438093e300261e1451091430032161c3988b3307b650e432c8a4b102e26cc36589c0936702cc2028bcb136a320406d81811c65205e6d889b306f6205c7114a4b81662f02518c0b3170915ce16f8573064128a618682ea942f07cc4154a0786f20ddc77c49e99f960dec76649e58a5617847d1891293c3120c4f249df81662e8a4d5c9ab05120a547ef49aba0420a347e849a99f5a41541488287202a0bf47ee49958bae4fea4b9ce771d5604a4710496d961e41ac3799070929307b421683f8924b249420446e79b961b9c52147f386760baa3cec78522951d0692a8857249d1cfe3ce873e8cb302cc014801c8c9b196432687408f8b122490a438987121fca2afc55f0f89247e432882c90ef36bc76e8ee310ee3b3a486c4891ba9241e0b38f1e83fb011c06181fc8d571aac20548bb85562fa2365c6cb1a4204d43a748b986260c4410b48a98dea3cfa443c887210641fc3749030914b00f4561489f8c621722443d3eb206e1b94379903890fb3bd477b86e51ddd098e25b85a914e645ac13184ea90cb0d3c9b68b3e8bbb17742f586b108392086a1c81988f7b16ac3de48199dc607dc736481787921c12404cb41164e105c5784807851e0a0c6ef47c98f923ea207ac0f51c02411c247904a81eb03d46ff8491209103d624680f48eb30a1c7ea47498e921d642f840df8332241c06f47ef870a4de23f0c87b23911f6e18686888f933f6c14190128f8b15742958aae8f774c843c98c5a8eef1f248c5932118b513f635e84fc8bdb0bd42f64773878a447a3aec75d0de21bac7e1475d9f661b947da41e783ce079452a41e783ce2bc23adc60b13c11cee39d8a728e8326243f1473b8cce4412162c54b05891b5e55b8a628da314940fa8a7c8d931dcc866468b8f1a1a34403464394462a6201cc48f0bf2190c01c467f85e2038c21f465d804214b40b593188caf12c4361851323de29c226ac0db0b4626544d5845509a9189e87b89768bff220485e942c8bb7176c7d583711f41176e1bc836d207910c6195801c883b08cc11b82ea87570e4c115836886930eac1a4429985324a2a117cb3d166e144c59c41bf87ca2b6c2898ad88233277c63c852318c900768af801c82172afc97a8030803b295c549840514f6195c54a8a9314ae189c52b801d150a042c10e838f1a19042e00e8a85005206fc2ed401d8216295c00e8a5900522a54549840514f60efc540867f10aa295c00e8a5900522a54549840514f60efc540867f0bfd00763458431003a0464542401d95021f0c20e8b09098232445488a93045e00742ffc87b0cb9107620e8a568863295c08c8a85077e107653d840515aa2a4a08ccb090bb5007620e846b02322a542ff87a108622a6c40b801c8233107423584690b4e149c4b68b0915261e342ed8a8503da513c2d6818b1512111c5468a17023206d233fc52f14ae08741178a5915261e341ca8b890ec21f0c2da856d0a4a06942018b65213e2a14399884710da23d48c890cf08ee1af420786c915222724546921d0cfd1b2640190c307a20cec4bf441d883a1a2e0148a948bff295c54285ff279e1d6c687441d95161a2c546841d0aea2a145188a928d170874345841d150a28c42d38a5712da2a4c2028a7b085a048c3ed8b7a8d1708bc52b8a890ade1a2c4ae894f101222dc53d83d114c51a2e3b0915d150a1a2c5848a928d17048c21691910d7a227c2c8899a8cff2a5452b8403150a1d843c690f9045e069433f87c5219e1af42078123235919fe52c895b12ba191c4a789771926114c9998b6a8cbb2a2c54a8a9114ae100c542878d10ca2a0454a8c052896040454688971722272232bca8108062b9c54241bf8ff208bc54a8a571a1e1e4c2da85db077e2c245408a59034a06fa20ec3dd14ae457c20e46279196297a30bcb09163e185c5b48c2503be00a4613892b1861185e2d38529843a16f227cc04b140d10f66208c88886b13e43644423905616ea210c28d1efd0f361e68fcd050a37b21e6c293050e376a1d5c3ab1fb60a1470143ab85262fc21a4c3491f510dd6298887e86933e0c1468dd085531b4453141c5885a484a0dbc0b1158a00120a9cfc11f160a346ec4061843225ec0db4029884607141ba815300521fbc345858700c24f1c3aa875d069107160a980290a52161c588865d0a52161c58887ef214a0aa40a981c5062224fa0e2c7ef0a520aa42c38b11214a2b3c29485a70552172c0a98627276a185c2c387ef214a16a42cc858908460dd43998029075601445ea80f707f6005c1e383d901aa103c21b843d079a07142108435020a04f458b8ebc8c4f0aa4294858716221fbc22490a48a530aa40a980290fde189c17586570a5219763a387551151) (ReplayFast.packedGroup 6 0x2cde0598b50934f02cc4d34b1d81662c7247dc0b311f52a1e0598a86966b02cc6744b3381662cea598c0b3177926d605989b4965f02cc6174b1581662c52595c0b3191d2c9e0598b86962f02cc64a4b138166325a583c0b3160d2c460598b30961f02cc58949d981662762417c0b3105d04160598104960302cc9df4a1581662852508c0b31421284e0598a12933f02cc4cf43db81660f6a114c0b304512606059898095ff02cc6224afd8166310a57dc0b318e92bde0598c6c95e302cc60e4aed81662dda571c0b3187528360598a0c95c302cc59c4add816631da56dc0b3183d2b660598c7c95af02cc56d4ad381662eca567c0b316f12b360598c3c959302cc6414ac5816630fa561c0b318f52afe0598c84957702cc6404ab7816631ca55ac0b3172d2ace0598ad8955f02cc5704aad81662b32552c0b315c52a860598b2e93fb02cc4fe49f9816627e254ac0b3181d2a4e0598c34952302cc6294a8f81662b4a4fdc0b313f52a360598b26951702cc59b4a8981662a82542c0b31681268605989a0933b02cc4ce4a818166309253dc0b31811298e0598ac894bf02cc5784a5981662db252bc0b316e129560598b7e94a302cc5c04a4b81662da2520c0b3155910e60598438946302cc6134a2f8166317250bc0b318b527a608a80f6923f02cc4f487010e1617045d5891f041e045411483d31461247e059891f13d21c2c2e08a170b0a28bc9778228923f0f4c0598a170b0e16241be83f90b56247a518c9e90e16004a50bc9e90e1616ea4f4c80313d1281e11a823313bd135628f84d493d30cec8fc49df92260adc10549cd86aa2e724b5c78d1f7a4642496c41d09ca1142477c35507e522ce29e875e91631b3c324871680bf149c02f91048ff71fec785837b1d5d1fee1bc83771d811fa63308a308f5b00c4067869f273d028e05181188e0b12b408c46d781663152368cf751eda122c7b1424f82e605ac12740a7814e0462365c6470f9e1eac440464596c61fec42f848d0c8e25da2e5d3cf0b961fa430783308c8312c428984790c7a207a31fd1e3023110ae320842f085625fa2e1c0b30a2e144463844d9880a152a0dbc0b3078e0f240db44418112082a20ac253072d0ff621f82cb0c261ac21e2c33504150e0e1e2820a85ef0f44105411fa376105408f40258b6e2d8c012885f0f56110208cd15f023202cc59a84d916ea0bdc87c8cec85ef02cc26c8b75166a0bdc31f8a8885ef02cc26c8b7518d20bdc216935685ef02cc59a8ced0166280c6318b3501b6049c19d8c690d4e101460d8ae710060f441058be10162368c1c1837f07fa0d14861827e823302cc26c8b7518d2191454482f70b861b2c62880b31336164444d811907a206da365c0b30d950bde05982f68d97100c59a4645816613645ba8b350c7f512467645c3816613645ba8c69166a43e49aa44d9816631a459a8405183602cc0148c6b166a02cc4658c3915ce4d5217bca4b18350aa631e85232719082e05984d90d9606f43228a6304162ecc17b8803157602c41548e12841702cc26c820b09822ed2105c0b309b218fc5018bb10c8a298c28a84b10b86457c5dc8405172e1b5c3c686cb0b6a14943d68b5709b623bc5478ba70d7a07cc4cd833b15ce10b40e283230b1a1ff410585bc89b7169446988e915fd1366059915f0b861b4431f8bb9080a2e5c5db878d0d96136c5d984d9176226145da87050d8627244ad895d0c8e253c30fc1a50a4a15b44bb8c9316b646d226dc0b322be187c26d8b571043266c2c8889a8da302cc32286d08e0b0efc4ef44d582fa1352368c2a90d9606f40588a6315760012154c0b3175e298c29182a914062eda365c0b3156a02cc31f915f177210141e98b968c8b457c05986450b521b2c2de4645816618fc5dc85c317621c1442a8bb709b22ecc282864489b302cc346878d0b4a12c42898bdd0aea234c5da86d109b11c1605986cb843e19165ab861f816618fc2e18bb9119610144ef8b9715ce49822e1c0b300522eea26dc0b324c62c02211cf3d19aa3aca12cc04700960e5a105c07304164c62127c783112906060598b390a362cf200ec8030025005e919829f0641004e059833b0462004c2118649002e13dc17584db049d005e05980130676005c16584230c92152c11884db03e6219200bc4230026007405986610c9219542a582311482292c5e580b30cc250cc29f8017046219543248a410a9622c40c084551d8e0de43c28ede802f005c410908c803b02cc11880130846192426d8b370b86198459a825916020cec496861f0e020b7c00e8573246625ac94892930d5e247a00ec0b3116650d400e461f816608c400984230c92136c19d861e8b8702cc21182590c92004c19d892d0462136c2e1861f849e0baa2e1c0b30cc22cd45808aa101160cec38085c31166001400e851116562ce22e1c573008e327a26dc33b0b5e136c26685c2884702cc12c8013067608c430f85af13fe13dc48f81f305961e2432283db2872181c38284228c8b109c90991428c7f02cc580461f8166004c19d82310c3d0966059866300260cec11882590c3f0bac38a86cf0d9a1b2a12cc0b30cc60a04009833b0dc616bc27d82e9123e0f641ee81f3059627344f48fc11f223f24338861f057a221412c86450c7e12242fc87971f5d27a62a5837706f214fc0cc8fa525ae)) (q (ReplayFast.packedGroup 6 0x16cc57e925314aa0f24557884b142e109c49145b396721b0c62385b321e627d452a45b3942e1eec0f2915d12b621ec35d8ab70f9e2aea2adc5b314d6156a303c9850231174e85681188ba3088c32c45bf957a23aa2b9c3bf0f79005e26680168a6b1ab459343658ada274a1a2c7010ba1083e3e48b831f25065e04682e905d5043e1df843881f717c44c189cc809f0b2c027801305d613dc1a283d306fa0f441df820b10ba03ec5278321063e2154107926a81f70b2c17584f7068a2ca413f404f821e20bc027801705d60ba4087836505961e5c08c8013032e1c6c07d814f0da10d9600986610c9620bc1b2410f809e004c17582e9002e15cc330864b141608d49b78a070a6a043a2b9c04f00260bac17480170ae6282c11c882b228515ce16582eb165248b4367820b0ae6216229ac2cb05d6051c0a7853528210f569b783d48a6b1c0418b89de86cb2264575419785d61c0432486090026005c44c85d1127a17c4278852b077e2d1c190831f022210e207dc6cf05d60f4450383bf041627fc4f28a20809f0b2c0788063002e0b2c175941d01f6053c02740fb85d6005ca0e806305960bac29f8721095a04644ef89b701f60c5c18c820b01ea057c138821f0052249c59740fb8c7a1e7a027cf3f1eda1bdc7ba4017805203ec26485eb0596005c027930f0d3d013e027820b01f616fc031801717220bac33a8677099217ac165869f021a4a444db832102be16e400380770efa12ac2b481190b1e1ffc31e8b94809f16fc00b804f01f613242f385eb0bbe175c16582eb0cd2264c34f80ed2522120496c88c10f0214fa00bc2eb0bd6008400c852d032e033c89a82cb05d6008427385df09f603ec0318b91099214d4190827f06ca16e400b815e8a6b0b2c1758675032e008400c85eb019e0fe407d8b97028e0c5430389de832f0bac16585eb01f600640138b910992065c2c485350ba610e45978323028e169c39080f50c0f1e1c2e045d3803200840d885d286cb24644db41978a5a2e4417586750cee065c5fc8438832f0b2c07d84c90646051c2de404f81f62e441758675099217ac165804f032e0084013852d02da05bc5ce80290a6a0d9489a45358bd62e5c0a7832312ae10e21b2c5eb05d6177c165819706ca00a4010804f0cea05bc5ce816b0a5a03ec5c88677099244bc2e98439165e0c7c1919363028e14d407a85c10ef6451a2e9c111043e07aa1b2c5390e41065e2f584c90596013c07d87df06420d9434f807900ee013c3b290d5032e0f4c91b436586ca1324165804f0bd603ec3ef832117220bac33b85e70bbe175c3d6807900ee4c244b4882b0b1e251c2dd45bf89f60baa1b2c2cb009e2e4407d84c90bd6227421c84c90bd603ec3ef83210596087c34f80e700f2255c2c4858f16d616fa07dcb9105d619d42f385eb0bbe0b2c07d8b9b0c0e0d141b2894906d22e8c2e9804f171e065c8a7821d2829174e16582eb0ba60e4c1e983d10f0a09fc42e89de8ba74ea4762882c86cb0b2c5cd8345172213241b2831f05d6177c13f83d114710d961658b9b068a0bac2ef8b9109920d945cb8321002e09fa1b2c99505d60b2c5c88b9b06ca174c1e88dc90415174e1658b9b068a2e442ef83d10f0e09fc4ef43658c0e17ac2f385df01f619d41b285d30c0e2b1c53692370a76291a2e9cb1f150229ec52581df0ba624ac2178a30932b0b2c5cd83450bbe2e44114899513be0f6413f499585960bac33a8b9b17461c844ca4ba38b4e291a4cac2cb17360d145c884c9132a030c48c8320932b0b2c17584fb04522e6c1a28b91099224641908125265e0f644ca4b9b8b620baa51cc6750bce28e42e94b978b6248ca5c8c4c9146e0bac1df85d28f3f386c3cf8fc0971f013c2f385eb0bbe030c3ef89932119174e2f385eb0bbe174c3de4b899ece3da43748f3491533db44548f78821f0294386820a815f02bc5e7858b021d22e651188b89317262c82b40f581ea1c125c3d015091e4082587cb0f15d92e16043808b1703196419e820a895312a408c4b7f96a624625bec38d1a392de629f91c896ef37bc72d81291d252ad6162832b15692dd66dd8db709fe37046e38dc30cde1bcc2fe423f817e08fa5b8c3970c1e2d025b6c15d0e4a19625b5c77d154d23ce18782ca82af055c47945ed8bda0c2c479c8f30cb11a8631082870d412da62ae85270e42129259ac95127ed0f961f28ab30d1a2aba1d3c3a7072507ae50281ea90a71964201811907ba2cd43de81e500522ce45ad818d1576513c0bc8dfb10a621b48ae8b5696b70f741e987bc96af0efc57e4b5188062aba137c37904dd2d2e35d87e09693123c08c4b43806a0f846b24b41872e4c0c1654097812e046259fc2e309d927a623e811892d70f241144925885a1a9a347c08d05d517f61b885fd0f5e2494347491f86260c1c16540638052018a3f9c96b0b422c1c545425d88fa48d412e437d86fa1fca0c6cc47156e13545574189907e06240c680308fe727a448f87f293d327a448f833b17f927a650191430b0a014488a811b13d12cf619d8717062610fa059c0b3270910f6059843c8f7702cc3dd482d816620b2432c0b310c9079e05981e68eef02cc3bb480981662022218c0b308610d3e059834e845f02cc11741bf816606fa30bc0b30c2d28960598a24963f02cc58f4b3b81662f2a59cc0b31911) (q (ReplayFast.packedGroup 6 0x513219cd101013d0286050865885531e2c3c686a3013d098e460816b244d04de51f8c91013e101430b41318d8a1962096c1311b3a04b46d44131826204dc715425d8e8608c43f242579d3639a40948e00825f2ddc12b812f026a38aa12bcd9d025636a2128cb09239108f6332815b82b61962116cf2f06e23cf2111c75d050e3f843728fe28087010c22e421b96d204642c7858d1a8e35242458b94840f1ecc4a142058b16017c27441fb80b2033c48341c59bd6122c2488de8837340047fe848d1bd906de2568119036e06e45c38df28373122c2488df0836f12b40db8118827f081409f41b7a04237d4246901682f741fc710848f20c504fe103820912dd03de2b089f681d303a43c38fb881d30a143c38fe681630bec95f40af8a36148457b40ab895a2d2204fc02902f62afc04f8c47015e2adc58380ab02f62afc0148b3901621af407490ad095e164c09f865901ee14840f98311142e07940db8b150826426c57e41b78f7616d43bb8d6311f104fe055817b015e02c407490ad0b0a12bc35e8c47160e00a459c93072276295455789f515fa06e450b8b152132154429b40f7815605ec05780b101d242b42c98591047a1b646238ab7157e196406d8521027e09749bf80f6827f39641fe830507f239a41f08a1681d31b6423e811506260c1c91a83fc816302ac23e8c47015e2adc0bd8abf0052455c85791e314aa040408a85850b22164c0ef8659246a16f406d8521045215fc105832b232e04fc17c830307f22c52057c0ab015e29545ae817b157e00a404f40af805205ec55f80af013f027c56140af83f602ac014887b015e08a459c8c4727161af44fa822c815f02ac0e28a61158502ae0148c47144a071456180ab0a0a29540588a17015e16a425b8a33155e06dc0c78abb01d209444f08982836f141421e83c7077e098c07886b2831f05f42cf8b63027a217c06a8af4815f071456180ab0a0a295408c8c47156e063c55781b716c6217c32380af28862aea057c119188e063c557856f038a2b0c055850514aa02c450b802916720454057821b15fa27d460686bd1845086e213827115dd02be2d381c5158602ac2828a55188e063c55781b716c621844a7817b157e046455b851d041622dc0458afd000a1da44ac80ae836f071456180ab0a0a02c450b817b157e00a4512840f087a045419c8aef03e61abc97d827904ad063e0e28ac301561414014818f079210f20c7c1c5158602ac11185bd0b0a046451e8abb0ad614942828a5500522ce42da8115225e0f2428486bd15fa11dc3b081a7102502c60e28ac30156141452a80291672311c1ff8beb16ae2a02055c11902f62afc0148b390cb2148c0558a5501622fac0db8afc8163311c0558a5503be0714561811900522ce42da8a25142e02c443d822904362bf43b081a7179a27d457486bd0aee1e2c5f7847711ca23140c7856b1575086e05580b112d621ea058cc47142e02ac52a865900522ce455b80db0162086c6488a81084a08b61e48afc8437077c08c8abb23ea0f4c540418d8d821afc204857b0f2222b422b90e4816319646238ab701b602ac08c8aaf045206340438abb03e6086c6cc88c313ae02c210dcc47023219640c68abb015629540ef802916722e8c116878b15ce2ba457e40ab82f62afc08c86590a46071456181230156086c50b90f9085a2abc0c68e07010e2aec2b38c150009086e0e28ac302f62afc08c86590a46086c055c659023216a42948aaf01562d3a10dc853188d07160bd8abf0052027a0bdcc4706fa200c56181c514062adc08c8511067614fc0bd8abb03ee124a0e2cc4714062adc1be8ac3100600a459c853f1576071452a821b286a0f241e9865915fa1094540421b955e4f146d5843d0e660f1c1df87e8838b200c29f8abb0b82280c55b93d1043a196455780db0a2a05f473989f31dd1067e06d8627266905ee55b853f136a197a0a0c3390cb1027e6238b3909f2196428d814115fa322c52a809f150205ec432409f988e2ce427c865915fa322c52a851b013e285c3dd81e522ba256c4ae895f0c8e253c471819f0b5214a459c86c3188e2abc22381190c3e261455d419f8d862c1c55b8a710a9e29f204fcc47167213e432c8afd1916295428d86c30dc613d451290f903da10b455787a50d4e07cc4cd835506a61e2c4e4844712ba257c08c894f11c620f449b819f065210c464e820b0202045c44b809f156d067e6238afd155e069432c8a250df61a1c113820b010a427c91e8abb0b5a2ada0bdc1f315021b0c37184f521f207b4216899b038a10a455787a5223a17d40bd81b11dce1b844f68824828315cc1df8c471866109c27c865916721b8c27a8a8103e60aa41e48aaf0282082c5d08271175a0c7c080819f14aa086c88c419f83da10a43644141988e05ec32c851b16721b0c0428431033e050442383ad14a90aa662384f90cb2146c59c86c3023211e42d98aaf21f229540ef91bf14b6231c2a682a9070516ce59c86c3078e082c21886fc89f32ce43618c47144a16cc111821f155e29540d1884b13ea285c57e84270372046419c81f30d4e20541ac820b04e2304c5d6831f0d3e1f7c126891e837330cc2dd83bf078e06e42138a25067207cc35383590d3e1acc363878709f1095e21386e3077e0ce40f986a706b21a7c359843f0d8e095c92c45b39672) (ReplayFast.packedGroup 6 0x4f402680290312101454a8a2f13f6513c0c58ce10356127c232845f152215d436b8509036a12f456f41ab87a2154209ec029145e457c04f813d00ca169c2de821f14ae2a8420288cb0b322a5209ec13d22be06ac04d80930402027c2ce8029145e1e340c489fb0382087c088887b03d62a442b281b5094a1b5c31d868a8383040c550817d0ada14940c68029145e16d452b81e703460704423884911ee0ecc42784af285a2a4406a94308403457c3de809f0b3a06340818453077e2a4c0d2836502fa2a820d5c13d22be14bc0d58a910b5221ec10f814f040213ac277804d0c2211ca100c09f0b3a14940148a2f0f1a062425784b70dae1b0c28b81e711c106ae09e915f098a062428e84550a5e067c3de80290356087c1df8439165e411a0d5c45526ba06220cfc04d08dd063603e818d027b04f48af87bc831b040c042820b031a2a840cf809f080a192a0cfc10300ca05f40de85ab0ff20f441e38363152a06645498ed906e21ad20c6c07d0206067c548818d034f169c03e808708be14fc47687810e09067e03e8189005228bc0818b09013e15d436b818d010e02144f4820b070604620c6cb09013e04f454a84051541062603188030a7e018c1be86d714062a440c485150962040c0328803154213540cf80db08a60cec53a809f09b6237c27c871b09fa12920c4c06306fa1b5c5018a91096200a451782a90b6a040c550818900ca200c2e08a75043e027c52b81e7034610144cb8a951092324c03e813c83131304031405ba2a2064c4ac922f08ce016a08ec06d0159040e2828a8f04221f0c3338a930ec2040c08e8a030b52018c2948a57165e080436b89e917de42d435e81010f960fd4101411d9522047454782110a421454031837d0dad0476547811d026e2a8208eca8f152204743e18667165e10e40c6806314ae2a4c108810304021b5c4f49185107201942cd8189154248f406d807d094e15cc0298e68831b2a3c52b8667152608441be82a9228a1b5a0c4ca8f14ae199c54982111542079c6f280db15d2217c4fa857b11aa47a208ec103151e27ec0d5821d281614a44498d010b1216ac3de916d079e0c0c18a820b23da0474565818909f2124c19b4103951e0844081821d0d7621ec0328a9108aa147c7ae866908dd040e08186d706fa018c0d3818d1521069e33381030dae295c54985a9034e303423b8bef0d7a27d455041a7951e15ac032942316121ef2081ca8f0cce2a4c52b81a70f862cbc10884790a32040c8ca82031522218c4338a0311c6258c8d880628ceb280c031418d951e2a842d18667152627f44fc821114ae079c8c289f511962ba44698425031919a60268057107d199e1e48a8e8ccb0224291800488bb05342b480ad093d04f655089fb08ba0194a27865b1612027c2d28179028200a41088a8f0d76056c10f80d514ae04f41df8b2e8cb7042408689a288bb1174282c029145d11761088a8f154205f40a0859f0a4a16d428280631006280c1be82a910aa2a4436b821f096211740f388f709f223a453b87048a0b2a843328a5703ce196c3338aa102820844547817d0b3e15b4292915f02b6141406a80f112422a44229845514fa129c4f486d68ccf08445478aa10b6a04040a3911922be217c04f85050c8e333c4278977095e2a4422994308cb70844547838f013e199c080811522321b5c42f86cb0cb5199e0a0815e8ccb050410f811102bd16661df8a92842317442de85ab013e16642c48661152200a41e48855145e2a4c108806314ae1a3441883d3152919862e8887a8cbf13dc031465b90f62a4232cc85500c5194e24085688c9f11dc5f689e88c370234230861a8c970f4454a46278faa10e2108c1ab0222084230fc33b00c517d627c8649090d17be4f484a48bdb11fc25245b393d214322d6ca23006212048b8457f822a056a2bbc9e9023115ce08c89ad094d15860a680a8824f049ca0f40ad824e02b2054c1270151049609381248aa3049c3844229824e08a20b0c1610cb105660ac865882bb057432c415f82be196204dc09b0cb1029605286588127024c32c40a381461962078c0f10cb1051e0a3865882ab055432c415182a2196204cc0990cb1045608a86588223044432c421f843e1962048c0910cb10cf619e8658828b051432c410d821a1962089c1130cb1039e073865881db03b432c414f829e1962084c1090cb105260a486588297052c32c404fa202013a074c0e9149911f62f0847c833f168c0cf43ab846e22e21d3c3a70755153e17a85ec8a9b166c38f45378ec617ba179d36f05e508162c182048a0b1f0c3dd44ab86760b2a244c60d134902b624480ac88db12242364473891211ca237c48908dd04662558118894b129408c44a7894e0462233c4670231117e22f811888c7118c08c409b8136046224fc49f0231127624e811889f3198408c40a5814a0462256c65302311196232811888c3118408c44a38c9e0462250c4a10231124e32d81188923128c08c40938126046204ac0950231027604e81188903120408c447f88fe0462246c2310be111f62f38ab086bb1db41ae445d8a22124a12ac41d04a9115e24193ae887b07cc1fd415382a6276c1498cc688630d4c41540d18b22164c06844298aba4c6a209c405013d0eb651883ff145d0e0e333811883eb1a3428984b10b461e3453e8bdd03ea)))) (q (q (ReplayFast.packedGroup 6 0x48cc73f86ab1e1218cc18b899905a507060218281180e01040c38efb1e523d940e083a9062e4a2c7b883150c3a19c43778e8b086a102a0e0c043180e01040c38efb05963d947948f07046a0a041698201133205a41f086331d7601941918f7106ee07f437783530589061e14582831e0d05a60b781d707021a52099c309050201440218201025707cc03283df026501460218c070502266418483a30bc218d43198201061607cc1b480650426080c597809f0f2a1f8a021c0430256014414082dd05a60ea41c340518256010c0288555062e0c3416940518256010c140805105b60b4c18b836280a30144031812b00860104140843f00da012c119818702d22bca0c3c43f0d064a2c186830b03e60c242ea806502664c541ef8eb71ea63d647208f551eae3a1c01d81f70f5e247487f913e82d310fc34181f3075e0ea421f806502660f7c7ac8f5506e21ebc2a5809f07160852028c12b00860104028854f087d0146140805105b64bdc5ba82951ede3dcc7a382071e5104ae0e08041008605a40958683030e08847b78f4706e20b1437a8aca84430a2c7898f1b06e21bcc16241c18082010c0b4812b0d06061c1c5808d160607041458f1b0f5e1bcc19c8062840f0f8c33785fc83833dbc7a381c105b63ca41f185c7120507067b787af0096391c04f81f70f7225e47af8f8104a2081c3df416982561a0c0c3804b0502112c3099305262a0dac58182dd02d20a2c7238f291e8e02ec1f1840c82d33c4c71c8f0f0e4605a40fb83e313a20d32021c04105020dfc0b1812b0d06012c0c393050085061e78e828b1ee5058e1bf83a302c64f2a021c37f00820a04021843f030e0e8c0f98220830f1ccc140837f14e604ac02581871ede391c7af87af09a2027c4f881c11d76151c1ba41c182de37720c3c28b1c723c5478d87af07d214bc29887ef1605010e140837f0082014413085d50086058c095c12b052a30620b1c5d90baa26ca095cf1905123702021c0410502010c4cc8b0306f60b1456586f50dee3dba021c1d7223d01061408f37008225d478882871dfe1a0c0258f3d0bee061c1bf8a7311764c142ec8f390f5e010c790812b0cde0f7415e888b103a2d34349404394e63ccc79e81f305b617341b38e3d1d66108c0b184d103ee0dec02141879e6e01044ba8f11050e3bfc3418f3d050208b40c382dd008225d479b8f11050e3bfc3418f3d1e721ebc140822d030e3cbc0f9806507be027c79883110aaa440403141879e5e3c8475a81870896184c71e931501761034759412b86fe019411083e107423cc2020ccfb0502010409583a306fe001c53983db12ce0ec2095cf2f0382019409583df07523cc20e0c3b31d663cbc1b7804105020f7435381f3062e0c547908f3b06ca19c479c8555058a17f41c68f3c80830ecc79b8c0703823acc77f8377008201b467d828125164a6c2f08f3b047e0f3c1b4817301fd0f3e77f83dd03e63c849a483e7256108fe7598eff06ee0104797816902560f743538309062a3c8411f8e8282573cbc140806502560f7c1848f30876708d467d82810766301c0eb8049079e4a2c1ed838101fe19740e586db19c23014184812a879f0a041d981c187460ea479781c104010ece1d983a307523cbc79881c18d4e07021d9d3150baa0e2c539800725160ec661584a8870f04ac18a8364830f3ce448187af030d0d9611a82e702ae01b402586c7173a033c2c880d300624b74054815c86c7112c19bc8b506650846419844b16cd04ae16983150422019409583e31d0104ae10882d300ca3ad409584ff052a0f8c7948035168d04ae03282a327060a44151831700ca04ac1f18efd1e56112c37683338e2e018a095c333025638ea199c3e300c9084616980651d6a3c8c18a82111d090b4e2e2828f87e60192108c2111b7601b4151929b1e8e3d2c3558f44842333f414a8b471e8d04ce185806502663d1c10883091e8104ce147830d02663d2a147c28f041504ce7428f2f026638fc095c12b02b90aa6304882282673cbc16d82d31e023d247a286010dd219b4099833301e2223c92788ff0d223d0a147cf2f1b76055c14782db1e01084620785c505ea0f7c797863b081e17141868f4b0dda018c108827104160a4478082dd0e2d0856524817684230f7c797840f0b8a0c347a586ed00c60c2c1ee82350422082c14a82911b763c04025928b137618d459782030fce027a108cf2f061a3d2c3768281065e22445c5829f052e36ec1c38f0084070f742018a8d162210443f1821514bd08067a98f0305223cc20f5c3b107460ea41d7945d19fe2d4c2c78cfd07ee07061ef8064836b128c2f6418d89ee250a0c4c4b70ba504f64f48123094a04640268b7a80cb0194081d15f013d01965508405152a16940c68103027a1ccc3ab806502fa2d7c0d28598827b2a840c6813d038200142028a95020606f40d58029145e2a840c6813d0f52070400281b51f12019429281890dc607ac25084930f0e42ac2dd8a83152216140fa92590a0e1b5a0f5c1031542063409e81c1000a06d47c480650ada14940148189080a2a54517878d0dc612941df847713d22a4c4ec91b48383062408181bd0a42148c28d8a910dae21ec25b89e922f208a20dac4530052101454a85a5031a28bc08183bf152606944658a57036a01942b6817d1296324a0dac103037a) (ReplayFast.packedGroup 6 0x3d74063824510d243d479380ab1ed209ac20590931e2e3a2418a8f508157010c0638329059600ec7828157000604ec93c80470f0e02aa09dc043018e0ca41658f051e4e02d4061911b1d120f841f78f51062e3c5a07ec0431e0a000c7ae8475048900de7b280431e0a000c7ae8045018e3c9c78b91c704d621a45f340038086031c00180370272060c07e413985d6139416540fd80060acc8af800301fa0b947b3809f0f5e3db43c08f6a81fb03f444490fd006e131400180431e0a031c7938e4516c207dc1058eb90d3636fc09c81451d1103f601b80c71e4e03f42728e4501760afc15d867107c204ec7b440fd83fa3d9a01bc003018e010c782924f01fa36fc01b81c105d63d9c300824910d243d40fec0c71e4e4a2448180bf07c23a241818f508383000c9278dbf018e010c7828f2703820b9472281391d120bfc78b834b060e3da20e0c003018e010c165803b00a6468a001c0c700863c147b280031e6a0bac165861109ca014c23880fd1e9a3db47b4870322be4962001c0431e0a3d942fd80c71e4e0cec00182f11c8a184405d803d038203f4124886910de43d412381fd07c23d4435d82ed1b7e04e41818e8883fb0b0c204866b0f521ac20e0c0030086031c17884e10b79000e00184e30b7904d6240814d0231000e19d82e51ece018c7b286e51ed2000c02986bb229103f60218f0506f20ddc7b583c11d71000e06380431e0a3c9c30a8f6b0f5e0de41828f5107c2102445688ab171643d4137800327f1039624081188087010c0638f271a020b841718e451ece04d4153804b01ca3d94306898703821b8c0f58f5d01fa208c314814d015a05020f5c69b0e8107060728f650086018c0c1c7111ed903960218135054e082c1718f6705c239140638f2701ca3d7407e863d121d04ee1828f50826b010c1718f6705c239140728f5d09da02ac2448eb903ee060a072c043054a031c79382e31ece19bc1708e4500b21864539931506fe3ae44978f4481573d946df80ab1eb9010e01d804305ce0392021c03b1ece0aac0638f270cde04d401d824d0496010c6df831b06323d4478b83e1057a221443c890912e23d9209ac03b049a092c09a82e712e20cda09ac03b01cb0aac09d40c7818e0564072806306762db409d803b062604d20acc15905b20bec19d8f671ed2018c20f86e50f0e3d920acc0c71e0a39140008f3516da04ec01d891f02b23da4435888f065e1bb49a0415994ce4d020a2c28505fe3c5a09cc10102520562072c0c705aa0b7479a813b1ece00ec15780e4826b0b741578336818f051479a800105be3d9c16d8f05038200cc3e3886b111e031c1898135027107060a28f3505be0b6c01d8001018e08dc00b81f306260c2c1878a1b1ed204d419b8f171ea2189403185010c9a0e54597415786d60de41b683771ed63d1475c877327d9051617c80c785ae031c11b8d010086051402382db1e0a0db41bb8f451d7205bc5fa814d006105167448001008600ec16d82df1e0a3d9c9b9886922460a7c78b9269268104ee1cd81608273000419740e58dea22fa020c71d00c500ee1058001850201040728001007601f4109821705123c3c78b813b02c203b4225829b25ee3c6c1bf8f1d0dea081c789403b80821e1c01d413597120fb479d86f51eed00ee09a804103d60104000813505d600ec1408d07038104d614081350896080209ac04100760004165898709120dfc3a082d3026a000416580410f0e088209ac31b16d900ee09a80630502000407280411b6e08546dc832b091236b409c844b02ae366405d803b03ee037441490f5120a49ec1f08dc5063636f209cc0e500820854140800112ca10fc12982110f3a027a09ac2810002039402086e3026a36dc10a813908960a6c6e1838d06fe371c1038dba826b0a0400080e5008204d43858707087e05145a28320828b010400082810e1625941758259087e107438380e5063e0c84948814503fa272c05681a925ba0ef42508569143e189a09ac0e50e1a0a04020813508961c0427b924f044300040208f2d1c963db47bd8f630912132c01f8cf9161904d602089870dc600047968f790d060dfc7be82071e9d00060728001042a0b6c09a81399b3236e40b081391b7d04d600080e5042a0b6c1108f111c7204d40b042218512085e9fa8040842b2efc109c213050a0a2477f421381ca50f47884203818e49e2000c0010403039438687870081000602089871d960a0416d8489000207040f5c4f90f0e22a403141c1930e012c3bf83d3026705345b9400199f6000465640e58082039409982a3077e261a099c0e5050204cc021418795ce0192099c30b062a058c169412b808e06bc4a880a901cd039609980410c5a0a044be818706160c24798821702560e8c186827f12fe00841da8a8701ca1f8a0c3c13319f601040c383a3168d061e020813319f60b4c1d48b4682670104099818700860a8c1d183a905a5061e0208133050218b418a936307460b4a099c30b16da0a04020830b0c5a04cc9458042826704cc185804304f20c3416f804700820a0438c8781074622540eb8b73094207aa099c30d05be018c5c486f50dde3dda028c3470f79010e1ce815e80830a040208043030e3bec09982eb06120804028812b05d504ce0208043030e3bec603828102660b2c0e082911dfa3c1437b806309ee)) (q (ReplayFast.packedGroup 6 0x3c41dd837d00c600a4027807f010602fc083c51d15da2b8c43f8afb082e191205fc20b04960eec19e8115009e0dac0b0832d1f2e3a5c58d8869106a041c05f8ff503e62cbc21c901082c322444468b8b106a09047468107017e3e340f98b2f08723e9a0aec8cb077e2b8a0a1c06315ba00a445e8ac88143082c031868d0f522b5c45e8641154a1af42158b1c807721ec1c7809f014200ec0a080e701da057c086840300ca07cc42a85bd0bba10c40184113885e0bca063c37d00c500ee2de838f013e100c03281f30142039c02381510b0e162421892bd0062024401d40a18282058405080a5007502860a0816100fa057408080c710f61aec027811301421aec0a1887f15ba144400041438286089c1e59118844f2acc6658ad682872b3c24a8aec8227067c23780ed02c102ce0a080b2809f013c10f838f013e0444602820681a7087c2de8585022614242b28892816704440ae405b843e21ea027c24904d60a2443f804f1612027a027c249051200a457d878d040e095c124826b051221fc2d3805b01662acc0148afb077e2b8c506804f0dc607b4216899b03e62494113859106a6082c44d8ce10c860cac04280af15ee034c4e480d50286257a144c04f005209ac1df80db22be027c20180650512513c4cd87a326122492144c68d0b462b14564899b0ec21e342c888db11362b72135c029016609241358ab3077e2b8c0d2804f15f60a2404f878d080601944cd859111362bdc8bf89c8851315b456a806506860bda135c26b01b60a2462780650806079404f94010bfd0a26144829b80ca0a2e20181028513013c13580db0b3e149405983bf15aa266c04f8591113600cc25881f509662bfc90f88d684d7036c2cf8257049202cc02786e3077e2ab41358aa50ec20a2456a899b07ca1e2c2c888db11362b5a144c5b50b3e14940328b2b03ca1e4c4ad8a7d11a22b5c25781230ba509ae0598981189e10dc03285cb16a1089e0f68ad51412089a12bc3d1009e148c059820b0aa22632124c0b3009e09241e8820b04a31544332424983c2027c059825108c2081c0f6842d13361e949b787a3130624f4251824884a3078404f8251040e07b40da85a904ae16c42278537085a214212bc02f09d24af425c8a0b0926186a128c5a90b76078404f80b30eaa1d1c3ba878108060194124c1ed085a266c428858d036a11fc09a8463148a091e0548118848b16a4274892909dd08fe51186a912de025c2d641e18ff22802059c21d21f201941c781e0812b0254018404f80c6013c10e9161013e43e410340ab8baa1764600404f80c6106404f80ab07a2082c059833b0832027c401838d042a013a116c1f300c9088619d880309f2281c00140b386fa02cc11084f90a322632110c33b10061e2450389ff127e000a055c0631006280c1e885510b7613e42d38221284e129417680aa8443154440185bb0b0613e43bc81350152006c001421795ce081a050c0a1007508560f98206842714b42c5858f10ea00c2108d279028108061e48a7a83c706b432941e18806027a0e3c2c713ad03060c484b70242049a019cad700662b6c202915f1585019e2078c9c806700a456c81c7159e08040198ac315aa2c241df83d100ca2b74566854115a500ce060857d1426100c03283bf159a06940148ad90ec2071c567842d0b4a0804059806300662bdc06d84b311a6235c0f986ad0d4e2284436894f06820d4c1cf9191213e2e3413286bd15ba016c6708326806703040f181e10af2284c2018065077e2b340d2802915b21d840e38acf085a07b410085b50166018c5088a1503e6266c35388ef0b1a16441a08353137a271c4dc8ad31326021430e8767042200cc2358add0ada2d9464986970c061cd442388a110da23d41cf919100ce2f92060c3bf159a06940148ad90ec2071c5678201018246444ae894f0426427c5c68af70c0e2b72060c40300ca08540604213838e2b3c10084030426019210ac1c7159e0804109c42d0d4e0efc56681a508762b741c0944e818300a456c80b300c61b0435f840300ca071c567842d04021e343538353133616442c681f311de284c1df8acd034a07b42d285b51422285457b89bd138e2b4c04289b913261d9c108803308d62b742928b6519261a5c3018735108e213487285cf11ee20f41e180c10969084621681ed15321b6c2b2881a8403087c088838f180a08020e3c02915b208445618b09038e2b7458093c4816702cc0148213003902ce05988030ba21702109c21322022b0c56b8a0310062bdc29f91430b822b7410f8acf004a103c29a421381662b5c8808ac31426280c4018af7000613540438add289e169c3ab819307a223b42a8847105d22f5a108c8cb077e2b32103c40300c902ce1e98adb00522b64059840521f22b0c567879b0ff22b9457b842507922b32100c06508062b0a001c013067613e438e871b0ce61b3c44c8789284e000c49e41fd9c3a1bc470b412d825a095a0fbc631090d070623f81188307014c507415794621b0c56d40398a5e00e20a2c2c1024904ee443871500c503f62b284a4818f050408a815c81570cec38e40439516144457040038c221292000cf6d000621a487a80ab0002031c0218f270f0e471c1808f6905fe102c744400380863c140018f5d008a09bc4f740ab81560f1479a40ab90f603f40218f050006) (q (ReplayFast.packedGroup 6 0x13e012809f009e019a04dc40515e1019e35d89e9013e169c00d8231022a17442d985090dba16442c98405105a10f42e4921a809f1aec00d840300ca101430b88210451009600d804f00c6040c3d4809b0daa2bc4292868d0f7a00a451881f515b602740cc8b3114c605744f480250a42019c772822925f210b4492812312f500960f9801b022a034c2848b370b22164c932802482bb026c00d804f00c6040c3d48af10f7a00a436a8525146207d456d868d013a298c598819909aa147422a88e7022a3b9476e84af0a16184492c409d803628c487c8b3703be24ac100409b880a040a04ac7f922a5013e00d854b07fe1014032841b013d00ee04e80948037006c027809b007501fe2b281cf023100ee01d801b009e0f4c1148ab300ce01fc56b4143897224f204dc5a9013616f2087c93d03c5041e178915f155503ee4f48189060e2fba04dc3d30451020e8f585be8077006c01d804f037a08a4033803300ff1454000406786fa018c29080008077013c00d81bd045221ec576802915f60e3c0ae809e8037013c01d85d100fe019c00d85a701362bb4559802922862bec031884b13ce020a04dc01b0a7e026c050c80300c5026e00d807f0052026c2ba81028137013c528810303be050403f85130dc6026c25885a30036169c03387a90d1a513c3ab81791f12114c26988d311ba437442d8b63080607e4207806501aa1a9c1c288728137006c29f807f007617445898b17005215d4552408380ca2b9c571401b8036457c04f80290106019c03f804f0442018c050804f0076174403f80670052006c8af809f0106088407d809b00c6050453f84f503be041c57d8ac9004a1b2c201840f10be019499f81f30202056c64e832305ce1322083c78d109624ac0328ae715c62b142928a7c81f7018c53f84f514822acc5548aa5037e077c083409b8052006c8af80830442018c04f806714fe01fc27a803b0ba2013c07d81df01362acc5548aa5037e041e25885250f1a201207dc063013e02865288b6f15da14940fa409b8106006c0338141032615cc23b802922be0884031809f14fe01fc01d85d103be026c57d8ac908061a34289802502fa01942078ee5131e1a9a04dc063109624ac03281f315ce10fc47d8ae301aa195a041c01b00ce01fc27a803b009e05240aa814f0136024c2288083072e10fc8e48029036a084c26681f300061b840878337064a12845bf4083a2be00ec033809f05da05540a7801b0126026c0a481b5040e11440f98ae70d3a03ec16582992571000e40180028037041c05084fb05d216bc04f801b0c92450c2c385890106081a00dc10701420ba427d814105ee200c01d85d10502006c38d86cf0fea22648b1401b8046006c5b98a068143040c031802905ee18f403f80670b86041c3438141050213d401d85d10142210446791670f8224d445b86f90d860efc57f410782820bdc140806700fe13d401d85d1031e027c0e3810700c6170c05088411192191c541806700fe13d439987571102050c43f41c780760504033818f013e0bdc140807f09ea174440185c30142022c002814f042a10fa050c0a11565064e0768414831f1fe44f141078282107440587190d9a041c0b0c08d0be2450c2c3847c820f085417540bf885e0192033c07f00ce11e450180630a2e03c42d4828b00ca05040f989c70d3a22bc105863d020e02fc239410781e207cc21f8687059622bc16484510fe213ac57c8241095e12ec21e881f06a61af40189229021a0c8205fc141088a041c234846b00ce03c401d85d102c20b2405f4161888a041ca2780f10cb6056a05fc93d0eae326c4f581c716e5019e14d80670b5203c405f8461020e03c40a082c91416128c0e04107828224b205fc4a70fe213ac382847f0b2612e42498083a57a282a033c0f100760554033843f03e60a6a033c03b0ba2013c0e1809f0052019c52080831549019e078803b02aa114422785b10386027c2018065141606d422f8a031556114c014814900fe13d402780bf15ce16a45018a59158a07cc033818e817f069434b8ac911962dba03fd15f0076174403f8029154a013c520809f0107232c10b8aac80ff01fc041828b00ca513c0c9818b0eae3e248af837d0b4e04540f98141017e041c49685dc820f29a436c86dd141502fe9b0868e810700ec2e8803280ff00ec2e880330052013c1be811500c601fc05f814102b6035407880ed0106022c002851d15da1f7443f40bf822a0df401d8155029e114405f809b0312024c2d989e90db21b7428485850b2212fc2dd8031020e12948e48f1f072d041e3c0810722be5072083c25506ae478205fc03b02aa053c228807d05020df403181150ba2013c31e8161033e089c5b980212482048453485910b2619f435e86dd048202fc0838687072e023441188188483114434e843d06aa17c2083c065017e041c37c81a3126224ec82782670481089e0cf837d00c618f42b7807d009e094c12c82cb03e6019405f81070346089c28684770932231c467904f0f8209066498ac8844f0a0436e830d05521a220b0c5a923d612dc8868b7280ff00ec105807f029e271c14d410796de2bb422a840320ba1fe404f40bf8a3a2bb443f8b0f0c8901fe105833d06fa018c08a8029009e056c1dd80f101da020c03f81070009020e4f4857280ff082c19e811502b6) (ReplayFast.packedGroup 6 0x68496e807d00be44b4038823300b200c417182e10c3204c423989b90286078a038c1a10466016496e805f00fa07c4018824b0c3201c450181db03d60b340ff81c5021d07fe11980590062186402f81fa83b7082c031832b25ba076c11980590062138c2dd820703a600ec3a081fe840f017c0e281e309021dec08c41eb9406092c10581a10466016496e805f00fa07c4018861900e210fc2d881eb047a24f416041eb80c60cac01d81eb03ff148c31e902083e307c407580d902ce10fa0edc61900b208cc01881ad03b600ec0c6847283b74c540ed41fb927a05320e2c0630416148c044800c834301c403e899b00eb08a443d407180e201d20c6d2f7262a2452098c38d0a8501d60788141031a056a038c0f100fa016430c805f046604c42c481ef019e2ea403880750b6224f42b4418d831a016430c82330262033c035806f034104c6078805f00fa059c09841a181e208cc5d485b115bd0636078807d00b2186402f823308e6024c0fd813080fb016430c805f0466161c2ca87a11306071422f847f040e03c40c6894305ba21ec330821f144e128c2b48119026a068403e8149272e42d4018835307e6103c0df812301be0274081856d03fe4e72108c3d30151081e30c82331306071423f85950b0e092c02c805f10f6289c25181350ad201fc12341c58c320164239824b262a215a0c6c0f1031906e638281c50371080603680a883f3149c35d85a7239d010e39586808037006c02141f580364ab20f2c01b2531060600d818083bf006c45241d7803620220e7c01b045d073600d89dc838f006c58f41bf80362cca0dec01b16b1068e00d8b108327006c279418f803644fa0c2c01b120105f600d899e82f3006c0c240dd80360372070c01b01c1057600d8ae082af006c546413780362a2a091c01b14c9040e00d8a8881bf006c54240db80362682069c01b1339027600d8a5e80b7016c1474081802204b4030c3e117ed017680683df2021016e17783e107be3fda027cb1902b500ce019833522be1ef452e803322be013c32883370c622e4c2ea876721b608c407580f1154e1e0c1ec82290b81013e00d803300c2018c2f0915f098a013c0178bc509da027458f80f100b60cdc04086330f7a0b6c1fc83fb05560e8438290910a4621dc1bd896c80b7006c02784ed22be018403180f101e6027c58f809d178a00bc01985e10baa2f4416b82b10e0a1ef41fd805b004a148c02e898b091e1ebc82d409d8bc200cc11885df1385013e01985e10bbe08c44e18033013a013c1528336809f027401982050c5e18c42b4824d0baa0f64027826308e502c621f8337062608f204ec081066a00ca02dd09102de44aa019c01b00c2018c03384ed006629cc1788b1f04161d9c04e805b01a6009431e847f0161034e3c190aa80b7019c27685e10baa457c459806709da015c9f0805b013a1d9c1058a7300c2018c06980db0ad203fc31886e681b7075c06f40d38462034a04ec06709da08c404e805b00ae4f8431580d392a207341ed409d80362c7c03384ed14e61e14041c78713810206175915f102d019e07880670f0e006c3b380f101e60184105915f163e175413080630bc2020423f81b50232117c3af92431d8a020c04ac1d910f5020e07980f10bc22d1405483db00420e841b3887b12f608a2040c63d0a4602246bc8005029a02b2033c0610416457c04f85d500c617843b3806721c2020422f85ec810318f4291906c80cf128c29187851505018619d88b080b713b401384bb138a24e2027c2ab023100ce2768a73072d00967648eed06ee3efa00dc029006601940f2806700361ef41d683ff0b6a1e4c36a85250b3e013c531805b11d223dc257801b00ce1b54531856d166200940e1803300ca0794122405b8036019c0198065004a0ffc36a87bd0386220439987f90f71013e0198065003600941ff83ad0f7a16a41e48a7b22ba25842218de5012a292a019c02500b600cc00d87a900c2101402789a680c31134019c0251406018c00d82310066198401490f90102027c4d38405166e077c495855914f62b6c1ad835900c102060408024806700a4012803300b7020404f4033804a006c11887a9080a269c02d8b37119629ec1ad8359006601864f08993010500ce00d80251406101403187a9134e298c02d8b37119629ec1ad84270346077c0f9823100661564078814110f610fc16582c9132632741e38b2d0292082c53988150e09016e0128a0300c6006c03384050daa298c3d489a70ada14943c6805b1456266c0f6842d0066055c3d180610a3604048de88e9126222044bb87af08a61be437d863b156a0f1c53d8447236a026e23b84a480cf006c01281370b52019c90d87830a7d019e00d8b09013e00a420289a7105a013e49286a7166e109c4658a7a804b00945848025013e013c033809b00c6006c0148137006610142ba8a308137027c00d84d880cf006c59d8af0809f027c00d809b009e00942d3801b0462104c30b87bd03e6019c04e80d3004e07bc06d810308e24b247c4867f02de49e421e8969022a164422b41038ea62f2206dc0250b4e0274178821105d5034e01285a7003648640ca890d259102769178b0a80cf006c1be80250826185c3de8a63009e169c11893611412097c92c859303e207b40f7810b245e45444ac801702822e1406d82291b31))))) (q (q (q (ReplayFast.packedGroup 6 0x7541144021801a005c12280c300860c7c15c87fd022e0b1c4608021134605bc0b581c70bb6068c4c883b8822f082c0618043063e0b1c3fe8325057209140068017066e277c16f804d00d204bc08b84f708e2127c05380a5127a157c5538639045217c41ae85690f064eec0af41178186010c3fe820b063e0cdc16f800d048a045a097c00d048a1c6c08bc117021f457c5a040c58e360682021c10f085a030c006820b0086277c09780c509ca1e7409f40c5808604bc029800d2346277a021c42d048a003400b804d0086149c0ba80c508e21144165849f058e24f45534175856a045e08b833680870134122800d002e07fc92a8473229208dc16383370abe127c04b84e109ba070c511803103d2010a087c0c3048a003408781ff061e082c0f0804d24aa11cc8a48337014e0294272817483c300344ef812f00a605de2398382825f00341cb812f0595043e061800d0416043c4ef816d8f0e14fa097c2df061e013a087c245001a013408782cb061e05b4238812f014e05d6114872482db003408782cb03e60e5c08bc1c3027d043e06284e5056a0cda062c04d048a11c491980a504060c82061c0c3053e082a061c00d0306030c08b80c50415032631681c0818b0c5400681830612005c138827504e60914006813908e216cc0ff8527059608d40b680c50192169c29f9343139e043a0b6c245046a17c409c84710b6607fc16582eb0062130c0f087eb0aca158c0b6817506be07aa0bac5f100ca10e448d81770b1205d4488934b0e9208ae0e381f98802027a0bbc91b02ee1f345828a190d6105b60b7816d0a7a25a448b843883c304e48d1418380a601340b3c2cb0616013a061c00d0416059c06182df05420cda061c1ff02720c8c0619279028e1aea0b3c00d05960c2c14f804e825f02940ad411783060914006820b04e209d41398117062a0c2421681ff059604e402984710b6604bc0648167061207e40ff4167846a09d43cc813f87a21ef2097c053001a005c11a85f10a5600c426181e9025e04fc29c89a30b2e1e643de413f97b624441ab8f810f7904be29e874b03c1045e122800d002e08d413a85f1022e059c394813f00a60134097413f84e608d40068031027e2f6c3e2823e82cf0a7c0068245002e08d413a85f1049208ac08b827302ce08fc09f8053025f0b2c185812f02b504fe11a86db027e095a08bc117058e0c8a12bc23507e204441859279059508fe11a800d0272118c163830b047d059e150816684ab0b1c09c4167933609140068017046a09d42f8852b04e20cdc1e88361003207a40b38470845714ac1398235048a176c39881c70ace158c1158b7f00ae0a7c19b8a9f023221142384249801a1cbc39385db048f0f440e34183846a09140068017081e060c105827104ea091c0d189831335060e0c182750415060e2078235048a003400b85f1048e082c1388273165e07cc1f9898306be060c165424793122d52122c6110c160cda120c305089108be1808a2883e3244c1a482fb07c207c2113c0cf0c45088604f8217826e057454b80de842b06ec1ed85690ef20e9a0d3c1a71681081e0299279018a4d0a0ffc2eb0e420b2a0f8c3cd1b9a10847c741db87a6071a0d3c2f505e106361ec911e82bf0f440af405f872e184402f8a7908d9057e3fd81c681630e5c1758053040501c61e8801c80bf11c40298b4080b30c344ef402781be04dc2ba815c801b186402c815f00e2457c539805f1696076c2dc818d045207c40ff9227004e07a4401800d08be49e489b88bb07060a94058400d83b6200c031815f00e207c40ff92270042063402c861908e2049c291800d034e040a0ffc78303b507c602c807114e6057c0c6861908e60e0c8e48a03169608a40ed85b90052457c53980590c32017c11982a505561df40f881190aee04d409f89ed066e1ef44c1816683e312b40e041eb819e25a20c6c1db0c3201c445d818c83b742ac5bc418d80e229cc19e805902be017c0c691a307061cec3bd86510f0203c491381db004205ac2b4857f090d06360388a73067a186402c818d0aee11c4078857e831b01c4539833d031a039c084823c831b2d2c2dc821f00e229cc19e861900b2057c11981eb023211c423980f1047a07c449e87630b6206320f8d0d512a24eec3c188c083d7200c0318b4b0b7200a410f807114e60cf430c805922be057c02f82330ac607ac0f8823d06360b0419b8aab078e057421c80cf226a165c4e7878b08fe040c0ab844701bd07c62b1807114e60cf430c805922be017c11982e701e20cdc2388631219a1ef409a80ce83d7158c0388a73067a186402c915f00be07ac11e82e701e20cdc23886310f7a04d41ea41eb8ac60b041198297078e1ef41eb86310ff907860f481b102ee1aa4216931283b7016430c8471122a11ca0d0c9b700c5010e2b4859707d61f64021418d806613bc25c848c82bf01c41ec8a72816720ac0324093816604440738a0502be024c018407180e247242d38b7c823f04dc28a815c80e316a430c80590496063423985bb0fc24c541e9807100be0784014877d0f0e04d408f837f046608a450f813f0bd200c455e890a823f01940d0809f1406040c04e80df038a047c4f48bf2838b040c04e81bf023e037a0d0c21f1695050e24b8549093504c681587af205d043e3e8843880fb00a406f40718b52) (ReplayFast.packedGroup 6 0x457c91982f11e3e1aec2d38a09043a032c092402d80c602bc105849100a10086005800105f2005419d8141001a046c4f4850724f2041a000c01f002a002c19d8063066a05040068001085214342418bab1806142c2d993950aca158c2dc8591097a11bc238875b08ba00b412f86e704150006006800b066a007c010820b00a201dc00f800b00020b5c1938437066a082c19d80630042003417282230282017c0df906880bf182c248924f24aa1544411819100cd000600583350416008400f833b00da01ac0008e8f050a0a1c002805f1d4101ae19d8e55050a0a1c0028e6d00bf1a6c92792550f0a2452000c06d00160cd4010801f002a05040068129000a000410e855101521244105833b00c601ac02f406d80160cd41058021003e005419d8063028200347468e5102520014000821d015201b402f40778042002c19d8141005205740df93d9013901d60df8fb480d701d46bc806a80eb0a1c692806a80db344c035c77d029901860a681db0151017e29f8fb91fce41dc8559255050e26fc17690668043002c19d806300420502015c075015d007e00582ff0676018c0a0801f0043148c2d98180803f002c17a82fd046a005419d8063066a050401082e5003e01b408e8491093e010c03283f3019e0fe42c6802b251604ac07c402b947603fa00fc00b00420b9417a82fd0676018c19a801f00ca010c305862d1046002c17e82ff0b6608d4064802b123603ba021d04d07c2400c80086e5200900ae010801500160cd419d801f00ca00ac2de800500c6050410580850206057406f85030309007e002800b00420b9417a82fd002a0cd41f98043003e118407582d100be48a41a9806680bf002c17e82f507e600841728235002a4aec1ea85f100f201dc408401f80160bfc0108005008616cc17a82fd24260b9411a80150282034400f91490a4e03244c18685040d007e00582ff0042001402185b305ea0bf490982e5002a0cec0318141065218548549279013e007c08982168087002c19a84410281008600582f505fe005419a8141001a0bc4308802108e24e5408e80608043003400582f505e2184417e82ff046a005419d83350282008402191490a4e020c02f806500d6020202fc22700bd020e036807904f22d1c08c4043801a0bc4308823508be070c26e85b100d604b4021806507e60e240b7808304fa17c439684f10339020e0678bd280d708040e980008043002c17f85b3001a0bd41788611046a005419a8141004216c4030806d093e084c100806d046a01ac13f85f1035e1dc2035c63517320002030c5b105ea0bf417f823506760504096800500862fec0328b23037d008600582ff0b66003417a82f10c2200548a48021001a002c17a82f10c220bfc2d982350676018c19a81410652457c036930125f209fc55c822080bf18448a485272426033c985402185ea0bf417f823506760504096800500862fec0329213122228d40df401580160cec03183350282003400a8053009a008417f82f505e2017c0028bfb0416021404484630b6600a48af81cd26020f2413f405f8a46118c2d980ae808701840024021a2be0134005833b00c60cd40a0820b004219942314021801a002c0a083350042082c026805300860146074800480870cec0318523015e12742d9850705f22aac178402180160cec031833502820034010820a805b184430a8ad080430134521852308c615dc057400b801a0084021800b009a060c489400b80860cdc122800d002e017c016800b125a157a016c00d002e010c028915f00d60534016406b848a24f43be892d0e361772016c02d00420034028915f048a0a0408b856908fe11c45b9813907a6205a016c00d0086008402f8051048a0a0400b85650ace01ac0e88639026602a4049802d0106030c19f82cb06ba0c92016c1d100d60f6c0e581bb005a05cc44c839281270444a088325041a024a02fc043066e01448af824500420a040068017046a01b402f85e104f604fc98c810f059604e4358871b049e00c407382110039043e140813f00da4c640068017046a24f48af81f305be1a640d481710266000c01487a7021d017e1228021050201440068017046a24f40af806d0be209fc295856900be09544a8415f8aca157431b811680a30914021833700420a040068017122608d40b387210fd618dc00385f110020efc1d18050827f003429685270d3207fa097c71b00c5045e2b4845d093e3fac23881152729030e00680430042244c19b824509ca0b7c238831f093e0cfa041c5f1091a1144a0883bd1689017e1228471001a005c11a85f10a56010c01082810aca159c03b8fa302320edc09581b305962c9423d4043848a003400b804322be020c0298057072e017c23180030d61017e11d805f098211b2041c00d002e09140108281008624f401480c308e211cc09c8a0310f642ac29382c710461e043158b3514462544460808303920b0456040c3a2be003400b824500420a04021893d0052127425180030be214ac2b4823b25f245245a082eb0d761d1416388c1154e2cd46088083864a0c8416381f312a210e2021c23702da07fa015c4e30b4e4522010c24500860ae408b80210f0e0cc2010c2450416045c010878502ee015c00683d10106071a010c1170f0a030c021831f05720c9401088c100ae3384015810d0d76)) (q (ReplayFast.packedGroup 6 0x10e2d4801101e6457c03582eb09d208b42c58061045500ce2d486750b7a00d4017801101d608ec03582db05ce081457c916b0cf604b40e680330c66092c0c0820b00be26ac00240358cea16a40178011047601ac18d8317006a082c1958043048200341028af9036e45ac85587d70b7a04b410080330c5e06d45cc81aa808719d42d4802f002208ec03582e70b62139434485230b7606243eb85ed019d00d6017831706360c4433a85a9002203ac079823b00d6010c17589df027200a42de81d903c601e42198209006a030404040358cea00bc11d915f00d618c42528523044244c401a81c907c6355a021c6750b5200bc00880f322be0034173820504962be4529916b006608ac03280ce805f004411d833709ce0b9c0179395136216f40f18073062a010a039c1d913bd010e01789b1002208ec19b81e317de120c242844f22be03ac0798b5b039500be11d8011066e457c06284df09ce13942d882df089e03ac079806b005e0ae418f8323127a2e7c03981250a5a06c40f480ff154e05c4243822b00c21c12017c02f22be0f640f18215015d00be11d8011066e139c32f85bd09ca0b7c079806b04160cac0db929103b202a2008c2e105ca0b5c33a801110f601d419a800b041600bc5e2916b00860bf403d40438086030a03dc23b03b21b9a03ac30500d60044183867501e60cd4180820b00f601d411c801110f608ec0ec811880eb0b8400885a900ea0c1c1808335041601ec33a82e50aba18c42438121093e2f140148200824303ac079823b03e21c1423081ca80f721ec33a806b035a076403d8665090101d6008867501e60f64090820a802319d4079806b04a6078c03a90b5272a06242b285630aba148c00a830516f605cc0088087130101d68af81e304a619d417282e10652027c11d806b098a096c0b680af040e07bc0c0815d066a000421b820b280e26a40df86fd23fa01d20b6c25b03c6094c33a82d705ca03ac079804302e605b4511425b83c60c1412d41e38b52078c035425b84a619d4170823b00d603dc19a83010416096c0c08a4284b716a4079823b00d602a42a885bb0efa04d2021c23b00d60604021425385fe19d417282e104760cd4183820b168a1b9a090c33500d612dc09080fb0473148c056898c845308ec25241e3845216f20cec19d0205074601180a8833b28b4035410f8626013a015c06b0a4606740878253017e1b7c11c811d0186163c2c981170b7600ac3e981e303a22af423184ea84b3003416e84ec84af054c25482fd000e0e8c02d421587a208aa040c6e304d10196040806480f301e403240758dc601d20d3c3dd042901c637181a680c701c403141eb83d6019212ac6e31045000e0018062803b007403140ab8156018a129c44d00c9044e089806482c30584031424f8bea018a124c34500c509163718b70847f2cf403142278dc62d02111c6e307f9065e0cb806284430f7461641818dc60602009c01300c5084639f806283cf0f740f3420d8dc61772103c3dd069d080e2558062839f1b8c0e742018dc627b20ffcc0100c507ee3718a0883e7266c03241ef87ba2c720f6c9ff00c507862d7806283a30bcc03241cd8dc632720e5c3d500c907261ee9390837f1b8c0df41a387ba068a0e2c7f500c5070e032917300c506ce5278062835f288403141a986e601920d0c71300c5067654d806483231b8ca0e41838832018a0bbd3ff00c505d62ab806482e7381c0324171939e01920b6d36f00c9057e3719300829b1b8c55541458dc64be20a1c6e325f904fe51b8064825b1b8c866412b8dc61792094c6e32599047690980648237450c031411783de0192087c7a100c9042627d8062820f1fb403140f98e06018a078c70100c503be369806281d3198c03140d98d9e018a068c64900c5033e37186e081971c6403140c98caa018a061c3f900c902be216806481270f7421c4089a06e1ebc81d4023804607ea041c125028a008c49e406186d60f443be8060810307cc089842f222101de0068b3e80d701ac0e1809f01e2050403b800b0fe2020c16e8af90102266c1fc876b07f6109c1a0809d01be27540ab408180ee002c0418af901e201b43f8806b038613dc032809f0b5219840148837010216f2041c077001601ac0e1809f09ee050407882cb03e601942d48661005213ac2de84b70103087c0e2407780d6070c0a080f1047601dc16581f306220c343de83d1077e082c1078029034501de03581c3028203c4228844f059224f427b8063001a0b7457c87f100da01dc04080650f7a094c2d48661005220dc4f6810301be0574553884b01390206078806b05ba003457c807700da1fc40a08451089e0b2449e84f707f20fec18d842f02b6012c2d4883713da05342b48173006101e621681ed063a0fc203bc109272d01b62c1858b09d501ae0788141003f007c2764067829a0b040ad4051a0be406c37b9058805b0364032401f801a0e5a00ac14d024d002e010800b02820cd419d8001005a03ec0c0800b066a008400a800110f6007c0ec825a803f003400583350416007c028405f80d22f8c10e8124805b018c08084530416148c1e1883b011218f48b381428043002c00082f9002a0034010847108de184430a86bb05e2304446040218016000417c801f002a0cec19a8141001a0084031820b015e00b452180690152) (q (ReplayFast.packedGroup 6 0x2008c0010022085a038c001002201c2013c011004e0002078c255000103be008819e81d7004423640e983fa0002072c0010022091206cc0110fe503460008011044d033e00882230001032e4b68000819321f400040c78eba0002061c00100220832060c68b000102c60008011039d02be000801103f502b64a08000815706fc00040a9802215c2053c4470001028635b8000812f101c0004095802206440004093800200440af408d829a0002043c011028a0002041c001002209b203fc0110286000203dd0bf000101e60008011025101de008923280eb0004008926e80e700441e0406d8dda0002035c32b0001019e360800080cb1b9400040638d1a0002030c01121d2000202fc6f50001013e28e8000809b1bdc000404b8de20002021c6eb0001010629080008077033c00040358df20002019c6fb000100be31e800080571bfc000402380021484010c011026d000e00891ae8003000c0088001018e047a001c0030022000430f8023026e031c0ae802b004200bc09186bb03aa4b22017c54d235100ae00880c702ba04dc000853f2052153409140238002040c0018087000a018c2a8400382fa000a010c0110c3e0004005800d01f202c200ec6bd0015006e00889ae8003000432c4019852a082a000c21f013a00740c1809f0002070c00e822d030e046c06f81570166004e1a089d480030284010821f0036006430f8001003a004c10880e9077e082c0d180932146201c3b740218466007400985e10bce058200dc019003a004c29580e90ec60efc9fb40198002004400c861f0026277c1328167028e03b4073801b00420ccc16f8b21064606e420783e302ae0e6445384432386087c04e401b8c3e277c0b3801d140e03bc11780f9061a0c5c02d835106ae068c018845b01e90066000800d0c3e028402082dd05ce06e40ad83e102ee03d2009c61f000200740098a07003207140cb808d00b1006600c80010026006c30f83328037004401087050c3e281c34381e1021206bc04f815b01aa1ae416f89df037204dc59082650c6e0f841f185a102ae14341cc815d0036228c2588a6e80330044000861f0026281c00e8101022a04440a3823f03fe078406c809f00421e3c3828137013a079c0ae85a10b6e12c42a9850e8027000400e861f01a203a41058013028e006411a8233046e06cca08401981a203240d781c50f0e032a009c45103fd000600080a1077e004a000c61f029e11440a480a100260064101843f13ae012c0f6800101e2236200cc61f029e114405080130156133449e83d3004608b40d1821f0006046c06380930b06019c1e88b730416006402580490376069c98c824f041d0006000861f08a207b410183212522012c14c8007042606d45cc81328047187c08380ef03420924097401f85be043a00ac007251612a2008c23b002216a4021887b002a01fc00f8233001a01dc12c8af909da13ac38285ed0976012c0e980a7132600ec60586c6803f010c43d81d9002a19d4008823b0e0a070401780350016007c231891f0056013c17883350602020410581f10225005633a8011047601ac00a80230cca082c19a8167056d008e04a8042802b21ec2d48015002201ac119800d00ee096457c84ed0fe201b427582c91bc2113c25d893d010608f4025802300662a8c0564043802a078a015c011123e0bec027401f80160034008830506220b2a00ac043001a0044005801505f60bc419a820b060a0c0433a823b10f6087403080fb003e070452181f10056020200fc0430cea21ec00a8335041608740308463001a004400582fb05e216c4227891f060a03dc0e8806a802b0044021800b001a247c11d806b003e11441648139009e113c49e82c7061a0c4402683ab01ee288c4b780730ac201bc00a809680870044276865f0fe208ec2d4887b043a13ac2c9804300ee0cd41058061045203f402f8563086e1f8c48f821880c30944035405f802213b432f8043065216a427584b70fe207cc343915f00d608ac1df815d01be068c302404380221fc40f9915f013e1e3c2d484eb096e12bc43d821d09da197c03580430052017c114847704560efc0c0815d037e037c0ab87612365017e008915f00d6018402f804e80c30044165823b22be01ac18589df00bf06ac1154043802213b432f887b043a1fc40f9804322be01ac11581ab0339010e008825909da16c48af844f08a224f443d821d0fe207cc036823b00d61c1409a804b0152275c115403584760392019c1f7002b2e6400a402f847615da008c02f002203ac079823b006a00cc006892d09ca132409c822f0626277c021887b093e1184039893d03c603dc5534043a2be08ec0088675006613940068139045a08ac017822f00d6148c34482f6806700a4855802f002208ec019805f045e010c4ef405f80be082c0198035002203ac079823b089e0b7c03280612662334407a92ff0346072a032c675047601ac2ae858d0b1e1294061852316850186227805f041600440178033099203cc035802300c201942b189e907b20052032c0330b5216f4017801101e608ec03590b5094a0c64039812680c319d416f844f006a00bc00880eb00d604ac06781cd127a2af4318918f0105017e008802f006613242d4867501e608ec0358281065606dc8558043089e137c10d8023015a12940da89e90101) (ReplayFast.packedGroup 6 0x434088809d045604fc05f81eb02ae004c06f4025803e082c19e800f010e000c8178031038e08ac012861305560a5c03a8e191fda066c840402585963efc012802d06da410c0b4930913be09dc0ba403185ee007e010800f0006007c04a86790ce61e1c73c908b201202ec93d888921fa00c47e5848905c63be481d806b27a900c601e80dd008241e200fc0290006007c01881c7077e027c2d0868702fa055c06f87610f1a03643d886bd015625344aa800b10da23c47c491cd0246103c0eb880f027900c6343809f00060dac0fc81030052037c3c6817f0246489c2d38117015d007e04f85a10d0e00a41e483d303b6027c11580df02ae20c40c281a90139003e010807f01aa1a1c001800f009e14cc83c87870006409c835806d20ea01d430880199f12048a007c00f01060b7c03f80930006005c0308611002e1c1407e84a500ee15744f4806f003200a401d8b2126320c8200cc281014a0a7c0208fe51f6e401c752816520b5003e041807f002e0252001c00f071a0efc1e887830f0a1de400c8003013e082c0a98fa3012600c43fb40038032003c3aa87570e8e0e341e887830f0a1de41e98003003e011c099856102a2030c06281b5099217c200fc0e5003e05542e0401f81ca0ca404f875507a600842a88041003e01e403a80610cee00ae31f8010803f039417882fb01e5006600787550eae0e341df83d10f061e141e98d1b0032000c1058d891a360a44143802f1aa234bc00a829d012601c200ccd8919520a4c105400f803e00643c1809f038e003c170807f0055003e0e3809f0072007c00c87850f0601142f1800f009203241bb836f004200fc03193b520890126024809e808b00e404f801f00321e0c3a9804500ea01260a083070042018c4b9404580164b2201fcfc11f9201947e3403980721e0c00f86830ef2071c7d283a5015100e63c1801f0d06178c007809f038e00ae01080631f8e0ddc77a401f80320cd43c187850032038c00f87530c1e01cc04f820b248600fc0a982f504ad007e0e387830f0a0064071801f00ea00ac10582fb048208bc0a9816900b500ae19a8018803f006419a87830f0a007c030801901c6027c105802100c63f1c3fb836d02d2411200fc01904621e0c39985df11fa050419a8329013e082c010804100c6168406f80110f1a12f43d88953126e00ac017863e803300643c187850c1e01d406240198f0a1e0c00c8397013e071c01890371f8e41fc1bb836d05223bd4822818d041500663c287830d06007c04f81c7001a00c483190371dea388483f801905020a5c1ec8ff3020a188401c403f82f600c60318020803f1e0c3c2813b04621de402a839107b246240ca819902d614ec44f90d4801f183c0304009801e00fc2fd80450522002400f82df05ba0b6400080491ce5003e01f85fb008a0a44004801f05be0004738803f06f2003a00fc0b703bd003e022803f052217ec23a82428013011401f82910bf601b400080090062299c01e8871104e003c047804b1c1d003e022806d05b20004007801f17b1003e022803f00da00c4533886f108617ec14881df001e00f40008611003603ac02b852f00963b9c1bb817880630b7c000804b1cdd0026022803f05be0b7433c82d9000208dc07b804d0122029404c8059052217ec3438e2d1d4e3a7453381df009221bc43880b50012003c05e8ea5227243f401880d706f2038473d88e702de1cf43918e98809b011401f8291041500fe33c80f7008a01b416f82dd00023ed47288fad061a3e14026803f1d19013600082dd009a01660a48158809b011403682dd0002012c7da403f807e1c3c0c7404585ba0b640008f9705be011416c80011cbd011616c863b008a06dc025800a808b0b6401e8001008a002405b86a11d2e0c2c7e8404585b20b7416f8045009203943db85fb03be07d4140802f050e0dac1b680a31fb218ec1ed876907460ebc0408d450ad101162fd82d9008a02dc0f281df06d60a04017828701460f6c1bc836d1fae0e8c807404580020b6433c80f7202a17ec74b803d05be0b7416c8237019a409c1bc826f03ea21a4004800f099e0112024c7b501c9011603480d71da60124018816f201a1c8c1a688f300b900060268001008a0b6433c82dd05be016407b901f1cba3e5401185fb015a079474a81491e6502b61bc87832039016602282df05ba0b6402680430046012c7318f9d1bee06f40048bfe80970b6400f4045809a012c06380450002406400680ad0c760162022c04d0002012c0639019001a0e5c011814f008a1aec0774045818e0134000804b203200340568023008a3e6a063c00105ae0b5417d8043009618ec8308e75018e008c2fd80f903ca07d4754800902962ffc07440f986ee0de4778807321090006000848b0bf2010c02580f901f60b5c16a8e751ca60c0472b8287101a01045c040fb80460004025804d0bf2122c07c8e6105b63e6c056863b08a61c14022c0a504160c343ac4001891617e4026804305b20b7c07c8e6305be013416e82d90bf2122c07c8e4d008a03ec00087a90f6a39941bc819281f3008c265803f01f103ee7338f9f007a008c26580f988b243c407040018916114c31d85ef012600a400040f7a2be1844030408f811e077a07ac611011a01d431f4081a84e11fc3a8874d04b90006040800080a3014400040f3844a)))) (q (q (ReplayFast.packedGroup 5 0x15b42928021000a027c01480df0f1a1d8400980b102ba02ac053809b0ab5004e04f802100c6001c82b84550bdd00460018018801f000c00c8009800a027c0108063000614bc008852f07b20f440cc810318be071a002c0050c2601d400682e30026003c0018009038e0e2c2a28123000e005c00e85311dc601b4773401d80a201b482a4017a7323b4a004c005001a0b740078087013e1ce400d4005800a1af40058008802b008c19e40098012001400980031f121af40108123005202ac00b8007262d004609183d10e72071a004c009038e001435e8013077e0f44005820b005e01b4049809f002a007401485ef0021007601780430d121c140aa803680370dac001801c80130024308801a8013027c007873906d6021c00180610cf2002400ec22b02461514476811d01660e849844009803a0016002861100ea002a002c0050652004c343809f00060024010804100f624ec466801b038e076c00f83d11f12040c10581230ada00a4042802f0022193c252401b8006027c00d800e801305040024007800e0082002c013001e024c343809f0006001416f80d10be6184400d81c7004a002401080070b4239b401a8fb11aee41546bd81f50f5624dc26380b90b0100960108041003e0f441df820b005e0054344401f877e055c01480df0ec2025a00dc739003100161658005013e003c39c80030052048c0138f8900a6006c07a4005838e004c0498021003e01d43088005000f013c2f780b0800b0f441e983bf0416040c344928b000e12a40458004803f027c01085a1059603543438003003e0104012802b11aa287425784b10c7e0572015c021008224cc019806b05ed00960108041004a23544998035005e0bda012c0210082028426b812308a63e2200fc0c3013e000c00f80210b4200940ae82cb01da039c08a8323081e00ac469886d274201f2015c021009e006c16580d50d0e028450e8123095e042c0c58544804b013c25891d9128a287200fc09f004216840098093002e057405884b10016287446988df17be04041e883bf002a0c8200bc63f13d202342524013812a004c03f8083002d004e04a86770ce619e42f586090126027c00980f10f0e23f400f83290056050200fc093012a19e433985eb0c121e1c47e866b001e027c00180d1091200342a2812301a6036c06f87370e6a0774352874f00ce439405d8a9c80270ab415982ca801f003c00f820b0026182415682b301a1004e00f820b066a007c10583d10026003c0128817059500960108041003e082c0078003055631ba009c01f0416003c049809f067a030c0128009019e0b2c2eb8673052e092c1268321063e) (ReplayFast.packedGroup 3 0xbac10580010fb50026003809f000a0504006820b0042008c031800b1f66419c11782871fc1001e00880070012082a003c00f000a027c01080630006004c1c582cf0246001c9714013838e0a040078005013e00840318003002641f41b8837b20823bac0b78055262a06542ec83c92611004e001809f000a08ac0e38281001e004c0918545262a1764116801a802700bc0e382810042018c29787390026387c14a828d206a3fc416a816305fa0a3a009c1c724863bcc08280a3004641c2007c005013e00840318003001e082c008852f0026071c39c8fc520fa0a4c1bb8e1f24863bca009c3bf02ae0f4c08181a50022)) (q (ReplayFast.packedGroup 2 0xdec7e384891de900060008009000a027c0018883002a000c04f80050002001c441800d001204c402f8fbb001641f2000c009000e001404f8003001a0cd4175800101961ebc7d9800b86f2091a004c007001a082c002809f0006002419b800b0262008411780631fd20a0c7dd400b800a001c0048337001a) (q (ReplayFast.packedGroup 1 0x18ec002809f00061e1c0448029000e071c1e8820b00d6008406f80c102ba16ec54181150b0a013c2e9400780021e1c002809f00060084031908906f2) (ReplayFast.packedGroup 0 0x457c0008787000a027c00380030282008c54140078002)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok34072 : (runProg 6 (evenMask 217) (s34072,get4 s34072 0) p34072).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H1_R1_H3_R1_H4_R1_H3_R1_H2_R1.H1 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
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
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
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
  have Z150 := (m.upC 3 0 [2, 11, 35] (by decide))
  have Z152 := (m.upC 3 0 [1, 7, 11] (by decide))
  have Z156 := (m.upC 3 0 [1, 11, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z177 := (m.upC 3 1 [2, 19, 35] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z231 := (m.upC 4 1 [6, 0, 12] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z258 := (m.upC 5 0 [7, 1, 13] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z271 := (m.lowC 5 0 [4, 7, 13, 21, 37] (by decide))
  have Z272 := (m.lowC 5 0 [4, 1, 13, 21, 37] (by decide))
  have Z273 := (m.lowC 5 0 [7, 1, 13, 21, 37] (by decide))
  have Z276 := (m.upC 5 1 [4, 7, 21] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z283 := (m.upC 5 1 [4, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z292 := (m.upC 5 1 [1, 21, 37] (by decide))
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
  have Z329 := (m.upC 6 1 [7, 4, 22] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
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
  have Z375 := (m.lowC 7 0 [6, 5, 3, 15, 39] (by decide))
  have Z377 := (m.lowC 7 0 [6, 5, 15, 23, 39] (by decide))
  have Z378 := (m.lowC 7 0 [6, 3, 15, 23, 39] (by decide))
  have Z379 := (m.lowC 7 0 [5, 3, 15, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z381 := (m.upC 7 1 [6, 5, 15] (by decide))
  have Z384 := (m.upC 7 1 [6, 3, 15] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z387 := (m.upC 7 1 [6, 15, 23] (by decide))
  have Z390 := (m.upC 7 1 [5, 3, 15] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z393 := (m.upC 7 1 [5, 15, 23] (by decide))
  have Z396 := (m.upC 7 1 [3, 15, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z408 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z411 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z443 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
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
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z592 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z596 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z602 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z603 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z608 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z627 := (m.upC 12 0 [13, 4, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z693 := (m.lowC 13 0 [12, 15, 9, 5, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z751 := (m.upC 14 1 [15, 12, 10] (by decide))
  have Z752 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z753 := (m.upC 14 1 [15, 12, 30] (by decide))
  have Z755 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z756 := (m.upC 14 1 [15, 10, 30] (by decide))
  have Z758 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z809 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z810 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z812 := (m.upC 15 1 [14, 7, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z821 := (m.upC 15 1 [11, 7, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z824 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z850 := (m.upC 16 0 [24, 0, 48] (by decide))
  have Z866 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z872 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z875 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z876 := (m.upC 16 1 [24, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z922 := (m.upC 17 1 [19, 21, 49] (by decide))
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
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
  have Z968 := (m.upC 18 1 [19, 22, 2] (by decide))
  have Z969 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z970 := (m.upC 18 1 [19, 26, 2] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1018 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z1020 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1026 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z1027 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1029 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1032 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z1033 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1035 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1093 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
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
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1228 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1231 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1261 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1299 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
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
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1441 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1447 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1453 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1454 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1618 := (m.upC 30 1 [22, 14, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1657 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1661 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1668 := (m.upC 31 1 [27, 23, 15] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1670 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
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
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1807 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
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
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z2002 := (m.upC 38 0 [39, 34, 54] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2062 := (m.upC 39 0 [37, 35, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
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
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2218 := (m.upC 42 0 [40, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2233 := (m.upC 42 1 [40, 58] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2303 := (m.upC 44 0 [46, 36] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2308 := (m.upC 44 0 [40, 12] (by decide))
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
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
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
  have Z2587 := (m.upC 50 0 [48, 54, 34] (by decide))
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
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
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
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2666 := (m.upC 51 1 [49, 55, 35] (by decide))
  have Z2667 := (m.upC 51 1 [49, 55, 19] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2673 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2762 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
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
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2801 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2815 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2817 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2820 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2822 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2823 := (m.upC 54 1 [55, 38, 22] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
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
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2868 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2871 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2875 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2877 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2881 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2884 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2898 := (m.upC 56 0 [57, 60, 48] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2952 := (m.upC 57 0 [56, 61, 41] (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2992 := (m.upC 57 1 [49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3079 := (m.upC 59 1 [58, 57, 63] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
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
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3250 := (m.upC 62 1 [60, 58, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3604 := (m.bitC 29 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3679 := (m.bitC 37 5 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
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
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3814 := (m.bitC 53 3 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3991 := (m.poolC true [7, 21] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4092 := (m.poolC true [11, 37] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4130 := (m.poolC true [13, 21] [16] 1 0 (by decide))
  have Z4142 := (m.poolC true [13, 26] [16] 1 0 (by decide))
  have Z4144 := (m.poolC true [13, 26] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4160 := (m.poolC true [13, 37] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4183 := (m.poolC true [13, 61] [32] 0 0 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4246 := (m.poolC true [14, 61] [16] 1 0 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4307 := (m.poolC true [19, 61] [32] 0 0 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4337 := (m.poolC true [21, 37] [16] 0 0 (by decide))
  have Z4338 := (m.poolC true [21, 37] [16] 1 0 (by decide))
  have Z4339 := (m.poolC true [21, 37] [32] 0 0 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4355 := (m.poolC true [21, 55] [32] 0 0 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4513 := (m.poolC true [28, 31] [16] 0 0 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4515 := (m.poolC true [28, 31] [32] 0 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4558 := (m.poolC true [31, 37] [16] 1 0 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4561 := (m.poolC true [31, 38] [16] 0 0 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4563 := (m.poolC true [31, 38] [32] 0 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4573 := (m.poolC true [31, 55] [16] 0 0 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4626 := (m.poolC true [37, 41] [16] 1 0 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4713 := (m.poolC true [55, 61] [16] 0 0 (by decide))
  have Z4715 := (m.poolC true [55, 61] [32] 0 0 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4792 := (m.poolC true [7, 19, 38] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5062 := (m.poolC true [13, 14, 28] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5134 := (m.poolC true [13, 26, 55] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5196 := (m.poolC true [14, 19, 26] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5462 := (m.poolC true [21, 28, 61] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5661 := (m.poolC true [26, 28, 61] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5703 := (m.poolC true [26, 55, 61] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 30] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6038 := (m.poolC false [5, 15] [40] 1 0 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 23] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6150 := (m.poolC false [6, 51] [40] 1 0 (by decide))
  have Z6154 := (m.poolC false [6, 53] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6170 := (m.poolC false [9, 15] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6238 := (m.poolC false [15, 18] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6250 := (m.poolC false [15, 24] [40] 1 0 (by decide))
  have Z6262 := (m.poolC false [15, 30] [40] 1 0 (by decide))
  have Z6270 := (m.poolC false [15, 39] [40] 1 0 (by decide))
  have Z6274 := (m.poolC false [15, 51] [40] 1 0 (by decide))
  have Z6278 := (m.poolC false [15, 53] [40] 1 0 (by decide))
  have Z6290 := (m.poolC false [15, 63] [40] 1 0 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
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
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6490 := (m.poolC false [23, 63] [40] 1 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6606 := (m.poolC false [30, 39] [40] 1 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6666 := (m.poolC false [39, 57] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6678 := (m.poolC false [51, 54] [40] 1 0 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6690 := (m.poolC false [53, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6698 := (m.poolC false [53, 63] [40] 1 0 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6748 := (m.poolC false [3, 9, 15] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6765 := (m.poolC false [3, 15, 18] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6768 := (m.poolC false [3, 15, 24] [] 0 0 (by decide))
  have Z6771 := (m.poolC false [3, 15, 30] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6774 := (m.poolC false [3, 15, 51] [] 0 0 (by decide))
  have Z6775 := (m.poolC false [3, 15, 53] [] 0 0 (by decide))
  have Z6776 := (m.poolC false [3, 15, 54] [] 0 0 (by decide))
  have Z6777 := (m.poolC false [3, 15, 57] [] 0 0 (by decide))
  have Z6778 := (m.poolC false [3, 15, 63] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6918 := (m.poolC false [5, 15, 18] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6924 := (m.poolC false [5, 15, 30] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6928 := (m.poolC false [5, 15, 53] [] 0 0 (by decide))
  have Z6931 := (m.poolC false [5, 15, 63] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7047 := (m.poolC false [6, 9, 39] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7060 := (m.poolC false [6, 15, 30] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7063 := (m.poolC false [6, 15, 51] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 23, 30] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7122 := (m.poolC false [6, 24, 39] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7157 := (m.poolC false [6, 33, 63] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7161 := (m.poolC false [6, 39, 57] [] 0 0 (by decide))
  have Z7162 := (m.poolC false [6, 39, 63] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7171 := (m.poolC false [6, 54, 63] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7174 := (m.poolC false [9, 15, 18] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7180 := (m.poolC false [9, 15, 30] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7183 := (m.poolC false [9, 15, 51] [] 0 0 (by decide))
  have Z7184 := (m.poolC false [9, 15, 53] [] 0 0 (by decide))
  have Z7185 := (m.poolC false [9, 15, 54] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7187 := (m.poolC false [9, 15, 63] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7266 := (m.poolC false [9, 30, 39] [] 0 0 (by decide))
  have Z7272 := (m.poolC false [9, 33, 39] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7277 := (m.poolC false [9, 33, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7299 := (m.poolC false [15, 17, 30] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7304 := (m.poolC false [15, 17, 54] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7306 := (m.poolC false [15, 17, 63] [] 0 0 (by decide))
  have Z7307 := (m.poolC false [15, 18, 20] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7313 := (m.poolC false [15, 18, 33] [] 0 0 (by decide))
  have Z7314 := (m.poolC false [15, 18, 39] [] 0 0 (by decide))
  have Z7315 := (m.poolC false [15, 18, 51] [] 0 0 (by decide))
  have Z7316 := (m.poolC false [15, 18, 53] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7319 := (m.poolC false [15, 18, 63] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7324 := (m.poolC false [15, 20, 30] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7329 := (m.poolC false [15, 20, 54] [] 0 0 (by decide))
  have Z7331 := (m.poolC false [15, 20, 63] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7335 := (m.poolC false [15, 23, 30] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7339 := (m.poolC false [15, 23, 53] [] 0 0 (by decide))
  have Z7340 := (m.poolC false [15, 23, 54] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7342 := (m.poolC false [15, 23, 63] [] 0 0 (by decide))
  have Z7345 := (m.poolC false [15, 24, 30] [] 0 0 (by decide))
  have Z7346 := (m.poolC false [15, 24, 33] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7348 := (m.poolC false [15, 24, 51] [] 0 0 (by decide))
  have Z7349 := (m.poolC false [15, 24, 53] [] 0 0 (by decide))
  have Z7350 := (m.poolC false [15, 24, 54] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7352 := (m.poolC false [15, 24, 63] [] 0 0 (by decide))
  have Z7371 := (m.poolC false [15, 30, 39] [] 0 0 (by decide))
  have Z7372 := (m.poolC false [15, 30, 51] [] 0 0 (by decide))
  have Z7373 := (m.poolC false [15, 30, 53] [] 0 0 (by decide))
  have Z7374 := (m.poolC false [15, 30, 54] [] 0 0 (by decide))
  have Z7375 := (m.poolC false [15, 30, 57] [] 0 0 (by decide))
  have Z7376 := (m.poolC false [15, 30, 63] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7378 := (m.poolC false [15, 33, 51] [] 0 0 (by decide))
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
  have Z7394 := (m.poolC false [15, 53, 63] [] 0 0 (by decide))
  have Z7396 := (m.poolC false [15, 54, 63] [] 0 0 (by decide))
  have Z7397 := (m.poolC false [15, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7468 := (m.poolC false [17, 33, 39] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7562 := (m.poolC false [18, 53, 57] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7621 := (m.poolC false [20, 39, 57] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7725 := (m.poolC false [24, 51, 57] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7806 := (m.poolC false [30, 39, 57] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7821 := (m.poolC false [33, 39, 57] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7838 := (m.poolC false [39, 53, 57] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7840 := (m.poolC false [39, 54, 57] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h30 h32 h64 h78 h87 h92 h104 h112 h124
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u22 := negOk (f:=f) (i:=22) (fun eq => h22 ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mp eq))
  have u30 := posOk (f:=f) (i:=30) ((cell (p:=z) (x:=29) (s:=0) (by decide) (by decide)).mpr h30)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u23 := (R u87 Z1148 87)
  have u28 := (R u92 Z1413 92)
  have u94 := (R u30 Z1519 30)
  have u43 := Z2208
  have u107 := Z2209
  have u108 := (R u124 (R u112 (R u107 Z2274 107) 112) 124)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s34072 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),(R u112 Z3306 112),(R Z7618 u104 104),(R u1 Z3 1)⟩,⟨(R Z748 u16 16),Z4524,(R Z748 u16 16),(R Z748 u16 16)⟩,⟨(R u30 Z1526 30),(R Z5498 u22 22),(R u30 Z1526 30),(R u30 Z1526 30)⟩,⟨(R u49 Z2529 49),(R Z6857 u104 104),(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨Z152,Z3517,Z7846,Z152⟩,⟨Z989,(R Z4839 u32 32),Z989,Z989⟩,⟨(R u107 Z1819 107),(R Z5777 u32 32),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2725 113),(R Z7055 u16 16),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z300,Z3737,Z300,Z300⟩,⟨(R u87 Z1181 87),(R (R Z5078 u32 32) u78 78),(R u87 Z1181 87),(R u87 Z1181 87)⟩,⟨Z2020,(R (R Z6270 u16 16) u104 104),Z2020,Z2020⟩,⟨Z2867,(R Z7296 u16 16),Z2867,Z2867⟩⟩,⟨⟨Z478,(R Z4082 u32 32),Z478,Z478⟩,⟨(R u92 Z1336 92),(R Z5276 u32 32),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u45 Z2312 45),(R (R Z6670 u64 64) u104 104),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨(R u124 Z3089 124),Z7399,(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),Z3339,(R Z7673 u104 104),(R u65 Z25 65)⟩,⟨(R u112 Z813 112),(R Z4575 u32 32),(R u112 Z813 112),(R u112 Z813 112)⟩,⟨(R u87 Z1606 87),(R Z5611 u32 32),(R u87 Z1606 87),(R u87 Z1606 87)⟩,⟨(R u49 Z2579 49),(R Z6880 u64 64),(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z184,Z3572,Z184,Z184⟩,⟨(R u92 Z1024 92),(R (R Z4911 u32 32) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1873,Z6010,Z1873,Z1873⟩,⟨Z2771,(R Z7158 u104 104),Z2771,Z2771⟩⟩,⟨⟨(R u87 Z345 87),Z3811,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u87 Z1197 87),(R Z5125 u78 78),(R u87 Z1197 87),(R u87 Z1197 87)⟩,⟨Z2065,Z6370,Z2065,Z2065⟩,⟨(R u49 Z2898 49),(R Z7320 u16 16),(R u49 Z2898 49),(R u49 Z2898 49)⟩⟩,⟨⟨Z512,(R (R Z4151 u32 32) u78 78),Z512,Z512⟩,⟨(R u92 Z1387 92),Z5352,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u45 Z2337 45),(R Z6725 u104 104),(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u109 Z3147 109),Z7436,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3415,Z7723,(R u1 Z43 1)⟩,⟨(R Z904 u22 22),Z4680,(R Z904 u22 22),(R Z904 u22 22)⟩,⟨(R u92 Z1668 92),(R Z5668 u32 32),(R u92 Z1668 92),(R u92 Z1668 92)⟩,⟨Z2651,(R Z6924 u16 16),Z2651,Z2651⟩⟩,⟨⟨(R u1 Z207 1),Z3639,(R u1 Z207 1),(R u1 Z207 1)⟩,⟨(R Z1067 u22 22),(R Z4959 u22 22),(R Z1067 u22 22),(R Z1067 u22 22)⟩,⟨(R u109 Z1936 109),Z6094,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨Z2792,(R Z7186 u16 16),Z2792,Z2792⟩⟩,⟨⟨(R Z378 u16 16),Z3847,(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1254,(R (R Z5156 u32 32) u78 78),Z1254,Z1254⟩,⟨(R Z2203 u108 108),Z6442,(R Z2203 u108 108),(R Z2203 u108 108)⟩,⟨(R Z2972 u60 60),(R Z7345 u16 16),(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R Z587 u16 16),Z4224,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨(R u92 Z1444 92),(R Z5432 u22 22),(R u92 Z1444 92),(R u92 Z1444 92)⟩,⟨(R u112 (R (R (R Z2486 u104 104) u108 108) u111 111) 112),(R Z6774 u16 16),(R u112 (R (R (R Z2486 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2486 u104 104) u108 108) u111 111) 112)⟩,⟨(R Z3210 u94 94),(R Z7482 u64 64),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3463,Z7827,(R u1 Z91 1)⟩,⟨Z933,(R Z4784 u22 22),Z933,Z933⟩,⟨Z1769,Z5752,Z1769,Z1769⟩,⟨(R u124 Z2671 124),Z6978,(R u124 Z2671 124),(R u124 Z2671 124)⟩⟩,⟨⟨(R Z271 u22 22),Z3682,(R Z271 u22 22),(R Z271 u22 22)⟩,⟨Z1133,(R Z5019 u32 32),Z1133,Z1133⟩,⟨Z1986,Z6182,Z1986,Z1986⟩,⟨Z2834,(R Z7277 u64 64),Z2834,Z2834⟩⟩,⟨⟨(R Z405 u104 104),Z3885,(R Z405 u104 104),(R Z405 u104 104)⟩,⟨Z1301,(R Z5214 u22 22),Z1301,Z1301⟩,⟨(R u107 Z2234 107),(R Z6530 u64 64),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u43 Z3018 43),(R Z7379 u16 16),(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u45 Z625 45),(R Z4355 u22 22),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R u30 Z1468 30),(R Z5458 u22 22),(R u30 Z1468 30),(R u30 Z1468 30)⟩,⟨(R u113 Z2512 113),(R Z6800 u104 104),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨(R Z3262 u111 111),(R Z7553 u104 104),(R Z3262 u111 111),(R Z3262 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u112 Z3310 112),(R Z7632 u64 64),(R u1 Z8 1)⟩,⟨Z753,Z4552,Z753,Z753⟩,⟨(R (R u30 (R Z1541 u22 22) 30) u32 32),(R Z5588 u32 32),(R (R u30 (R Z1541 u22 22) 30) u32 32),(R (R u30 (R Z1541 u22 22) 30) u32 32)⟩,⟨(R u113 Z2549 113),(R Z6868 u64 64),(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z160,Z3524,(R Z7851 u64 64),Z160⟩,⟨Z995,(R Z4859 u32 32),Z995,Z995⟩,⟨Z1837,(R Z5788 u32 32),Z1837,Z1837⟩,⟨Z2736,(R (R Z7062 u16 16) u104 104),Z2736,Z2736⟩⟩,⟨⟨(R u87 Z329 87),Z3756,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨(R u87 Z1185 87),(R Z5086 u78 78),(R u87 Z1185 87),(R u87 Z1185 87)⟩,⟨(R (R Z2044 u104 104) u111 111),Z6294,(R (R Z2044 u104 104) u111 111),(R (R Z2044 u104 104) u111 111)⟩,⟨Z2875,(R Z7304 u16 16),Z2875,Z2875⟩⟩,⟨⟨Z488,Z4100,Z488,Z488⟩,⟨Z1343,(R (R Z5317 u22 22) u32 32),Z1343,Z1343⟩,⟨(R u109 Z2317 109),(R Z6686 u64 64),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨(R u124 (R Z3099 u108 108) 124),Z7408,(R u124 (R Z3099 u108 108) 124),(R u124 (R Z3099 u108 108) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3372,(R (R Z7677 u64 64) u104 104),(R u65 Z29 65)⟩,⟨(R Z824 u78 78),(R Z4588 u32 32),(R Z824 u78 78),(R Z824 u78 78)⟩,⟨Z1610,Z5621,Z1610,Z1610⟩,⟨(R u113 Z2603 113),Z6889,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z188,Z3579,Z188,Z188⟩,⟨Z1028,(R Z4920 u78 78),Z1028,Z1028⟩,⟨(R Z1887 u108 108),(R Z6026 u64 64),(R Z1887 u108 108),(R Z1887 u108 108)⟩,⟨Z2777,Z7167,Z2777,Z2777⟩⟩,⟨⟨Z354,Z3817,Z354,Z354⟩,⟨Z1201,(R Z5132 u78 78),Z1201,Z1201⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6386,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u113 Z2928 113),(R Z7327 u16 16),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4164 u78 78),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1391 92),Z5364,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u112 (R u109 Z2357 109) 112),Z6740,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,⟨Z3158,Z7463,Z3158,Z3158⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3433,Z7798,(R u65 Z63 65)⟩,⟨(R Z908 u22 22),Z4715,(R Z908 u22 22),(R Z908 u22 22)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5683,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u124 Z2659 124),(R Z6928 u16 16),(R u124 Z2659 124),(R u124 Z2659 124)⟩⟩,⟨⟨(R u65 Z227 65),Z3653,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u87 Z1072 87),(R Z4981 u32 32),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1955,Z6114,Z1955,Z1955⟩,⟨(R Z2810 u23 23),Z7197,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z384,Z3866,Z384,Z384⟩,⟨Z1275,(R Z5181 u78 78),Z1275,Z1275⟩,⟨(R u43 Z2212 43),(R Z6470 u104 104),(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨Z2978,(R Z7349 u16 16),Z2978,Z2978⟩⟩,⟨⟨Z592,Z4246,Z592,Z592⟩,⟨(R u124 (R u92 Z1449 92) 124),(R Z5437 u22 22),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u49 Z2493 49),(R (R Z6778 u16 16) u64 64),(R u49 Z2493 49),(R u49 Z2493 49)⟩,⟨(R Z3235 u64 64),(R Z7487 u64 64),(R Z3235 u64 64),(R Z3235 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3488,(R Z7834 u104 104),(R u65 Z115 65)⟩,⟨(R Z958 u23 23),Z4795,(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1774,(R Z5759 u32 32),Z1774,Z1774⟩,⟨Z2677,(R Z7010 u104 104),Z2677,Z2677⟩⟩,⟨⟨Z277,Z3707,Z277,Z277⟩,⟨(R Z1142 u94 94),(R (R Z5058 u22 22) u78 78),(R Z1142 u94 94),(R Z1142 u94 94)⟩,⟨(R Z1990 u104 104),Z6206,(R Z1990 u104 104),(R Z1990 u104 104)⟩,⟨Z2844,(R (R Z7282 u64 64) u104 104),Z2844,Z2844⟩⟩,⟨⟨(R u1 Z414 1),Z3984,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1306,(R Z5237 u32 32),Z1306,Z1306⟩,⟨(R (R (R u107 Z2241 107) u108 108) u111 111),Z6618,(R (R (R u107 Z2241 107) u108 108) u111 111),(R (R (R u107 Z2241 107) u108 108) u111 111)⟩,⟨(R u124 (R u107 Z3035 107) 124),(R (R Z7385 u16 16) u104 104),(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u109 Z657 109),(R Z4430 u32 32),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1505,(R (R Z5465 u22 22) u32 32),Z1505,Z1505⟩,⟨(R u113 Z2516 113),Z6811,(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨(R u112 Z3293 112),Z7557,(R u112 Z3293 112),(R u112 Z3293 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3320,(R Z7661 u104 104),(R u1 Z16 1)⟩,⟨(R Z772 u111 111),(R Z4561 u32 32),(R Z772 u111 111),(R Z772 u111 111)⟩,⟨Z1584,Z5600,Z1584,Z1584⟩,⟨(R u113 Z2554 113),(R Z6872 u104 104),(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z173,Z3547,Z173,Z173⟩,⟨Z1002,(R Z4864 u32 32),Z1002,Z1002⟩,⟨Z1856,Z5974,Z1856,Z1856⟩,⟨(R Z2757 u22 22),(R Z7101 u104 104),(R Z2757 u22 22),(R Z2757 u22 22)⟩⟩,⟨⟨(R u87 Z334 87),Z3769,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨(R u87 Z1189 87),(R (R (R Z5092 u22 22) u32 32) u78 78),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z2050,Z6322,Z2050,Z2050⟩,⟨Z2884,(R Z7308 u16 16),Z2884,Z2884⟩⟩,⟨⟨Z501,(R Z4124 u78 78),Z501,Z501⟩,⟨Z1353,(R Z5326 u22 22),Z1353,Z1353⟩,⟨(R u109 Z2325 109),Z6702,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨(R u45 Z3117 45),(R Z7422 u64 64),(R u45 Z3117 45),(R u45 Z3117 45)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3378,(R Z7681 u64 64),(R u65 Z34 65)⟩,⟨(R u49 (R u1 Z850 1) 49),Z4626,(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1614,Z5648,Z1614,Z1614⟩,⟨(R u113 Z2613 113),(R Z6901 u16 16),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨Z192,Z3603,Z192,Z192⟩,⟨(R u92 Z1032 92),Z4939,(R u92 Z1032 92),(R u92 Z1032 92)⟩,⟨(R u45 Z1892 45),Z6050,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2781,(R Z7174 u16 16),Z2781,Z2781⟩⟩,⟨⟨Z360,Z3826,Z360,Z360⟩,⟨(R (R Z1224 u22 22) u23 23),(R Z5142 u78 78),(R (R Z1224 u22 22) u23 23),(R (R Z1224 u22 22) u23 23)⟩,⟨Z2175,Z6402,Z2175,Z2175⟩,⟨Z2942,(R Z7335 u16 16),Z2942,Z2942⟩⟩,⟨⟨(R u107 Z551 107),(R Z4183 u78 78),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1395 92),(R Z5374 u32 32),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u109 Z2363 109),(R Z6763 u64 64),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨(R Z3179 u64 64),(R Z7474 u104 104),(R Z3179 u64 64),(R Z3179 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3439,(R Z7806 u104 104),(R u65 Z67 65)⟩,⟨Z925,(R Z4741 u32 32),Z925,Z925⟩,⟨(R u113 (R u65 Z1723 65) 113),(R Z5708 u32 32),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u124 Z2663 124),(R Z6940 u104 104),(R u124 Z2663 124),(R u124 Z2663 124)⟩⟩,⟨⟨(R u65 Z239 65),Z3665,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u87 Z1083 87),Z5000,(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1962,Z6138,Z1962,Z1962⟩,⟨Z2821,(R Z7226 u64 64),Z2821,Z2821⟩⟩,⟨⟨Z391,Z3875,Z391,Z391⟩,⟨Z1284,Z5195,Z1284,Z1284⟩,⟨(R u43 Z2217 43),(R Z6490 u64 64),(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z2985 124),(R (R Z7371 u16 16) u104 104),(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨(R u92 Z599 92),Z4307,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨(R u124 (R u92 Z1454 92) 124),(R Z5443 u22 22),(R u124 (R u92 Z1454 92) 124),(R u124 (R u92 Z1454 92) 124)⟩,⟨(R u49 Z2500 49),Z6785,(R u49 Z2500 49),(R u49 Z2500 49)⟩,⟨Z3241,(R Z7506 u104 104),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3495,(R Z7838 u104 104),(R u65 Z125 65)⟩,⟨(R u87 Z967 87),(R (R Z4803 u22 22) u32 32),(R u87 Z967 87),(R u87 Z967 87)⟩,⟨Z1780,(R Z5764 u32 32),Z1780,Z1780⟩,⟨(R u49 Z2694 49),(R Z7025 u104 104),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z289,Z3713,Z289,Z289⟩,⟨(R Z1146 u94 94),(R (R Z5063 u32 32) u78 78),(R Z1146 u94 94),(R Z1146 u94 94)⟩,⟨Z1994,Z6222,Z1994,Z1994⟩,⟨Z2852,Z7287,Z2852,Z2852⟩⟩,⟨⟨(R u65 Z443 65),Z4016,(R u65 Z443 65),(R u65 Z443 65)⟩,⟨(R u30 Z1314 30),(R Z5258 u32 32),(R u30 Z1314 30),(R u30 Z1314 30)⟩,⟨(R u45 Z2299 45),Z6642,(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u107 Z3044 107),(R Z7389 u16 16),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z664 109),(R Z4474 u32 32),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1510,(R (R Z5471 u22 22) u32 32),Z1510,Z1510⟩,⟨(R u113 Z2521 113),Z6822,(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨(R u124 Z3297 124),Z7562,(R u124 Z3297 124),(R u124 Z3297 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3325,Z7669,(R u65 Z21 65)⟩,⟨(R Z776 u111 111),(R Z4566 u32 32),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨(R u87 Z1600 87),Z5607,(R u87 Z1600 87),(R u87 Z1600 87)⟩,⟨(R u113 Z2558 113),Z6876,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z179,Z3555,Z179,Z179⟩,⟨Z1018,(R Z4905 u78 78),Z1018,Z1018⟩,⟨Z1862,Z6002,Z1862,Z1862⟩,⟨Z2764,(R Z7122 u104 104),Z2764,Z2764⟩⟩,⟨⟨Z341,Z3794,Z341,Z341⟩,⟨(R u87 Z1193 87),(R (R Z5100 u22 22) u78 78),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z2056,Z6338,Z2056,Z2056⟩,⟨(R Z2890 u104 104),(R Z7315 u16 16),(R Z2890 u104 104),(R Z2890 u104 104)⟩⟩,⟨⟨(R Z508 u78 78),(R Z4146 u78 78),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1381 u28 28),Z5343,(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2329,(R Z6715 u16 16),Z2329,Z2329⟩,⟨(R u109 Z3139 109),Z7429,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3392,(R Z7686 u64 64),(R u1 Z39 1)⟩,⟨(R u113 (R u65 Z876 65) 113),Z4648,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1621,(R Z5663 u32 32),Z1621,Z1621⟩,⟨Z2626,(R Z6918 u16 16),Z2626,Z2626⟩⟩,⟨⟨(R u1 Z199 1),Z3632,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1042,(R Z4955 u22 22),Z1042,Z1042⟩,⟨(R u109 Z1924 109),(R Z6078 u104 104),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2785,(R (R Z7182 u16 16) u104 104),Z2785,Z2785⟩⟩,⟨⟨Z369,Z3830,Z369,Z369⟩,⟨(R u87 Z1230 87),(R (R Z5150 u32 32) u78 78),(R u87 Z1230 87),(R u87 Z1230 87)⟩,⟨Z2199,(R Z6426 u104 104),Z2199,Z2199⟩,⟨Z2965,(R Z7339 u16 16),Z2965,Z2965⟩⟩,⟨⟨(R u107 Z558 107),Z4212,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1412,(R Z5380 u32 32),Z1412,Z1412⟩,⟨(R u112 Z2477 112),(R Z6767 u16 16),(R u112 Z2477 112),(R u112 Z2477 112)⟩,⟨(R Z3206 u94 94),(R (R Z7478 u64 64) u104 104),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3455,(R Z7820 u104 104),(R u65 Z71 65)⟩,⟨Z929,(R Z4762 u78 78),Z929,Z929⟩,⟨Z1754,(R Z5713 u32 32),Z1754,Z1754⟩,⟨Z2667,(R Z6965 u104 104),Z2667,Z2667⟩⟩,⟨⟨Z258,Z3675,Z258,Z258⟩,⟨Z1125,(R Z5013 u32 32),Z1125,Z1125⟩,⟨Z1967,Z6162,Z1967,Z1967⟩,⟨(R u87 Z2829 87),(R Z7247 u64 64),(R u87 Z2829 87),(R u87 Z2829 87)⟩⟩,⟨⟨(R Z401 u104 104),Z3881,(R Z401 u104 104),(R Z401 u104 104)⟩,⟨Z1292,(R Z5209 u22 22),Z1292,Z1292⟩,⟨(R u43 Z2224 43),Z6514,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z2989,(R Z7375 u16 16),Z2989,Z2989⟩⟩,⟨⟨(R u92 Z608 92),(R Z4338 u22 22),(R u92 Z608 92),(R u92 Z608 92)⟩,⟨(R u124 (R u92 Z1459 92) 124),(R Z5452 u22 22),(R u124 (R u92 Z1459 92) 124),(R u124 (R u92 Z1459 92) 124)⟩,⟨(R u113 Z2508 113),(R Z6792 u64 64),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨Z3250,(R Z7511 u64 64),Z3250,Z3250⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3501,(R (R Z7842 u64 64) u104 104),(R u65 Z130 65)⟩,⟨(R u87 Z979 87),Z4827,(R u87 Z979 87),(R u87 Z979 87)⟩,⟨(R u43 Z1789 43),(R Z5770 u32 32),(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2714 113),(R Z7036 u64 64),(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z296,Z3721,Z296,Z296⟩,⟨(R u87 Z1177 87),(R (R Z5073 u22 22) u78 78),(R u87 Z1177 87),(R u87 Z1177 87)⟩,⟨Z2006,(R Z6242 u16 16),Z2006,Z2006⟩,⟨(R Z2861 u64 64),(R Z7292 u64 64),(R Z2861 u64 64),(R Z2861 u64 64)⟩⟩,⟨⟨Z459,Z4048,Z459,Z459⟩,⟨(R u30 Z1325 30),(R Z5270 u32 32),(R u30 Z1325 30),(R u30 Z1325 30)⟩,⟨(R u45 Z2308 45),(R Z6654 u104 104),(R u45 Z2308 45),(R u45 Z2308 45)⟩,⟨(R u124 (R u92 Z3082 92) 124),(R (R Z7394 u16 16) u64 64),(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R Z693 u16 16),(R Z4513 u32 32),(R Z693 u16 16),(R Z693 u16 16)⟩,⟨(R Z1516 u94 94),(R Z5486 u22 22),(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u49 Z2525 49),(R Z6828 u64 64),(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨(R u124 (R u112 Z3302 112) 124),(R Z7611 u64 64),(R u124 (R u112 Z3302 112) 124),(R u124 (R u112 Z3302 112) 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),(R u124 (R u112 Z3307 112) 124),(R Z7619 u104 104),(R u1 Z4 1)⟩,⟨(R Z749 u16 16),Z4528,(R Z749 u16 16),(R Z749 u16 16)⟩,⟨(R u30 Z1529 30),(R Z5504 u22 22),(R u30 Z1529 30),(R u30 Z1529 30)⟩,⟨(R u49 Z2530 49),Z6858,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z156,Z3519,(R Z7847 u64 64),Z156⟩,⟨Z990,Z4845,Z990,Z990⟩,⟨(R u107 Z1827 107),(R Z5778 u32 32),(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2726 113),(R Z7056 u16 16),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨Z309,Z3738,Z309,Z309⟩,⟨(R u87 Z1182 87),(R Z5080 u78 78),(R u87 Z1182 87),(R u87 Z1182 87)⟩,⟨Z2021,(R Z6274 u16 16),Z2021,Z2021⟩,⟨Z2868,(R Z7299 u16 16),Z2868,Z2868⟩⟩,⟨⟨Z480,(R Z4084 u32 32),Z480,Z480⟩,⟨(R u92 Z1337 92),(R Z5314 u22 22),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 Z2314 109),Z6674,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u124 (R u92 Z3091 92) 124),Z7403,(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z3351,(R Z7674 u104 104),(R u65 Z26 65)⟩,⟨(R u112 Z821 112),(R Z4576 u32 32),(R u112 Z821 112),(R u112 Z821 112)⟩,⟨(R u87 Z1607 87),(R Z5613 u32 32),(R u87 Z1607 87),(R u87 Z1607 87)⟩,⟨(R u49 Z2587 49),(R Z6883 u64 64),(R u49 Z2587 49),(R u49 Z2587 49)⟩⟩,⟨⟨Z185,Z3574,Z185,Z185⟩,⟨Z1025,(R Z4914 u78 78),Z1025,Z1025⟩,⟨Z1879,Z6014,Z1879,Z1879⟩,⟨Z2773,(R Z7160 u104 104),Z2773,Z2773⟩⟩,⟨⟨(R u87 Z346 87),Z3813,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u87 Z1198 87),(R Z5126 u78 78),(R u87 Z1198 87),(R u87 Z1198 87)⟩,⟨Z2068,Z6374,Z2068,Z2068⟩,⟨(R u49 Z2902 49),(R Z7321 u16 16),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4152 u32 32) u78 78),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1388 92),(R Z5353 u32 32),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u45 Z2338 45),(R Z6730 u64 64),(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨(R u109 Z3150 109),Z7442,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3417,Z7725,(R u1 Z44 1)⟩,⟨(R Z905 u22 22),Z4688,(R Z905 u22 22),(R Z905 u22 22)⟩,⟨(R u92 Z1669 92),(R Z5670 u32 32),(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R Z2652 u60 60),(R Z6925 u16 16),(R Z2652 u60 60),(R Z2652 u60 60)⟩⟩,⟨⟨(R u65 Z221 65),Z3641,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R Z1068 u23 23),(R Z4962 u22 22),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1939,(R Z6098 u64 64),Z1939,Z1939⟩,⟨Z2795,(R (R Z7187 u16 16) u64 64),Z2795,Z2795⟩⟩,⟨⟨(R Z379 u16 16),Z3848,(R Z379 u16 16),(R Z379 u16 16)⟩,⟨Z1255,(R Z5166 u78 78),Z1255,Z1255⟩,⟨(R Z2204 u108 108),(R Z6446 u64 64),(R Z2204 u108 108),(R Z2204 u108 108)⟩,⟨(R u124 Z2973 124),(R Z7346 u16 16),(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R (R Z588 u16 16) u28 28),Z4228,(R (R Z588 u16 16) u28 28),(R (R Z588 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1446 92) 124),(R (R Z5433 u22 22) u32 32),(R u124 (R u92 Z1446 92) 124),(R u124 (R u92 Z1446 92) 124)⟩,⟨(R u49 Z2490 49),(R Z6775 u16 16),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨Z3211,Z7483,Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u1 Z92 1),Z3464,(R Z7829 u64 64),(R u1 Z92 1)⟩,⟨Z934,(R Z4789 u32 32),Z934,Z934⟩,⟨Z1770,(R Z5753 u32 32),Z1770,Z1770⟩,⟨(R u124 Z2672 124),Z6979,(R u124 Z2672 124),(R u124 Z2672 124)⟩⟩,⟨⟨(R Z272 u22 22),Z3684,(R Z272 u22 22),(R Z272 u22 22)⟩,⟨Z1134,(R Z5020 u32 32),Z1134,Z1134⟩,⟨Z1987,Z6186,Z1987,Z1987⟩,⟨Z2840,(R Z7278 u104 104),Z2840,Z2840⟩⟩,⟨⟨Z406,Z3886,Z406,Z406⟩,⟨Z1302,(R Z5216 u22 22),Z1302,Z1302⟩,⟨(R u107 Z2238 107),(R Z6605 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u124 (R u107 Z3028 107) 124),(R (R Z7382 u16 16) u64 64),(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R u45 Z627 45),(R Z4356 u22 22),(R u45 Z627 45),(R u45 Z627 45)⟩,⟨(R u30 Z1471 30),(R Z5462 u22 22),(R u30 Z1471 30),(R u30 Z1471 30)⟩,⟨(R u113 Z2513 113),Z6801,(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨(R Z3263 u111 111),(R Z7554 u104 104),(R Z3263 u111 111),(R Z3263 u111 111)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3317,Z7635,(R u1 Z9 1)⟩,⟨Z755,(R Z4556 u32 32),Z755,Z755⟩,⟨(R u30 (R Z1544 u22 22) 30),Z5594,(R u30 (R Z1544 u22 22) 30),(R u30 (R Z1544 u22 22) 30)⟩,⟨(R u113 Z2551 113),(R Z6869 u104 104),(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z161,Z3525,(R Z7852 u64 64),Z161⟩,⟨Z996,(R Z4860 u32 32),Z996,Z996⟩,⟨Z1849,Z5826,Z1849,Z1849⟩,⟨Z2746,(R Z7063 u16 16),Z2746,Z2746⟩⟩,⟨⟨Z330,Z3763,Z330,Z330⟩,⟨(R u87 Z1186 87),(R Z5087 u78 78),(R u87 Z1186 87),(R u87 Z1186 87)⟩,⟨(R (R Z2046 u104 104) u111 111),Z6298,(R (R Z2046 u104 104) u111 111),(R (R Z2046 u104 104) u111 111)⟩,⟨Z2877,(R Z7305 u16 16),Z2877,Z2877⟩⟩,⟨⟨Z495,Z4108,Z495,Z495⟩,⟨(R u92 Z1347 92),(R Z5319 u22 22),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 Z2322 109),Z6690,(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3105,(R Z7410 u64 64),Z3105,Z3105⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3373,Z7678,(R u65 Z30 65)⟩,⟨(R u49 (R u1 Z840 1) 49),Z4592,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1611,Z5623,Z1611,Z1611⟩,⟨(R u113 Z2604 113),Z6893,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z189,Z3598,Z189,Z189⟩,⟨(R u92 Z1029 92),(R Z4922 u22 22),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨(R (R Z1888 u104 104) u108 108),Z6034,(R (R Z1888 u104 104) u108 108),(R (R Z1888 u104 104) u108 108)⟩,⟨Z2778,(R Z7169 u64 64),Z2778,Z2778⟩⟩,⟨⟨Z356,Z3820,Z356,Z356⟩,⟨Z1220,(R Z5134 u78 78),Z1220,Z1220⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6390,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨(R u113 Z2930 113),(R Z7329 u16 16),(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z545 107),(R Z4166 u78 78),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1392 92),Z5371,(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u112 (R u109 Z2358 109) 112),(R Z6742 u104 104),(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,⟨(R u30 Z3165 30),Z7466,(R u30 Z3165 30),(R u30 Z3165 30)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3434,(R Z7803 u104 104),(R u65 Z64 65)⟩,⟨Z920,Z4716,Z920,Z920⟩,⟨(R u49 (R u1 Z1697 1) 49),Z5689,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨Z2660,(R (R Z6931 u16 16) u64 64),Z2660,Z2660⟩⟩,⟨⟨(R u65 Z231 65),Z3654,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1076,Z4989,Z1076,Z1076⟩,⟨Z1956,Z6118,Z1956,Z1956⟩,⟨Z2815,Z7200,Z2815,Z2815⟩⟩,⟨⟨Z385,Z3868,Z385,Z385⟩,⟨Z1276,(R Z5182 u78 78),Z1276,Z1276⟩,⟨(R u43 Z2213 43),Z6474,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨Z2982,(R Z7350 u16 16),Z2982,Z2982⟩⟩,⟨⟨Z593,Z4248,Z593,Z593⟩,⟨(R u92 Z1451 92),(R Z5439 u22 22),(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u49 Z2495 49),Z6779,(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R Z3236 u64 64),(R Z7488 u64 64),(R Z3236 u64 64),(R Z3236 u64 64)⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3489,(R Z7835 u104 104),(R u65 Z116 65)⟩,⟨(R Z959 u23 23),(R Z4800 u22 22),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1775,(R Z5760 u32 32),Z1775,Z1775⟩,⟨Z2681,(R Z7021 u64 64),Z2681,Z2681⟩⟩,⟨⟨Z283,Z3708,Z283,Z283⟩,⟨(R Z1143 u94 94),(R Z5060 u78 78),(R Z1143 u94 94),(R Z1143 u94 94)⟩,⟨(R Z1991 u104 104),(R Z6210 u104 104),(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2846,Z7283,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z434 65),(R Z3991 u22 22),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1307,Z5245,Z1307,Z1307⟩,⟨(R u43 Z2244 43),(R Z6630 u104 104),(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u107 Z3037 107),(R (R Z7386 u16 16) u104 104),(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u109 Z659 109),(R Z4432 u32 32),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1506,(R (R Z5466 u22 22) u32 32),Z1506,Z1506⟩,⟨(R u113 Z2517 113),(R Z6812 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩,⟨Z3294,Z7558,Z3294,Z3294⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3321,Z7662,(R u1 Z18 1)⟩,⟨(R Z773 u111 111),(R Z4562 u32 32),(R Z773 u111 111),(R Z773 u111 111)⟩,⟨Z1585,Z5602,Z1585,Z1585⟩,⟨(R u113 Z2555 113),(R (R Z6873 u64 64) u104 104),(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z174,Z3550,Z174,Z174⟩,⟨Z1005,(R Z4866 u32 32),Z1005,Z1005⟩,⟨Z1858,Z5978,Z1858,Z1858⟩,⟨(R Z2759 u22 22),Z7110,(R Z2759 u22 22),(R Z2759 u22 22)⟩⟩,⟨⟨Z335,Z3773,Z335,Z335⟩,⟨(R u87 Z1190 87),(R (R Z5094 u22 22) u78 78),(R u87 Z1190 87),(R u87 Z1190 87)⟩,⟨Z2052,(R Z6326 u104 104),Z2052,Z2052⟩,⟨(R Z2887 u104 104),(R Z7309 u16 16),(R Z2887 u104 104),(R Z2887 u104 104)⟩⟩,⟨⟨Z505,(R (R Z4130 u22 22) u78 78),Z505,Z505⟩,⟨(R Z1358 u94 94),Z5340,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨(R u109 Z2326 109),(R Z6706 u64 64),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u45 Z3121 45),Z7426,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨Z35,Z3380,Z7682,Z35⟩,⟨(R u113 (R u65 Z866 65) 113),Z4628,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R u87 Z1615 87),Z5652,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R u113 Z2614 113),Z6910,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z193,Z3604,Z193,Z193⟩,⟨(R u92 Z1033 92),Z4941,(R u92 Z1033 92),(R u92 Z1033 92)⟩,⟨(R u45 Z1898 45),Z6054,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2782,(R Z7176 u16 16),Z2782,Z2782⟩⟩,⟨⟨Z363,Z3827,Z363,Z363⟩,⟨(R (R (R Z1225 u22 22) u23 23) u32 32),(R Z5146 u78 78),(R (R (R Z1225 u22 22) u23 23) u32 32),(R (R (R Z1225 u22 22) u23 23) u32 32)⟩,⟨Z2176,Z6406,Z2176,Z2176⟩,⟨Z2946,(R Z7336 u16 16),Z2946,Z2946⟩⟩,⟨⟨(R u107 Z554 107),(R Z4184 u78 78),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1400,(R Z5375 u32 32),Z1400,Z1400⟩,⟨(R u45 (R u43 Z2393 43) 45),(R Z6764 u16 16),(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3186,(R Z7475 u104 104),Z3186,Z3186⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3451,(R Z7817 u64 64),(R u65 Z68 65)⟩,⟨Z926,(R Z4755 u78 78),Z926,Z926⟩,⟨Z1731,(R Z5709 u32 32),Z1731,Z1731⟩,⟨Z2664,Z6942,Z2664,Z2664⟩⟩,⟨⟨Z244,Z3671,Z244,Z244⟩,⟨Z1093,(R Z5002 u32 32),Z1093,Z1093⟩,⟨Z1964,Z6142,Z1964,Z1964⟩,⟨(R u87 Z2822 87),(R Z7232 u104 104),(R u87 Z2822 87),(R u87 Z2822 87)⟩⟩,⟨⟨Z393,Z3877,Z393,Z393⟩,⟨Z1286,Z5196,Z1286,Z1286⟩,⟨(R u43 Z2218 43),Z6502,(R u43 Z2218 43),(R u43 Z2218 43)⟩,⟨(R u124 Z2986 124),(R Z7372 u16 16),(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨Z602,(R (R Z4330 u22 22) u32 32),Z602,Z602⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5444 u22 22) u32 32),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u49 Z2505 49),(R Z6787 u104 104),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3242,Z7507,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3496,(R (R Z7839 u64 64) u104 104),(R u65 Z126 65)⟩,⟨(R u87 Z968 87),(R Z4805 u22 22),(R u87 Z968 87),(R u87 Z968 87)⟩,⟨Z1781,(R Z5766 u32 32),Z1781,Z1781⟩,⟨(R u113 Z2708 113),(R (R Z7026 u64 64) u104 104),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z292,Z3715,Z292,Z292⟩,⟨(R Z1147 u94 94),(R Z5067 u78 78),(R Z1147 u94 94),(R Z1147 u94 94)⟩,⟨(R Z1995 u104 104),Z6226,(R Z1995 u104 104),(R Z1995 u104 104)⟩,⟨Z2853,Z7288,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z446 65),Z4020,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1316,Z5266,Z1316,Z1316⟩,⟨(R u45 Z2303 45),Z6646,(R u45 Z2303 45),(R u45 Z2303 45)⟩,⟨(R u107 Z3045 107),(R Z7390 u16 16),(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R Z665 u78 78),Z4488,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R Z1513 u94 94),(R (R Z5472 u22 22) u32 32),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨Z2522,(R Z6823 u104 104),Z2522,Z2522⟩,⟨(R u112 Z3298 112),(R Z7563 u64 64),(R u112 Z3298 112),(R u112 Z3298 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3326,Z7670,(R u65 Z22 65)⟩,⟨Z809,(R Z4568 u32 32),Z809,Z809⟩,⟨Z1601,(R Z5608 u32 32),Z1601,Z1601⟩,⟨Z2574,(R Z6877 u64 64),Z2574,Z2574⟩⟩,⟨⟨Z180,Z3557,Z180,Z180⟩,⟨(R u92 Z1020 92),(R (R Z4906 u22 22) u78 78),(R u92 Z1020 92),(R u92 Z1020 92)⟩,⟨Z1863,(R Z6005 u104 104),Z1863,Z1863⟩,⟨Z2768,(R Z7146 u104 104),Z2768,Z2768⟩⟩,⟨⟨(R u87 Z342 87),Z3795,(R u87 Z342 87),(R u87 Z342 87)⟩,⟨(R u87 Z1194 87),(R (R Z5101 u22 22) u78 78),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z2059,(R Z6346 u64 64),Z2059,Z2059⟩,⟨(R Z2891 u104 104),(R Z7316 u16 16),(R Z2891 u104 104),(R Z2891 u104 104)⟩⟩,⟨⟨Z509,(R Z4148 u78 78),Z509,Z509⟩,⟨(R Z1382 u28 28),Z5346,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u45 Z2334 45),Z6719,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨(R u109 Z3141 109),Z7430,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3394,(R Z7687 u64 64),(R u1 Z40 1)⟩,⟨Z883,Z4652,Z883,Z883⟩,⟨(R u92 Z1656 92),(R Z5664 u32 32),(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨Z2628,(R Z6919 u16 16),Z2628,Z2628⟩⟩,⟨⟨(R u1 Z200 1),Z3633,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R (R Z1063 u22 22) u23 23),(R (R Z4956 u22 22) u32 32),(R (R Z1063 u22 22) u23 23),(R (R Z1063 u22 22) u23 23)⟩,⟨(R u109 Z1925 109),Z6082,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2786,(R Z7183 u16 16),Z2786,Z2786⟩⟩,⟨⟨Z372,Z3831,Z372,Z372⟩,⟨(R u87 Z1231 87),(R (R Z5151 u32 32) u78 78),(R u87 Z1231 87),(R u87 Z1231 87)⟩,⟨Z2200,Z6430,Z2200,Z2200⟩,⟨(R Z2968 u60 60),(R Z7340 u16 16),(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨Z559,(R Z4214 u32 32),Z559,Z559⟩,⟨(R u92 Z1441 92),(R Z5381 u32 32),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨(R u112 (R (R (R Z2482 u104 104) u108 108) u111 111) 112),(R Z6768 u16 16),(R u112 (R (R (R Z2482 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2482 u104 104) u108 108) u111 111) 112)⟩,⟨(R Z3207 u94 94),Z7479,(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩⟩,⟨⟨⟨Z87,Z3458,(R Z7821 u104 104),Z87⟩,⟨Z930,(R Z4766 u78 78),Z930,Z930⟩,⟨Z1755,(R Z5715 u32 32),Z1755,Z1755⟩,⟨(R u124 Z2668 124),Z6974,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z262,Z3677,Z262,Z262⟩,⟨Z1127,(R Z5014 u32 32),Z1127,Z1127⟩,⟨Z1969,(R Z6170 u16 16),Z1969,Z1969⟩,⟨(R u87 Z2831 87),(R Z7266 u104 104),(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨(R Z402 u104 104),Z3882,(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1293,(R Z5210 u22 22),Z1293,Z1293⟩,⟨(R u43 Z2225 43),Z6518,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2991,(R (R Z7376 u16 16) u64 64),Z2991,Z2991⟩⟩,⟨⟨(R Z613 u108 108),(R Z4339 u22 22),(R Z613 u108 108),(R Z613 u108 108)⟩,⟨(R u92 Z1460 92),(R (R Z5454 u22 22) u32 32),(R u92 Z1460 92),(R u92 Z1460 92)⟩,⟨(R u113 Z2509 113),Z6793,(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨(R Z3258 u111 111),Z7541,(R Z3258 u111 111),(R Z3258 u111 111)⟩⟩⟩,⟨⟨⟨Z139,Z3503,Z7843,Z139⟩,⟨(R u87 Z980 87),(R Z4828 u32 32),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1807,(R Z5772 u32 32),Z1807,Z1807⟩,⟨(R u113 Z2718 113),(R Z7047 u104 104),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3722,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨(R u87 Z1178 87),(R Z5075 u78 78),(R u87 Z1178 87),(R u87 Z1178 87)⟩,⟨Z2015,(R Z6246 u16 16),Z2015,Z2015⟩,⟨(R Z2864 u64 64),(R Z7293 u16 16),(R Z2864 u64 64),(R Z2864 u64 64)⟩⟩,⟨⟨Z471,(R Z4052 u78 78),Z471,Z471⟩,⟨(R u30 Z1326 30),(R Z5271 u32 32),(R u30 Z1326 30),(R u30 Z1326 30)⟩,⟨(R u45 Z2309 45),(R Z6655 u104 104),(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u124 Z3083 124),(R (R Z7396 u16 16) u64 64),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨Z724,(R Z4514 u32 32),Z724,Z724⟩,⟨(R Z1517 u94 94),(R Z5487 u22 22),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u49 Z2526 49),(R Z6833 u104 104),(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨(R u124 Z3303 124),(R Z7612 u104 104),(R u124 Z3303 124),(R u124 Z3303 124)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),(R u124 Z3308 124),(R Z7620 u104 104),(R u1 Z5 1)⟩,⟨Z751,Z4540,Z751,Z751⟩,⟨(R u30 Z1538 30),(R Z5508 u22 22),(R u30 Z1538 30),(R u30 Z1538 30)⟩,⟨(R u49 Z2531 49),(R Z6863 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z158,Z3521,Z7849,Z158⟩,⟨Z992,(R Z4849 u32 32),Z992,Z992⟩,⟨(R u107 Z1828 107),(R Z5784 u32 32),(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2731,(R Z7057 u16 16),Z2731,Z2731⟩⟩,⟨⟨(R Z321 u23 23),Z3739,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨(R u87 Z1183 87),(R Z5082 u78 78),(R u87 Z1183 87),(R u87 Z1183 87)⟩,⟨Z2022,(R Z6278 u16 16),Z2022,Z2022⟩,⟨Z2870,(R (R Z7301 u16 16) u104 104),Z2870,Z2870⟩⟩,⟨⟨Z484,Z4092,Z484,Z484⟩,⟨Z1341,(R Z5315 u22 22),Z1341,Z1341⟩,⟨(R u109 Z2315 109),Z6678,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨(R u124 (R u92 Z3093 92) 124),(R Z7405 u104 104),(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z3355,(R Z7675 u104 104),(R u65 Z27 65)⟩,⟨(R u112 Z822 112),(R Z4582 u32 32),(R u112 Z822 112),(R u112 Z822 112)⟩,⟨Z1608,(R Z5615 u32 32),Z1608,Z1608⟩,⟨(R u49 Z2588 49),(R Z6885 u16 16),(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z186,Z3575,Z186,Z186⟩,⟨(R u92 Z1026 92),(R Z4915 u78 78),(R u92 Z1026 92),(R u92 Z1026 92)⟩,⟨(R (R Z1884 u104 104) u108 108),Z6018,(R (R Z1884 u104 104) u108 108),(R (R Z1884 u104 104) u108 108)⟩,⟨Z2775,(R Z7161 u104 104),Z2775,Z2775⟩⟩,⟨⟨Z348,Z3814,Z348,Z348⟩,⟨(R u87 Z1199 87),(R Z5127 u78 78),(R u87 Z1199 87),(R u87 Z1199 87)⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z6378 u104 104),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u113 Z2921 113),(R Z7324 u16 16),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u43 Z522 43),(R Z4156 u78 78),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1389 92),Z5362,(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u45 Z2339 45),(R Z6732 u16 16),(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u109 Z3151 109),(R Z7443 u64 64),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3418,(R Z7729 u64 64),(R u1 Z45 1)⟩,⟨(R Z906 u22 22),Z4692,(R Z906 u22 22),(R Z906 u22 22)⟩,⟨(R u92 Z1670 92),(R Z5671 u32 32),(R u92 Z1670 92),(R u92 Z1670 92)⟩,⟨(R Z2653 u60 60),(R (R Z6926 u16 16) u104 104),(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨(R u65 Z225 65),Z3649,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R u87 Z1070 87),(R Z4964 u22 22),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1943,Z6102,Z1943,Z1943⟩,⟨Z2801,Z7191,Z2801,Z2801⟩⟩,⟨⟨Z380,Z3854,Z380,Z380⟩,⟨Z1258,(R Z5170 u78 78),Z1258,Z1258⟩,⟨(R Z2205 u108 108),Z6450,(R Z2205 u108 108),(R Z2205 u108 108)⟩,⟨(R u124 Z2975 124),(R (R Z7347 u16 16) u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R (R Z590 u16 16) u28 28),Z4232,(R (R Z590 u16 16) u28 28),(R (R Z590 u16 16) u28 28)⟩,⟨(R u92 Z1447 92),(R Z5434 u22 22),(R u92 Z1447 92),(R u92 Z1447 92)⟩,⟨(R u49 Z2491 49),(R Z6776 u16 16),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨(R Z3232 u64 64),Z7484,(R Z3232 u64 64),(R Z3232 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3465,(R Z7831 u64 64),(R u1 Z100 1)⟩,⟨Z936,Z4791,Z936,Z936⟩,⟨Z1771,(R Z5754 u32 32),Z1771,Z1771⟩,⟨Z2673,Z6980,Z2673,Z2673⟩⟩,⟨⟨(R Z273 u22 22),Z3686,(R Z273 u22 22),(R Z273 u22 22)⟩,⟨Z1137,Z5032,Z1137,Z1137⟩,⟨Z1988,Z6190,Z1988,Z1988⟩,⟨Z2841,(R Z7279 u104 104),Z2841,Z2841⟩⟩,⟨⟨(R u1 Z408 1),(R Z3979 u78 78),(R u1 Z408 1),(R u1 Z408 1)⟩,⟨Z1304,(R Z5220 u22 22),Z1304,Z1304⟩,⟨(R u107 Z2239 107),(R Z6606 u104 104),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u124 (R u107 Z3031 107) 124),(R (R Z7383 u16 16) u104 104),(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨(R u45 Z628 45),(R Z4364 u22 22),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1503,(R Z5463 u22 22),Z1503,Z1503⟩,⟨(R u113 Z2514 113),Z6803,(R u113 Z2514 113),(R u113 Z2514 113)⟩,⟨(R u124 Z3291 124),(R Z7555 u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z11 1),Z3318,(R Z7637 u104 104),(R u1 Z11 1)⟩,⟨Z756,(R Z4558 u32 32),Z756,Z756⟩,⟨(R (R u30 (R Z1545 u22 22) 30) u32 32),Z5596,(R (R u30 (R Z1545 u22 22) 30) u32 32),(R (R u30 (R Z1545 u22 22) 30) u32 32)⟩,⟨(R u113 Z2552 113),(R Z6870 u104 104),(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z162,Z3545,Z162,Z162⟩,⟨Z999,(R Z4861 u32 32),Z999,Z999⟩,⟨Z1850,Z5962,Z1850,Z1850⟩,⟨Z2748,(R Z7076 u104 104),Z2748,Z2748⟩⟩,⟨⟨(R u87 Z332 87),Z3765,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨(R u87 Z1187 87),(R (R Z5089 u22 22) u78 78),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨(R (R Z2047 u104 104) u111 111),Z6306,(R (R Z2047 u104 104) u111 111),(R (R Z2047 u104 104) u111 111)⟩,⟨Z2879,(R (R Z7306 u16 16) u64 64),Z2879,Z2879⟩⟩,⟨⟨Z499,Z4116,Z499,Z499⟩,⟨(R u92 Z1348 92),(R Z5321 u22 22),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u109 Z2323 109),Z6694,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R u45 Z3108 45),(R Z7417 u104 104),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3375,Z7679,(R u65 Z31 65)⟩,⟨(R u49 (R u1 Z846 1) 49),Z4616,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨(R u87 Z1612 87),Z5626,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u113 Z2605 113),(R Z6895 u104 104),(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z190,Z3601,Z190,Z190⟩,⟨(R u92 Z1030 92),(R Z4927 u32 32),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨(R (R Z1889 u104 104) u108 108),(R Z6038 u16 16),(R (R Z1889 u104 104) u108 108),(R (R Z1889 u104 104) u108 108)⟩,⟨Z2779,(R Z7171 u64 64),Z2779,Z2779⟩⟩,⟨⟨Z357,Z3823,Z357,Z357⟩,⟨(R (R (R Z1222 u22 22) u23 23) u32 32),(R Z5136 u78 78),(R (R (R Z1222 u22 22) u23 23) u32 32),(R (R (R Z1222 u22 22) u23 23) u32 32)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6394,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨(R u113 Z2934 113),(R (R Z7331 u16 16) u64 64),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z547 107),(R Z4168 u78 78),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1393 92),Z5372,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u109 Z2360 109),(R Z6748 u16 16),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R u30 Z3167 30),(R Z7468 u104 104),(R u30 Z3167 30),(R u30 Z3167 30)⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3436,(R Z7804 u104 104),(R u65 Z65 65)⟩,⟨Z921,Z4720,Z921,Z921⟩,⟨(R u113 (R u65 Z1714 65) 113),Z5694,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2661,Z6934,Z2661,Z2661⟩⟩,⟨⟨(R u65 Z232 65),Z3658,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1077,(R Z4992 u32 32),Z1077,Z1077⟩,⟨Z1959,Z6122,Z1959,Z1959⟩,⟨(R u87 Z2817 87),(R Z7201 u64 64),(R u87 Z2817 87),(R u87 Z2817 87)⟩⟩,⟨⟨Z387,Z3873,Z387,Z387⟩,⟨Z1279,(R Z5192 u78 78),Z1279,Z1279⟩,⟨(R u43 Z2214 43),Z6478,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 Z2983 124),(R Z7351 u16 16),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u92 Z594 92),Z4252,(R u92 Z594 92),(R u92 Z594 92)⟩,⟨(R u124 (R u92 Z1452 92) 124),(R Z5441 u22 22),(R u124 (R u92 Z1452 92) 124),(R u124 (R u92 Z1452 92) 124)⟩,⟨(R u49 Z2496 49),Z6780,(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨Z3237,Z7496,Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3491,(R (R Z7836 u64 64) u104 104),(R u65 Z117 65)⟩,⟨Z960,(R Z4801 u22 22),Z960,Z960⟩,⟨Z1778,(R Z5761 u32 32),Z1778,Z1778⟩,⟨(R u49 Z2682 49),(R Z7022 u104 104),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z285,Z3710,Z285,Z285⟩,⟨Z1144,(R Z5061 u78 78),Z1144,Z1144⟩,⟨(R Z1992 u104 104),Z6214,(R Z1992 u104 104),(R Z1992 u104 104)⟩,⟨Z2847,Z7285,Z2847,Z2847⟩⟩,⟨⟨(R u65 Z437 65),(R Z4010 u32 32),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u30 Z1312 30),(R Z5248 u32 32),(R u30 Z1312 30),(R u30 Z1312 30)⟩,⟨(R u43 Z2246 43),Z6634,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u107 Z3041 107),(R (R (R Z7387 u16 16) u64 64) u104 104),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z660 109),Z4444,(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1507,(R (R Z5467 u22 22) u32 32),Z1507,Z1507⟩,⟨(R u113 Z2518 113),Z6813,(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨(R u124 Z3295 124),Z7559,(R u124 Z3295 124),(R u124 Z3295 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3322,(R Z7667 u104 104),(R u65 Z19 65)⟩,⟨(R Z774 u111 111),(R Z4563 u32 32),(R Z774 u111 111),(R Z774 u111 111)⟩,⟨Z1588,Z5604,Z1588,Z1588⟩,⟨(R u113 Z2556 113),Z6874,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z176,Z3551,Z176,Z176⟩,⟨Z1008,(R Z4867 u32 32),Z1008,Z1008⟩,⟨Z1859,Z5986,Z1859,Z1859⟩,⟨(R Z2760 u22 22),Z7111,(R Z2760 u22 22),(R Z2760 u22 22)⟩⟩,⟨⟨(R u87 Z336 87),Z3774,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨(R u87 Z1191 87),(R (R Z5096 u22 22) u78 78),(R u87 Z1191 87),(R u87 Z1191 87)⟩,⟨Z2053,Z6330,Z2053,Z2053⟩,⟨Z2888,(R Z7313 u16 16),Z2888,Z2888⟩⟩,⟨⟨(R Z506 u78 78),(R Z4142 u78 78),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1360,Z5341,Z1360,Z1360⟩,⟨(R u109 Z2327 109),(R Z6710 u64 64),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u109 Z3134 109),Z7427,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3382,Z7683,(R u1 Z36 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4636,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R u87 Z1616 87),(R Z5653 u32 32),(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u113 Z2616 113),(R Z6911 u104 104),(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z194,Z3613,Z194,Z194⟩,⟨(R u92 Z1035 92),(R Z4942 u32 32),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1913,Z6058,Z1913,Z1913⟩,⟨Z2783,(R Z7177 u16 16),Z2783,Z2783⟩⟩,⟨⟨Z365,Z3828,Z365,Z365⟩,⟨(R u87 Z1228 87),(R (R Z5148 u32 32) u78 78),(R u87 Z1228 87),(R u87 Z1228 87)⟩,⟨Z2177,Z6418,Z2177,Z2177⟩,⟨Z2952,(R (R Z7337 u16 16) u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u107 Z556 107),(R Z4188 u78 78),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1401,(R Z5376 u32 32),Z1401,Z1401⟩,⟨(R u45 (R u43 Z2394 43) 45),(R Z6765 u16 16),(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3195,(R Z7476 u104 104),Z3195,Z3195⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3452,(R Z7818 u104 104),(R u65 Z69 65)⟩,⟨Z927,(R Z4757 u78 78),Z927,Z927⟩,⟨Z1742,(R Z5710 u32 32),Z1742,Z1742⟩,⟨(R u124 Z2665 124),(R Z6953 u104 104),(R u124 Z2665 124),(R u124 Z2665 124)⟩⟩,⟨⟨Z247,Z3672,Z247,Z247⟩,⟨Z1122,Z5010,Z1122,Z1122⟩,⟨Z1965,Z6150,Z1965,Z1965⟩,⟨(R u87 Z2823 87),(R Z7237 u64 64),(R u87 Z2823 87),(R u87 Z2823 87)⟩⟩,⟨⟨Z396,Z3878,Z396,Z396⟩,⟨Z1287,Z5197,Z1287,Z1287⟩,⟨(R u43 Z2222 43),Z6506,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 Z2987 124),(R Z7373 u16 16),(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R u92 Z603 92),(R (R Z4332 u22 22) u32 32),(R u92 Z603 92),(R u92 Z603 92)⟩,⟨(R u124 (R u92 Z1457 92) 124),(R Z5446 u22 22),(R u124 (R u92 Z1457 92) 124),(R u124 (R u92 Z1457 92) 124)⟩,⟨(R u113 Z2506 113),Z6788,(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨Z3244,Z7508,Z3244,Z3244⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3498,(R Z7840 u104 104),(R u65 Z127 65)⟩,⟨(R u87 Z969 87),(R Z4811 u22 22),(R u87 Z969 87),(R u87 Z969 87)⟩,⟨Z1782,(R Z5767 u32 32),Z1782,Z1782⟩,⟨(R u113 Z2712 113),Z7031,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3716,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨(R u87 Z1175 87),(R Z5071 u78 78),(R u87 Z1175 87),(R u87 Z1175 87)⟩,⟨Z1996,(R Z6230 u64 64),Z1996,Z1996⟩,⟨Z2856,(R Z7289 u64 64),Z2856,Z2856⟩⟩,⟨⟨(R u65 Z449 65),Z4036,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1317,(R Z5268 u32 32),Z1317,Z1317⟩,⟨(R u45 Z2306 45),(R Z6650 u64 64),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u124 Z3079 124),(R (R Z7391 u16 16) u64 64),(R u124 Z3079 124),(R u124 Z3079 124)⟩⟩,⟨⟨(R u30 Z679 30),Z4508,(R u30 Z679 30),(R u30 Z679 30)⟩,⟨(R Z1514 u94 94),(R Z5475 u22 22),(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u49 Z2523 49),Z6824,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨(R u112 Z3300 112),(R Z7572 u104 104),(R u112 Z3300 112),(R u112 Z3300 112)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3328,Z7671,(R u65 Z23 65)⟩,⟨(R u112 Z810 112),(R Z4573 u32 32),(R u112 Z810 112),(R u112 Z810 112)⟩,⟨Z1602,(R Z5609 u32 32),Z1602,Z1602⟩,⟨Z2575,Z6878,Z2575,Z2575⟩⟩,⟨⟨Z182,Z3559,Z182,Z182⟩,⟨Z1021,(R Z4908 u78 78),Z1021,Z1021⟩,⟨Z1866,(R Z6006 u104 104),Z1866,Z1866⟩,⟨Z2769,(R Z7152 u104 104),Z2769,Z2769⟩⟩,⟨⟨(R u87 Z343 87),Z3800,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R u87 Z1195 87),(R Z5116 u78 78),(R u87 Z1195 87),(R u87 Z1195 87)⟩,⟨Z2061,Z6350,Z2061,Z2061⟩,⟨(R Z2892 u104 104),(R Z7318 u16 16),(R Z2892 u104 104),(R Z2892 u104 104)⟩⟩,⟨⟨(R Z510 u78 78),(R (R Z4149 u32 32) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1383 u28 28),Z5350,(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u45 Z2335 45),Z6723,(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨(R u109 Z3143 109),Z7431,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3395,Z7710,(R u1 Z41 1)⟩,⟨Z898,Z4668,Z898,Z898⟩,⟨(R u92 Z1657 92),(R Z5665 u32 32),(R u92 Z1657 92),(R u92 Z1657 92)⟩,⟨Z2647,(R Z6920 u16 16),Z2647,Z2647⟩⟩,⟨⟨(R u1 Z201 1),Z3635,(R u1 Z201 1),(R u1 Z201 1)⟩,⟨(R (R Z1064 u22 22) u23 23),(R Z4957 u22 22),(R (R Z1064 u22 22) u23 23),(R (R Z1064 u22 22) u23 23)⟩,⟨(R u109 Z1930 109),Z6086,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2787,(R Z7184 u16 16),Z2787,Z2787⟩⟩,⟨⟨(R Z375 u16 16),Z3842,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨(R u87 Z1233 87),(R (R Z5153 u32 32) u78 78),(R u87 Z1233 87),(R u87 Z1233 87)⟩,⟨Z2201,Z6434,Z2201,Z2201⟩,⟨(R Z2970 u60 60),(R Z7341 u16 16),(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨Z565,(R Z4216 u32 32),Z565,Z565⟩,⟨(R u92 Z1442 92),Z5388,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u112 (R (R (R Z2483 u104 104) u108 108) u111 111) 112),(R Z6771 u16 16),(R u112 (R (R (R Z2483 u104 104) u108 108) u111 111) 112),(R u112 (R (R (R Z2483 u104 104) u108 108) u111 111) 112)⟩,⟨(R Z3208 u94 94),Z7480,(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩⟩,⟨⟨⟨Z88,Z3460,(R (R Z7822 u64 64) u104 104),Z88⟩,⟨Z931,(R Z4769 u22 22),Z931,Z931⟩,⟨Z1756,(R Z5716 u32 32),Z1756,Z1756⟩,⟨(R u124 Z2669 124),Z6975,(R u124 Z2669 124),(R u124 Z2669 124)⟩⟩,⟨⟨(R Z268 u22 22),Z3679,(R Z268 u22 22),(R Z268 u22 22)⟩,⟨Z1128,(R Z5015 u32 32),Z1128,Z1128⟩,⟨Z1975,Z6174,Z1975,Z1975⟩,⟨(R u87 Z2832 87),(R Z7272 u104 104),(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨(R Z403 u104 104),Z3883,(R Z403 u104 104),(R Z403 u104 104)⟩,⟨Z1296,(R Z5211 u22 22),Z1296,Z1296⟩,⟨(R u107 Z2232 107),Z6522,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z2992,(R (R Z7377 u16 16) u104 104),Z2992,Z2992⟩⟩,⟨⟨Z618,(R Z4340 u22 22),Z618,Z618⟩,⟨Z1466,(R Z5456 u22 22),Z1466,Z1466⟩,⟨(R u113 Z2510 113),Z6794,(R u113 Z2510 113),(R u113 Z2510 113)⟩,⟨(R Z3260 u111 111),(R Z7546 u104 104),(R Z3260 u111 111),(R Z3260 u111 111)⟩⟩⟩,⟨⟨⟨Z141,Z3505,Z7844,Z141⟩,⟨(R u87 Z981 87),Z4832,(R u87 Z981 87),(R u87 Z981 87)⟩,⟨(R u107 Z1815 107),(R Z5773 u32 32),(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2719 113),(R Z7052 u64 64),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3733,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨(R u87 Z1179 87),(R Z5076 u78 78),(R u87 Z1179 87),(R u87 Z1179 87)⟩,⟨Z2017,(R Z6250 u16 16),Z2017,Z2017⟩,⟨(R Z2865 u64 64),(R Z7294 u16 16),(R Z2865 u64 64),(R Z2865 u64 64)⟩⟩,⟨⟨Z472,Z4056,Z472,Z472⟩,⟨Z1327,(R Z5273 u32 32),Z1327,Z1327⟩,⟨(R u45 Z2310 45),(R Z6658 u104 104),(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u124 (R u92 Z3085 92) 124),(R (R Z7397 u16 16) u64 64),(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨(R Z746 u16 16),(R Z4515 u32 32),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨Z1518,(R Z5495 u22 22),Z1518,Z1518⟩,⟨(R u49 Z2527 49),(R Z6838 u64 64),(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨(R u112 Z3304 112),Z7613,(R u112 Z3304 112),(R u112 Z3304 112)⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),(R u124 (R u112 Z3309 112) 124),(R Z7621 u104 104),(R u1 Z7 1)⟩,⟨Z752,Z4548,Z752,Z752⟩,⟨(R (R u30 (R Z1540 u22 22) 30) u32 32),Z5587,(R (R u30 (R Z1540 u22 22) 30) u32 32),(R (R u30 (R Z1540 u22 22) 30) u32 32)⟩,⟨(R u49 Z2532 49),Z6867,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z159,Z3522,(R Z7850 u64 64),Z159⟩,⟨Z993,Z4857,Z993,Z993⟩,⟨Z1833,(R Z5785 u32 32),Z1833,Z1833⟩,⟨Z2734,(R Z7060 u16 16),Z2734,Z2734⟩⟩,⟨⟨(R Z323 u23 23),Z3741,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨(R u87 Z1184 87),(R Z5084 u78 78),(R u87 Z1184 87),(R u87 Z1184 87)⟩,⟨(R (R Z2043 u104 104) u111 111),(R (R Z6290 u16 16) u64 64),(R (R Z2043 u104 104) u111 111),(R (R Z2043 u104 104) u111 111)⟩,⟨Z2871,(R Z7302 u16 16),Z2871,Z2871⟩⟩,⟨⟨Z485,Z4096,Z485,Z485⟩,⟨Z1342,(R Z5316 u22 22),Z1342,Z1342⟩,⟨(R u109 Z2316 109),Z6682,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7406,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3357,(R Z7676 u104 104),(R u65 Z28 65)⟩,⟨(R u112 Z823 112),(R Z4584 u32 32),(R u112 Z823 112),(R u112 Z823 112)⟩,⟨(R u87 Z1609 87),(R Z5616 u32 32),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u113 Z2602 113),Z6888,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z187,Z3578,Z187,Z187⟩,⟨Z1027,(R Z4919 u78 78),Z1027,Z1027⟩,⟨(R (R Z1885 u104 104) u108 108),Z6022,(R (R Z1885 u104 104) u108 108),(R (R Z1885 u104 104) u108 108)⟩,⟨Z2776,(R (R Z7162 u64 64) u104 104),Z2776,Z2776⟩⟩,⟨⟨Z353,Z3816,Z353,Z353⟩,⟨(R u87 Z1200 87),(R (R Z5128 u32 32) u78 78),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6382,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u113 Z2924 113),(R (R Z7326 u16 16) u104 104),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u43 Z531 43),(R Z4160 u78 78),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1390 92),(R Z5363 u32 32),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u112 (R u109 Z2356 109) 112),Z6736,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,⟨Z3153,(R Z7462 u104 104),Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3432,(R Z7797 u104 104),(R u65 Z62 65)⟩,⟨Z907,Z4713,Z907,Z907⟩,⟨(R Z1675 u94 94),Z5676,(R Z1675 u94 94),(R Z1675 u94 94)⟩,⟨(R Z2654 u60 60),(R Z6927 u16 16),(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨(R u65 Z226 65),Z3652,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨(R u87 Z1071 87),(R Z4965 u22 22),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1950,Z6110,Z1950,Z1950⟩,⟨Z2804,Z7195,Z2804,Z2804⟩⟩,⟨⟨Z381,Z3861,Z381,Z381⟩,⟨Z1261,(R Z5172 u78 78),Z1261,Z1261⟩,⟨Z2206,Z6466,Z2206,Z2206⟩,⟨(R u124 Z2976 124),(R Z7348 u16 16),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R (R Z591 u16 16) u28 28),Z4240,(R (R Z591 u16 16) u28 28),(R (R Z591 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1448 92) 124),(R Z5435 u22 22),(R u124 (R u92 Z1448 92) 124),(R u124 (R u92 Z1448 92) 124)⟩,⟨(R u49 Z2492 49),(R Z6777 u16 16),(R u49 Z2492 49),(R u49 Z2492 49)⟩,⟨(R Z3234 u64 64),(R Z7485 u64 64),(R Z3234 u64 64),(R Z3234 u64 64)⟩⟩⟩,⟨⟨⟨(R u1 Z104 1),Z3467,(R Z7833 u104 104),(R u1 Z104 1)⟩,⟨(R Z957 u23 23),Z4792,(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1772,(R Z5757 u32 32),Z1772,Z1772⟩,⟨(R u124 Z2674 124),(R Z6981 u64 64),(R u124 Z2674 124),(R u124 Z2674 124)⟩⟩,⟨⟨Z276,Z3688,Z276,Z276⟩,⟨Z1140,(R Z5057 u78 78),Z1140,Z1140⟩,⟨Z1989,Z6202,Z1989,Z1989⟩,⟨Z2843,(R Z7280 u104 104),Z2843,Z2843⟩⟩,⟨⟨(R u1 Z411 1),(R Z3980 u78 78),(R u1 Z411 1),(R u1 Z411 1)⟩,⟨Z1305,Z5236,Z1305,Z1305⟩,⟨(R u107 Z2240 107),Z6610,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u124 (R u107 Z3033 107) 124),(R (R Z7384 u16 16) u104 104),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u45 Z634 45),Z4428,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1504,(R (R Z5464 u22 22) u32 32),Z1504,Z1504⟩,⟨(R u113 Z2515 113),(R Z6805 u64 64),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3292,(R (R Z7556 u64 64) u104 104),Z3292,Z3292⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3319,Z7641,(R u1 Z12 1)⟩,⟨Z758,(R Z4560 u32 32),Z758,Z758⟩,⟨Z1572,(R Z5598 u32 32),Z1572,Z1572⟩,⟨(R u113 Z2553 113),(R Z6871 u104 104),(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z164,Z3546,Z164,Z164⟩,⟨Z1001,(R Z4862 u32 32),Z1001,Z1001⟩,⟨Z1853,Z5970,Z1853,Z1853⟩,⟨(R Z2756 u22 22),(R Z7089 u104 104),(R Z2756 u22 22),(R Z2756 u22 22)⟩⟩,⟨⟨Z333,Z3767,Z333,Z333⟩,⟨(R u87 Z1188 87),(R (R Z5090 u22 22) u78 78),(R u87 Z1188 87),(R u87 Z1188 87)⟩,⟨(R Z2048 u111 111),Z6318,(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨Z2881,(R Z7307 u16 16),Z2881,Z2881⟩⟩,⟨⟨Z500,Z4120,Z500,Z500⟩,⟨(R u92 Z1349 92),(R Z5325 u22 22),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 Z2324 109),(R Z6698 u64 64),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R u45 Z3115 45),Z7418,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3376,Z7680,(R u65 Z32 65)⟩,⟨(R u49 (R u1 Z849 1) 49),Z4620,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨(R u87 Z1613 87),Z5641,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u113 Z2612 113),Z6898,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨Z191,Z3602,Z191,Z191⟩,⟨Z1031,(R Z4937 u22 22),Z1031,Z1031⟩,⟨Z1890,Z6046,Z1890,Z1890⟩,⟨Z2780,(R Z7173 u16 16),Z2780,Z2780⟩⟩,⟨⟨Z359,Z3825,Z359,Z359⟩,⟨(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R Z5138 u32 32) u78 78),(R (R (R Z1223 u22 22) u23 23) u32 32),(R (R (R Z1223 u22 22) u23 23) u32 32)⟩,⟨Z2155,(R Z6398 u64 64),Z2155,Z2155⟩,⟨(R u113 Z2937 113),(R Z7332 u16 16),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z548 107),(R Z4176 u78 78),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1394 92),(R Z5373 u32 32),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u109 Z2361 109),(R Z6758 u104 104),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨(R u30 Z3176 30),(R Z7473 u64 64),(R u30 Z3176 30),(R u30 Z3176 30)⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3437,(R Z7805 u104 104),(R u65 Z66 65)⟩,⟨Z922,Z4732,Z922,Z922⟩,⟨(R u113 (R u65 Z1720 65) 113),Z5703,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u124 Z2662 124),Z6938,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨(R u65 Z233 65),Z3660,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u87 Z1082 87),Z4998,(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1961,Z6126,Z1961,Z1961⟩,⟨(R u87 Z2820 87),(R Z7209 u104 104),(R u87 Z2820 87),(R u87 Z2820 87)⟩⟩,⟨⟨Z390,Z3874,Z390,Z390⟩,⟨Z1281,(R Z5193 u22 22),Z1281,Z1281⟩,⟨(R u43 Z2216 43),Z6486,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 Z2984 124),(R (R Z7352 u16 16) u64 64),(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z596,(R Z4276 u32 32),Z596,Z596⟩,⟨(R u92 Z1453 92),(R Z5442 u22 22),(R u92 Z1453 92),(R u92 Z1453 92)⟩,⟨(R u49 Z2499 49),Z6781,(R u49 Z2499 49),(R u49 Z2499 49)⟩,⟨Z3239,Z7504,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3493,(R Z7837 u104 104),(R u65 Z118 65)⟩,⟨(R Z962 u23 23),(R Z4802 u22 22),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1779,(R Z5762 u32 32),Z1779,Z1779⟩,⟨(R u49 Z2688 49),(R Z7024 u104 104),(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨Z286,Z3712,Z286,Z286⟩,⟨(R Z1145 u94 94),(R Z5062 u78 78),(R Z1145 u94 94),(R Z1145 u94 94)⟩,⟨(R Z1993 u104 104),Z6218,(R Z1993 u104 104),(R Z1993 u104 104)⟩,⟨Z2850,(R Z7286 u64 64),Z2850,Z2850⟩⟩,⟨⟨(R u65 Z440 65),(R Z4012 u32 32),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u30 Z1313 30),Z5254,(R u30 Z1313 30),(R u30 Z1313 30)⟩,⟨(R u43 Z2251 43),Z6638,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u107 Z3042 107),(R Z7388 u16 16),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z663 109),Z4468,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1509,(R (R Z5469 u22 22) u32 32),Z1509,Z1509⟩,⟨(R u113 Z2519 113),Z6821,(R u113 Z2519 113),(R u113 Z2519 113)⟩,⟨(R u124 (R u112 Z3296 112) 124),(R Z7560 u64 64),(R u124 (R u112 Z3296 112) 124),(R u124 (R u112 Z3296 112) 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3324,Z7668,(R u65 Z20 65)⟩,⟨(R Z775 u111 111),(R Z4564 u32 32),(R Z775 u111 111),(R Z775 u111 111)⟩,⟨Z1591,Z5606,Z1591,Z1591⟩,⟨(R u113 Z2557 113),Z6875,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z177,Z3553,Z177,Z177⟩,⟨(R u92 Z1017 92),Z4892,(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨Z1860,Z5998,Z1860,Z1860⟩,⟨Z2762,(R Z7112 u104 104),Z2762,Z2762⟩⟩,⟨⟨(R u87 Z340 87),Z3793,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨(R u87 Z1192 87),(R (R Z5098 u22 22) u78 78),(R u87 Z1192 87),(R u87 Z1192 87)⟩,⟨Z2055,Z6334,Z2055,Z2055⟩,⟨(R Z2889 u104 104),(R (R Z7314 u16 16) u104 104),(R Z2889 u104 104),(R Z2889 u104 104)⟩⟩,⟨⟨(R Z507 u78 78),(R Z4144 u78 78),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1371,(R Z5342 u32 32),Z1371,Z1371⟩,⟨(R (R u109 Z2328 109) u111 111),Z6713,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,⟨(R u109 Z3137 109),(R Z7428 u104 104),(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3388,(R Z7684 u64 64),(R u1 Z38 1)⟩,⟨(R u113 (R u65 Z875 65) 113),Z4644,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R u87 Z1618 87),Z5661,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u113 Z2617 113),(R Z6916 u64 64),(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3620,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1038,(R Z4954 u22 22),Z1038,Z1038⟩,⟨(R u109 Z1918 109),Z6074,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2784,(R Z7180 u16 16),Z2784,Z2784⟩⟩,⟨⟨Z366,Z3829,Z366,Z366⟩,⟨(R u87 Z1229 87),(R (R Z5149 u32 32) u78 78),(R u87 Z1229 87),(R u87 Z1229 87)⟩,⟨Z2178,Z6422,Z2178,Z2178⟩,⟨Z2963,(R Z7338 u16 16),Z2963,Z2963⟩⟩,⟨⟨(R u107 Z557 107),Z4204,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1403,(R Z5378 u32 32),Z1403,Z1403⟩,⟨(R u45 (R u43 Z2395 43) 45),(R Z6766 u16 16),(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3201,(R Z7477 u104 104),Z3201,Z3201⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3454,(R Z7819 u104 104),(R u65 Z70 65)⟩,⟨Z928,(R (R Z4758 u32 32) u78 78),Z928,Z928⟩,⟨Z1743,(R Z5711 u32 32),Z1743,Z1743⟩,⟨Z2666,Z6955,Z2666,Z2666⟩⟩,⟨⟨Z256,Z3674,Z256,Z256⟩,⟨Z1124,(R Z5012 u32 32),Z1124,Z1124⟩,⟨Z1966,Z6154,Z1966,Z1966⟩,⟨(R u87 Z2828 87),Z7246,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z400,Z3880,Z400,Z400⟩,⟨Z1290,(R Z5198 u32 32),Z1290,Z1290⟩,⟨(R u43 Z2223 43),(R Z6510 u104 104),(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 Z2988 124),(R Z7374 u16 16),(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨(R u92 Z605 92),(R Z4337 u22 22),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨(R u124 (R u92 Z1458 92) 124),(R Z5448 u22 22),(R u124 (R u92 Z1458 92) 124),(R u124 (R u92 Z1458 92) 124)⟩,⟨(R u113 Z2507 113),Z6790,(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨Z3246,Z7510,Z3246,Z3246⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3500,(R (R Z7841 u64 64) u104 104),(R u65 Z128 65)⟩,⟨Z970,(R Z4812 u22 22),Z970,Z970⟩,⟨Z1784,(R Z5768 u32 32),Z1784,Z1784⟩,⟨(R u113 Z2713 113),(R Z7033 u64 64),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3719,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u87 Z1176 87),(R Z5072 u78 78),(R u87 Z1176 87),(R u87 Z1176 87)⟩,⟨Z2002,(R Z6238 u16 16),Z2002,Z2002⟩,⟨Z2859,(R Z7291 u64 64),Z2859,Z2859⟩⟩,⟨⟨Z455,Z4044,Z455,Z455⟩,⟨(R u30 Z1324 30),(R Z5269 u32 32),(R u30 Z1324 30),(R u30 Z1324 30)⟩,⟨(R u45 Z2307 45),(R Z6653 u104 104),(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u124 Z3080 124),(R Z7392 u16 16),(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u30 Z688 30),Z4512,(R u30 Z688 30),(R u30 Z688 30)⟩,⟨(R Z1515 u94 94),(R Z5484 u22 22),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u49 Z2524 49),Z6826,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨(R u124 Z3301 124),(R Z7587 u64 64),(R u124 Z3301 124),(R u124 Z3301 124)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3337,(R Z7672 u64 64),(R u65 Z24 65)⟩,⟨(R u112 Z812 112),(R Z4574 u32 32),(R u112 Z812 112),(R u112 Z812 112)⟩,⟨Z1605,(R Z5610 u32 32),Z1605,Z1605⟩,⟨(R u49 Z2576 49),Z6879,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z183,Z3560,Z183,Z183⟩,⟨(R u92 Z1023 92),(R Z4910 u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1867,(R Z6007 u104 104),Z1867,Z1867⟩,⟨Z2770,(R Z7157 u64 64),Z2770,Z2770⟩⟩,⟨⟨Z344,Z3810,Z344,Z344⟩,⟨(R u87 Z1196 87),(R (R Z5117 u32 32) u78 78),(R u87 Z1196 87),(R u87 Z1196 87)⟩,⟨Z2062,Z6358,Z2062,Z2062⟩,⟨Z2893,(R (R Z7319 u16 16) u64 64),Z2893,Z2893⟩⟩,⟨⟨(R Z511 u78 78),(R (R Z4150 u32 32) u78 78),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1384 u28 28),Z5351,(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u45 Z2336 45),Z6724,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨(R u109 Z3145 109),(R Z7433 u64 64),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3412,(R Z7711 u64 64),(R u1 Z42 1)⟩,⟨Z899,Z4672,Z899,Z899⟩,⟨Z1661,(R Z5666 u32 32),Z1661,Z1661⟩,⟨(R Z2650 u60 60),(R Z6921 u16 16),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨(R u1 Z206 1),Z3637,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1065 u22 22) u23 23),(R Z4958 u22 22),(R (R Z1065 u22 22) u23 23),(R (R Z1065 u22 22) u23 23)⟩,⟨(R u109 Z1931 109),Z6090,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2789,(R Z7185 u16 16),Z2789,Z2789⟩⟩,⟨⟨(R Z377 u16 16),Z3845,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1253,(R (R Z5155 u32 32) u78 78),Z1253,Z1253⟩,⟨(R Z2202 u108 108),Z6438,(R Z2202 u108 108),(R Z2202 u108 108)⟩,⟨Z2971,(R (R Z7342 u16 16) u64 64),Z2971,Z2971⟩⟩,⟨⟨(R (R Z586 u16 16) u28 28),Z4220,(R (R Z586 u16 16) u28 28),(R (R Z586 u16 16) u28 28)⟩,⟨(R u124 (R u92 Z1443 92) 124),(R Z5431 u22 22),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u112 (R (R Z2484 u108 108) u111 111) 112),(R (R Z6773 u16 16) u104 104),(R u112 (R (R Z2484 u108 108) u111 111) 112),(R u112 (R (R Z2484 u108 108) u111 111) 112)⟩,⟨(R Z3209 u94 94),Z7481,(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3462,Z7824,(R u1 Z89 1)⟩,⟨Z932,(R Z4774 u32 32),Z932,Z932⟩,⟨Z1768,Z5741,Z1768,Z1768⟩,⟨Z2670,(R Z6976 u104 104),Z2670,Z2670⟩⟩,⟨⟨(R Z270 u22 22),Z3680,(R Z270 u22 22),(R Z270 u22 22)⟩,⟨Z1131,(R Z5017 u32 32),Z1131,Z1131⟩,⟨Z1979,Z6178,Z1979,Z1979⟩,⟨(R u87 Z2833 87),Z7276,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨(R Z404 u104 104),Z3884,(R Z404 u104 104),(R Z404 u104 104)⟩,⟨Z1299,(R (R Z5212 u22 22) u32 32),Z1299,Z1299⟩,⟨(R u107 Z2233 107),Z6526,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨Z2997,(R Z7378 u16 16),Z2997,Z2997⟩⟩,⟨⟨(R u45 Z622 45),(R Z4344 u22 22),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u30 Z1467 30),(R Z5457 u22 22),(R u30 Z1467 30),(R u30 Z1467 30)⟩,⟨(R u113 Z2511 113),Z6798,(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨(R Z3261 u111 111),(R Z7552 u104 104),(R Z3261 u111 111),(R Z3261 u111 111)⟩⟩⟩,⟨⟨⟨Z150,Z3506,(R Z7845 u64 64),Z150⟩,⟨Z986,Z4834,Z986,Z986⟩,⟨(R u107 Z1818 107),(R Z5775 u32 32),(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2720 113),(R Z7053 u16 16),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3735,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨(R u87 Z1180 87),(R Z5077 u78 78),(R u87 Z1180 87),(R u87 Z1180 87)⟩,⟨Z2018,(R Z6262 u16 16),Z2018,Z2018⟩,⟨(R Z2866 u64 64),(R Z7295 u16 16),(R Z2866 u64 64),(R Z2866 u64 64)⟩⟩,⟨⟨Z475,Z4076,Z475,Z475⟩,⟨(R u92 Z1335 92),(R Z5275 u32 32),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 Z2311 45),(R Z6666 u104 104),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7398,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨(R Z747 u16 16),(R Z4516 u32 32),(R Z747 u16 16),(R Z747 u16 16)⟩,⟨(R u30 Z1525 30),(R Z5497 u22 22),(R u30 Z1525 30),(R u30 Z1525 30)⟩,⟨(R u49 Z2528 49),Z6856,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3305,(R Z7617 u64 64),Z3305,Z3305⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p34072 ok34072)
