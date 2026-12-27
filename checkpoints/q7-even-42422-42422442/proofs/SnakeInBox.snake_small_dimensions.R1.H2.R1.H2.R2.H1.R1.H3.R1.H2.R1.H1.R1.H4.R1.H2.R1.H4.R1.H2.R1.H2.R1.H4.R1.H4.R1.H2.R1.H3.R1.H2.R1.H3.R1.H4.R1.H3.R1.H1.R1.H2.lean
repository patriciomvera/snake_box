import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1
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
private def s19455 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 8264979093723850162192) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 57727649128485) (lf 1080976068271767604) (lf 57727649128485) (lf 57727649128485)) (node (lf 8560262142083443753096) (lf 6494001601647080685604) (lf 8560262142083443753096) (lf 8560262142083443753096)) (lf 3293453)) (node (node (lf 7379454317793297612932) (lf 8855337958876459368472) (lf 7379454317793297612932) (lf 7379454317793297612932)) (node (lf 26941189349415) (lf 8855365009061525962828) (lf 26941189349415) (lf 26941189349415)) (node (lf 132505178546321) (lf 8560118010396182773810) (lf 132505178546321) (lf 132505178546321)) (lf 3359055)) (node (node (lf 10035389090457605750796) (lf 8855211866882985787432) (lf 10035389090457605750796) (lf 10035389090457605750796)) (node (lf 64325255864357) (lf 6936615359831718608908) (lf 64325255864357) (lf 64325255864357)) (lf 6510321741) (lf 878294296917508126)) (node (node (lf 7969822186296669536392) (lf 7822284272944942678060) (lf 7969822186296669536392) (lf 7969822186296669536392)) (node (lf 1581245) (lf 6567779561946705330196) (lf 1581245) (lf 1581245)) (lf 1974501) (lf 927853686511222860))) (node (node (node (lf 2483134469) (lf 7822347307946563190800) (lf 2483134469) (lf 2483134469)) (node (lf 128104984289445) (lf 8855337975369133785142) (lf 128104984289445) (lf 128104984289445)) (node (lf 14027432133) (lf 7674647265562168016932) (lf 14027432133) (lf 14027432133)) (lf 3522847)) (node (node (lf 24740152582149) (lf 774706000816341022) (lf 24740152582149) (lf 24740152582149)) (node (lf 62126769446959) (lf 14161510460) (lf 62126769446959) (lf 62126769446959)) (lf 102762974726248130400632852) (lf 3375457)) (node (node (lf 936845489248256136) (lf 8855256902879259574312) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 12416639127) (lf 6272631652368769122316) (lf 12416639127) (lf 12416639127)) (lf 106994141370981130044981282) (lf 107213658423336)) (node (node (lf 10335977612) (lf 8855392013067104190508) (lf 10335977612) (lf 10335977612)) (node (lf 12953559217) (lf 9002839851673342902292) (lf 12953559217) (lf 12953559217)) (lf 1657386792259289136) (lf 6715299469142098378768))) (node (node (node (lf 2617368583) (lf 8264898033328603856920) (lf 2617368583) (lf 2617368583)) (node (lf 90068884478223274941366282) (lf 7822338323837052616762) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 936862535504150670) (lf 6789203551122010554406) (lf 936862535504150670) (lf 936862535504150670)) (lf 3506479)) (node (node (lf 25840603766799) (lf 918821190502875166) (lf 25840603766799) (lf 25840603766799)) (node (lf 106114751733905) (lf 1044951124644003900) (lf 106114751733905) (lf 106114751733905)) (lf 1777815) (lf 3309941)) (node (node (lf 10268876933) (lf 864785690750468140) (lf 10268876933) (lf 10268876933)) (node (lf 106115288604825) (lf 7231970430594467725324) (lf 106115288604825) (lf 106115288604825)) (lf 15638241477) (lf 112163272884270)) (node (node (lf 1351717) (lf 1080966172666970158) (lf 1351717) (lf 1351717)) (node (lf 8412670172896167502018) (lf 97867675353126) (lf 8412670172896167502018) (lf 8412670172896167502018)) (lf 16443662549) (lf 6346436645261274316816))) (node (node (node (lf 84122371432583) (lf 1008889885857529880) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538393350157) (lf 8855355995265201438784) (lf 33538393350157) (lf 33538393350157)) (node (lf 53331750395921) (lf 7231970447087142141994) (lf 53331750395921) (lf 53331750395921)) (lf 3375425)) (node (node (lf 927828394321764490) (lf 7822338308443889827870) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 133053390676114) (lf 6494001586253917896712) (lf 133053390676114) (lf 133053390676114)) (lf 15101272265) (lf 878307490117713936)) (node (node (lf 1253401) (lf 6863008545114027376684) (lf 1253401) (lf 1253401)) (node (lf 12550824107) (lf 6936768483318561112078) (lf 12550824107) (lf 12550824107)) (lf 1908841) (lf 918841538850160698)) (node (node (lf 127005875314855) (lf 864793387331960884) (lf 127005875314855) (lf 127005875314855)) (node (lf 44535120437257) (lf 114361021104176) (lf 44535120437257) (lf 44535120437257)) (lf 2007229) (lf 1080943082922688528)))) (node (node (node (node (lf 1597573) (lf 7600923328666862616592) (lf 1597573) (lf 1597573)) (node (lf 57727649128457) (lf 1008922871206674484) (lf 57727649128457) (lf 57727649128457)) (node (lf 13893214411) (lf 6494019616045590200356) (lf 13893214411) (lf 13893214411)) (lf 3391763)) (node (node (lf 2885787659) (lf 8855355973274968883224) (lf 2885787659) (lf 2885787659)) (node (lf 11142049619144025096206) (lf 8855392031758801862734) (lf 11142049619144025096206) (lf 11142049619144025096206)) (node (lf 8855446076609906933904) (lf 9002857882564526833714) (lf 8855446076609906933904) (lf 8855446076609906933904)) (lf 3490127)) (node (node (lf 114908697059469) (lf 864783491727212584) (lf 114908697059469) (lf 114908697059469)) (node (lf 64325524299797) (lf 6789068428839538032652) (lf 64325524299797) (lf 64325524299797)) (lf 778271) (lf 878301993499017246)) (node (node (lf 3959676955) (lf 7600959372857044434988) (lf 3959676955) (lf 3959676955)) (node (lf 1581239) (lf 6494001592850987663380) (lf 1581239) (lf 1581239)) (lf 1876173) (lf 1008919579315667022))) (node (node (node (lf 4630814725) (lf 8855391997673941401616) (lf 4630814725) (lf 4630814725)) (node (lf 101716705222793) (lf 8265069186607118663734) (lf 101716705222793) (lf 101716705222793)) (node (lf 1695823) (lf 7231970443788607258660) (lf 1695823) (lf 1695823)) (lf 3260709)) (node (node (lf 81000834017446539126980612) (lf 7379472335485979164702) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 62126769446957) (lf 950356289538883622) (lf 62126769446957) (lf 62126769446957)) (lf 972894631594852500) (lf 3490145)) (node (node (lf 82814444134824463330082835) (lf 7822257249148155150376) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 35737953558581) (lf 9002749775282748817420) (lf 35737953558581) (lf 35737953558581)) (lf 1990887) (lf 107213926858796)) (node (node (lf 12617678988) (lf 113254932578350) (lf 12617678988) (lf 12617678988)) (node (lf 1614019) (lf 9002857866071852417044) (lf 1614019) (lf 1614019)) (lf 16174948529) (lf 7822104113566684741648))) (node (node (node (lf 13355786375) (lf 6715389545532692463640) (lf 13355786375) (lf 13355786375)) (node (lf 11544125578) (lf 8265069188806141919290) (lf 11544125578) (lf 11544125578)) (node (lf 62127843434573) (lf 7674692302657953431590) (lf 62127843434573) (lf 62127843434573)) (lf 3375413)) (node (node (lf 43432789794823) (lf 6863008537417445982238) (lf 43432789794823) (lf 43432789794823)) (node (lf 1080969475564863656) (lf 6936615357632695353352) (lf 1080969475564863656) (lf 1080969475564863656)) (lf 118761350283414) (lf 3219847)) (node (node (lf 1237015) (lf 954857684640055340) (lf 1237015) (lf 1237015)) (node (lf 864792845495894168) (lf 90169483231246) (lf 864792845495894168) (lf 864792845495894168)) (lf 1876133) (lf 113262784528436)) (node (node (lf 88255274414891845003001860) (lf 1080973869248479278) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 8412670172895966150788) (lf 96768432144426) (lf 8412670172895966150788) (lf 8412670172895966150788)) (lf 16443547861) (lf 7527028265980833103888))) (node (node (node (lf 84122371432581) (lf 1080947480969248792) (lf 84122371432581) (lf 84122371432581)) (node (lf 11879686315) (lf 8265096213702441074752) (lf 11879686315) (lf 11879686315)) (node (lf 62127843385361) (lf 6789203556619568693296) (lf 62127843385361) (lf 62127843385361)) (lf 3506497)) (node (node (lf 9346855575561) (lf 8855364983772758523934) (lf 9346855575561) (lf 9346855575561)) (node (lf 31339638579221) (lf 6936741458422261956616) (lf 31339638579221) (lf 31339638579221)) (lf 14564270233) (lf 954870333050617872)) (node (node (lf 10330573011789929414664) (lf 7600878308063751618604) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 35738222026805) (lf 8560136005003482988558) (lf 35738222026805) (lf 35738222026805)) (lf 16175145191) (lf 1080971125435793466)) (node (node (lf 1035927981128999046) (lf 1080966172666970164) (lf 1035927981128999046) (lf 1035927981128999046)) (node (lf 99135754527527676485861384) (lf 103366038880306) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (lf 25770721344) (lf 900799095143563280)))) (node (node (node (node (lf 1204363) (lf 7527172381168909221904) (lf 1204363) (lf 1204363)) (node (lf 128104447402149) (lf 7600896327959819272246) (lf 128104447402149) (lf 128104447402149)) (node (lf 1679437) (lf 6567833613938326896676) (lf 1679437) (lf 1679437)) (lf 3408153)) (node (node (lf 11476770955) (lf 8855392002071987912728) (lf 11476770955) (lf 11476770955)) (node (lf 1450033) (lf 950362884998135822) (lf 1450033) (lf 1450033)) (node (lf 1745107) (lf 8560226100085774745656) (lf 1745107) (lf 1745107)) (lf 3391829)) (node (node (lf 97316510998665) (lf 837761893560385576) (lf 97316510998665) (lf 97316510998665)) (node (lf 31339772796967) (lf 96766418878476) (lf 31339772796967) (lf 31339772796967)) (lf 12986944728738600517712) (lf 918841536971112478)) (node (node (lf 1532059) (lf 7600977387255553949740) (lf 1532059) (lf 1532059)) (node (lf 1499295) (lf 6567833605142233874452) (lf 1499295) (lf 1499295)) (lf 1974503) (lf 1080987063388209187))) (node (node (node (lf 13221568645) (lf 711652307095502872) (lf 13221568645) (lf 13221568645)) (node (lf 8560118009301034123428) (lf 8855446061760190873654) (lf 8560118009301034123428) (lf 8560118009301034123428)) (node (lf 12322848423588720590862) (lf 8560226089090658467876) (lf 12322848423588720590862) (lf 12322848423588720590862)) (lf 3211559)) (node (node (lf 9731940485) (lf 8264916051025648255006) (lf 9731940485) (lf 9731940485)) (node (lf 62125695639569) (lf 950357389721616432) (lf 62125695639569) (lf 62125695639569)) (lf 974937) (lf 3309923)) (node (node (lf 12013756563) (lf 8855337967672552390696) (lf 12013756563) (lf 12013756563)) (node (lf 31339772715033) (lf 6936741460621285212172) (lf 31339772715033) (lf 31339772715033)) (lf 1876069) (lf 864785690951942188)) (node (node (lf 1288081172555055118) (lf 1008906378532012078) (lf 1288081172555055118) (lf 1288081172555055118)) (node (lf 46734412161093) (lf 97867541135396) (lf 46734412161093) (lf 46734412161093)) (lf 16443662515) (lf 6346391609265000529936))) (node (node (node (lf 11208417415) (lf 7527046284777389129752) (lf 11208417415) (lf 11208417415)) (node (lf 26941055131685) (lf 8855446063959214129210) (lf 26941055131685) (lf 26941055131685)) (node (lf 44535523123217) (lf 6936768498711723900970) (lf 44535523123217) (lf 44535523123217)) (lf 3424567)) (node (node (lf 87420906365063) (lf 7527109338470707314718) (lf 87420906365063) (lf 87420906365063)) (node (lf 8855301943827363070096) (lf 101164197019656) (lf 8855301943827363070096) (lf 8855301943827363070096)) (lf 5973385241) (lf 3244417)) (node (node (lf 10268893331) (lf 837764092583641132) (lf 10268893331) (lf 10268893331)) (node (lf 67624059232307) (lf 97866064740366) (lf 67624059232307) (lf 67624059232307)) (lf 1892455) (lf 878307492667850806)) (node (node (lf 1026915284316102788) (lf 1008919572671741998) (lf 1026915284316102788) (lf 1026915284316102788)) (node (lf 13893181639) (lf 107763548586026) (lf 13893181639) (lf 13893181639)) (lf 16443449529) (lf 7084324422609508073488))) (node (node (node (lf 110511187370117) (lf 7527109335172172431384) (lf 110511187370117) (lf 110511187370117)) (node (lf 11611234445) (lf 7822338331533634011208) (lf 11611234445) (lf 11611234445)) (node (lf 114912858316945) (lf 9002839867066505691184) (lf 114912858316945) (lf 114912858316945)) (lf 3195205)) (node (node (lf 44531361898505) (lf 774711498374479912) (lf 44531361898505) (lf 44531361898505)) (node (lf 64325524299827) (lf 6789203534629336137736) (lf 64325524299827) (lf 64325524299827)) (lf 1007691) (lf 878296495538143256)) (node (node (lf 10330573028832560971784) (lf 7084387488397454164012) (lf 10330573028832560971784) (lf 10330573028832560971784)) (node (lf 1423172670715281452) (lf 96766955749396) (lf 1423172670715281452) (lf 1423172670715281452)) (lf 16175145189) (lf 954870336271843392)) (node (node (lf 31338833174565) (lf 954868679756480564) (lf 31338833174565) (lf 31338833174565)) (node (lf 128106595147913) (lf 114361557975096) (lf 128106595147913) (lf 128106595147913)) (lf 3252619) (lf 1008885487811067920)))) (node (node (node (node (lf 872488965) (lf 7600977371862391160848) (lf 872488965) (lf 872488965)) (node (lf 101716168335497) (lf 7600923349557583544374) (lf 101716168335497) (lf 101716168335497)) (node (lf 12249052440094493458444) (lf 8560081973902582349860) (lf 12249052440094493458444) (lf 12249052440094493458444)) (lf 3408159)) (node (node (lf 13624270987) (lf 6862945487022662680606) (lf 13624270987) (lf 13624270987)) (node (lf 35737416622121) (lf 14161313828) (lf 35737416622121) (lf 35737416622121)) (lf 1744981) (lf 3539285)) (node (node (lf 792713258540826760) (lf 954855485616848936) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 11437512781245968695334) (lf 107761535320076) (lf 11437512781245968695334) (lf 11437512781245968695334)) (lf 843877) (lf 1080971123556745246)) (node (node (lf 10403094669) (lf 7822347323339725979692) (lf 10403094669) (lf 10403094669)) (node (lf 4362575921) (lf 6789203541226405904404) (lf 4362575921) (lf 4362575921)) (lf 1974385) (lf 6198790635077291409424))) (node (node (node (lf 11074183301) (lf 6346436649659320827928) (lf 11074183301) (lf 11074183301)) (node (lf 8560118009301034107016) (lf 8855301948771138011194) (lf 8560118009301034107016) (lf 8560118009301034107016)) (node (lf 14027448519) (lf 6936768496512700645414) (lf 14027448519) (lf 14027448519)) (lf 3457325)) (node (node (lf 13758472325) (lf 1008893184392413214) (lf 13758472325) (lf 13758472325)) (node (lf 106114751766697) (lf 1044951123838697520) (lf 106114751766697) (lf 106114751766697)) (lf 974871) (lf 3285391)) (node (node (lf 46732801155093) (lf 8855392010868080934952) (lf 46732801155093) (lf 46732801155093)) (node (lf 35737953443865) (lf 9002803818478277361676) (lf 35737953443865) (lf 35737953443865)) (lf 7852564517) (lf 1008913530458210348)) (node (node (lf 87421510402190) (lf 918836583665713198) (lf 87421510402190) (lf 87421510402190)) (node (lf 117111747322053) (lf 114360215797796) (lf 117111747322053) (lf 117111747322053)) (lf 64328208916533) (lf 7084261372214724771856))) (node (node (node (lf 40133852274697) (lf 8855211858086892765208) (lf 40133852274697) (lf 40133852274697)) (node (lf 24741897609229) (lf 8265042170506912530496) (lf 24741897609229) (lf 24741897609229)) (node (lf 53331750395977) (lf 6936777505910978658346) (lf 53331750395977) (lf 53331750395977)) (lf 3473723)) (node (node (lf 113810124955783) (lf 7527172388865490616350) (lf 113810124955783) (lf 113810124955783)) (node (lf 133603213598867) (lf 6493992579054663139336) (lf 133603213598867) (lf 133603213598867)) (lf 15101272277) (lf 107212047761424)) (node (node (lf 10671546515) (lf 927836086473228332) (lf 10671546515) (lf 10671546515)) (node (lf 12685107379) (lf 134149948997646) (lf 12685107379) (lf 12685107379)) (lf 15638257831) (lf 1008913531129298998)) (node (node (lf 30239724216359) (lf 1080987063388209198) (lf 30239724216359) (lf 30239724216359)) (node (lf 8486430125394151096454) (lf 97868346441776) (lf 8486430125394151096454) (lf 8486430125394151096454)) (lf 16376332472) (lf 819734300642885648))) (node (node (node (lf 110512261243017) (lf 7379562404179991855128) (lf 110512261243017) (lf 110512261243017)) (node (lf 11879686285) (lf 8855365006862502707272) (lf 11879686285) (lf 11879686285)) (node (lf 132505178595473) (lf 7674728336952530599984) (lf 132505178595473) (lf 132505178595473)) (lf 3539273)) (node (node (lf 44533509398541) (lf 7379472340983537303592) (lf 44533509398541) (lf 44533509398541)) (node (lf 33538930286629) (lf 7674692286165279014920) (lf 33538930286629) (lf 33538930286629)) (lf 1728667) (lf 927848735823216664)) (node (node (lf 119309428007061) (lf 8855274919476792344620) (lf 119309428007061) (lf 119309428007061)) (node (lf 12685107373) (lf 114359142055956) (lf 12685107373) (lf 12685107373)) (lf 16175145129) (lf 927851487487967304)) (node (node (lf 57727649128487) (lf 954873077803057204) (lf 57727649128487) (lf 57727649128487)) (node (lf 7969930299079227113608) (lf 127555966140476) (lf 7969930299079227113608) (lf 7969930299079227113608)) (lf 3547567) (lf 8264961079325340647440))))) (node (node (node (node (node (lf 1106053) (lf 8855274904083629555728) (lf 1106053) (lf 1106053)) (node (lf 57727112224777) (lf 954876376337989684) (lf 57727112224777) (lf 57727112224777)) (node (lf 1663051) (lf 6936723459416915230756) (lf 1663051) (lf 1663051)) (lf 3375377)) (node (node (lf 7379454317793767399558) (lf 7600977376260437671960) (lf 7379454317793767399558) (lf 7379454317793767399558)) (node (lf 26941189349391) (lf 8265096220299510841420) (lf 26941189349391) (lf 26941189349391)) (node (lf 8855446076609906966728) (lf 9002839868166017318962) (lf 8855446076609906966728) (lf 8855446076609906966728)) (lf 3408207)) (node (node (lf 10035389090457605750792) (lf 92362466770984) (lf 10035389090457605750792) (lf 10035389090457605750792)) (node (lf 64325255864341) (lf 81373255860236) (lf 64325255864341) (lf 64325255864341)) (lf 6241820749) (lf 878296495940796446)) (node (node (lf 972878684850667656) (lf 8265006130714777223212) (lf 972878684850667656) (lf 972878684850667656)) (node (lf 1548461) (lf 6789140490831622602772) (lf 1548461) (lf 1548461)) (lf 16175112365) (lf 954875284275494988))) (node (node (node (lf 4630618117) (lf 8265069165716397735952) (lf 4630618117) (lf 4630618117)) (node (lf 101716168319113) (lf 7822338321638029361206) (lf 101716168319113) (lf 101716168319113)) (node (lf 14027432077) (lf 9002812838871671652388) (lf 14027432077) (lf 14027432077)) (lf 3178789)) (node (node (lf 42334217707533) (lf 6715389548831227346974) (lf 42334217707533) (lf 42334217707533)) (node (lf 62125695688721) (lf 950356289404665892) (lf 62125695688721) (lf 62125695688721)) (lf 102762974708232082422267924) (lf 3408225)) (node (node (lf 936845489248239752) (lf 7379535391378320605224) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 12282388647) (lf 6493992581253686394892) (lf 12282388647) (lf 12282388647)) (lf 1892581) (lf 1008913530189774888)) (node (node (lf 12617728148) (lf 8855446056262632734764) (lf 12617728148) (lf 12617728148)) (node (lf 12953526449) (lf 7231970434992514236436) (lf 12953526449) (lf 12953526449)) (lf 1974505) (lf 6862873421732043227152))) (node (node (node (lf 9597689991) (lf 8855193843688383250456) (lf 9597689991) (lf 9597689991)) (node (lf 102815948431499) (lf 8265060181606887161914) (lf 102815948431499) (lf 102815948431499)) (node (lf 1712209) (lf 6936804525309719674918) (lf 1712209) (lf 1712209)) (lf 3522863)) (node (node (lf 43432789811215) (lf 927828389891833886) (lf 43432789811215) (lf 43432789811215)) (node (lf 132504104607913) (lf 76974940848136) (lf 132504104607913) (lf 132504104607913)) (lf 1728711) (lf 3252619)) (node (node (lf 14295441557) (lf 900814488306303020) (lf 14295441557) (lf 14295441557)) (node (lf 12953526441) (lf 7674692288364302270476) (lf 12953526441) (lf 12953526441)) (lf 15638241445) (lf 123158389325870)) (node (node (lf 29140078370853) (lf 954868679756480558) (lf 29140078370853) (lf 29140078370853)) (node (lf 7822338331541218279556) (lf 101166210285606) (lf 7822338331541218279556) (lf 7822338331541218279556)) (lf 2007269) (lf 756683905322778640))) (node (node (node (lf 92918464454791) (lf 1080947480969199640) (lf 92918464454791) (lf 92918464454791)) (node (lf 33538124849165) (lf 7822347334334842257472) (lf 33538124849165) (lf 33538124849165)) (node (lf 62127843418129) (lf 7674692304856976687146) (lf 62127843418129) (lf 62127843418129)) (lf 3408193)) (node (node (lf 927828394321764486) (lf 8265060166213724373022) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1089973376620322962) (lf 6936723444023752441864) (lf 1089973376620322962) (lf 1089973376620322962)) (lf 1843417) (lf 900827137522073616)) (node (node (lf 31337759301641) (lf 7084369473998944649260) (lf 31337759301641) (lf 31337759301641)) (node (lf 12550758555) (lf 6936804512115580141582) (lf 12550758555) (lf 12550758555)) (lf 62129453998121) (lf 927848738104918074)) (node (node (lf 100066833784966) (lf 927843783054671924) (lf 100066833784966) (lf 100066833784966)) (node (lf 57729259970569) (lf 127555160834096) (lf 57729259970569) (lf 57729259970569)) (lf 1999036) (lf 819734300642934800)))) (node (node (node (node (lf 1138823) (lf 7822284257551779889168) (lf 1138823) (lf 1138823)) (node (lf 57728185999369) (lf 1080980466318344244) (lf 57728185999369) (lf 57728185999369)) (node (lf 13758980235) (lf 6567806592340562624548) (lf 13758980235) (lf 13758980235)) (lf 3195157)) (node (node (lf 2885804043) (lf 8265069170114444247064) (lf 2885804043) (lf 2885804043)) (node (lf 1360113478899417126) (lf 8855446074954330406990) (lf 1360113478899417126) (lf 1360113478899417126)) (node (lf 8855446076609772716176) (lf 7674692312553558081592) (lf 8855446076609772716176) (lf 8855446076609772716176)) (lf 3539279)) (node (node (lf 97316511015049) (lf 1008898681950552104) (lf 97316511015049) (lf 97316511015049)) (node (lf 64324987297813) (lf 9002677717688710758412) (lf 64324987297813) (lf 64324987297813)) (lf 1843297) (lf 878304192522305566)) (node (node (lf 1302683) (lf 7822320301741961707564) (lf 1302683) (lf 1302683)) (node (lf 1581215) (lf 6567806583544469602324) (lf 1581215) (lf 1581215)) (lf 1876141) (lf 1080977173353726030))) (node (node (node (lf 9463472261) (lf 8855446040869469945872) (lf 9463472261) (lf 9463472261)) (node (lf 128105521225897) (lf 8855364996966898057270) (lf 128105521225897) (lf 128105521225897)) (node (lf 12322848423588720623686) (lf 7674692301558441803812) (lf 12322848423588720623686) (lf 12322848423588720623686)) (lf 3309861)) (node (node (lf 9731940491) (lf 7527046288075924013086) (lf 9731940491) (lf 9731940491)) (node (lf 62125695672337) (lf 950362886608748582) (lf 62125695672337) (lf 62125695672337)) (lf 1098997070630109332) (lf 3514795)) (node (node (lf 10403094675) (lf 8264979106917989695528) (lf 10403094675) (lf 10403094675)) (node (lf 31339772813353) (lf 6936723446222775697420) (lf 31339772813353) (lf 31339772813353)) (lf 1892547) (lf 878301994438541356)) (node (node (lf 1302559) (lf 116553870114862) (lf 1302559) (lf 1302559)) (node (lf 1630403) (lf 91270471270436) (lf 1630403) (lf 1630403)) (lf 16175145137) (lf 8264825971336519286800))) (node (node (node (lf 10134610055) (lf 6862963498122637312024) (lf 10134610055) (lf 10134610055)) (node (lf 102266125508746) (lf 8855364999165921312826) (lf 102266125508746) (lf 102266125508746)) (node (lf 44535523155985) (lf 8560136018197622521894) (lf 44535523155985) (lf 44535523155985)) (lf 3424565)) (node (node (lf 43433863667727) (lf 7822239229252087496734) (lf 43433863667727) (lf 43433863667727)) (node (lf 1080961228892078224) (lf 90169080578056) (lf 1080961228892078224) (lf 1080961228892078224)) (lf 1777753) (lf 3416479)) (node (node (lf 2080579607) (lf 1008900880973807660) (lf 2080579607) (lf 2080579607)) (node (lf 1531963) (lf 91268994875406) (lf 1531963) (lf 1531963)) (lf 16443547845) (lf 116561319460916)) (node (node (lf 95119098552453) (lf 954875276826345518) (lf 95119098552453) (lf 95119098552453)) (node (lf 1630279) (lf 97867943788586) (lf 1630279) (lf 1630279)) (lf 7986798647) (lf 8855193839290336739344))) (node (node (node (lf 92918464454789) (lf 8264961083723387158552) (lf 92918464454789) (lf 92918464454789)) (node (lf 11611234469) (lf 8855392024062220468288) (lf 11611234469) (lf 11611234469)) (node (lf 62128917192721) (lf 7674647272159237783600) (lf 62128917192721) (lf 62128917192721)) (lf 3522881)) (node (node (lf 26939175854093) (lf 8855392005370522796062) (lf 26939175854093) (lf 26939175854093)) (node (lf 64325255864371) (lf 6936768480020026228744) (lf 64325255864371) (lf 64325255864371)) (lf 1777817) (lf 1008913528579162128)) (node (node (lf 10330573028832560988180) (lf 7822239236948668891180) (lf 10330573028832560988180) (lf 10330573028832560988180)) (node (lf 35738222026797) (lf 7674728318260832927758) (lf 35738222026797) (lf 35738222026797)) (lf 15638257865) (lf 900827140743299136)) (node (node (lf 126456052375686) (lf 900825483422728244) (lf 126456052375686) (lf 126456052375686)) (node (lf 128106595147973) (lf 114361155321906) (lf 128106595147973) (lf 128106595147973)) (lf 25770590272) (lf 918813493921480720)))) (node (node (node (node (lf 1597579) (lf 7600959357463881646096) (lf 1597579) (lf 1597579)) (node (lf 101716705222823) (lf 8264979114614571089974) (lf 101716705222823) (lf 101716705222823)) (node (lf 44535388872717) (lf 6789194542823244169252) (lf 44535388872717) (lf 44535388872717)) (lf 3424537)) (node (node (lf 13624254603) (lf 8855446045267516456984) (lf 13624254603) (lf 13624254603)) (node (lf 35737416622125) (lf 950349691261059092) (lf 35737416622125) (lf 35737416622125)) (node (lf 1728707) (lf 7674728343549600366652) (lf 1728707) (lf 1728707)) (lf 3424597)) (node (node (lf 114908697043081) (lf 900812289283096616) (lf 114908697043081) (lf 114908697043081)) (node (lf 30239992635415) (lf 97865930522636) (lf 30239992635415) (lf 30239992635415)) (lf 15101264080) (lf 927848736225869854)) (node (node (lf 10671579283) (lf 7822338316140471222316) (lf 10671579283) (lf 10671579283)) (node (lf 105565600006302) (lf 6789194534027151147028) (lf 105565600006302) (lf 105565600006302)) (lf 1974479) (lf 1080987063388209219))) (node (node (node (lf 10000375941) (lf 6715326495137909162008) (lf 10000375941) (lf 10000375941)) (node (lf 8560081976655523119240) (lf 7527136375461634375738) (lf 8560081976655523119240) (lf 8560081976655523119240)) (node (lf 12322848423038629232654) (lf 6494019617145101828134) (lf 12322848423038629232654) (lf 12322848423038629232654)) (lf 3309863)) (node (node (lf 11611021453) (lf 8855211861385427648542) (lf 11611021453) (lf 11611021453)) (node (lf 62126769446929) (lf 950362887279837232) (lf 62126769446929) (lf 62126769446929)) (lf 729111) (lf 3211625)) (node (node (lf 7748434236364146507923) (lf 8265060171711282511912) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 35737953542185) (lf 9002776796880513089548) (lf 35737953542185) (lf 35737953542185)) (lf 7047258181) (lf 878307491996762156)) (node (node (lf 1288081172555022350) (lf 1080963973643681838) (lf 1288081172555022350) (lf 1288081172555022350)) (node (lf 55531042054213) (lf 101166076067876) (lf 55531042054213) (lf 55531042054213)) (lf 134156727763122) (lf 711647909048991760))) (node (node (node (lf 13356032135) (lf 7600833261072361553944) (lf 13356032135) (lf 13356032135)) (node (lf 33538393350187) (lf 7527172407557188288576) (lf 33538393350187) (lf 33538393350187)) (node (lf 62128917192783) (lf 7674638261661448142890) (lf 62128917192783) (lf 62128917192783)) (lf 3359035)) (node (node (lf 113809185431687) (lf 8264979101420431556638) (lf 113809185431687) (lf 113809185431687)) (node (lf 1466419) (lf 103363220307976) (lf 1466419) (lf 1466419)) (lf 6510288969) (lf 3277185)) (node (node (lf 10671562903) (lf 864785690750517292) (lf 10671562903) (lf 10671562903)) (node (lf 11584825526706189451290) (lf 101164599672846) (lf 11584825526706189451290) (lf 11584825526706189451290)) (lf 7047274535) (lf 900827140072210486)) (node (node (lf 125355601207428) (lf 1080977167783411758) (lf 125355601207428) (lf 125355601207428)) (node (lf 15503794375) (lf 114360618450986) (lf 15503794375) (lf 15503794375)) (lf 15638143161) (lf 7822194185559232315408))) (node (node (node (lf 92919001391241) (lf 7600896311467144855576) (lf 92919001391241) (lf 92919001391241)) (node (lf 103915728511141) (lf 8265060189303468556360) (lf 103915728511141) (lf 103915728511141)) (node (lf 123709085573321) (lf 7231970450385677025328) (lf 123709085573321) (lf 123709085573321)) (lf 3227973)) (node (node (lf 44533509398543) (lf 6715389554328785485864) (lf 44533509398543) (lf 44533509398543)) (node (lf 29140480991253) (lf 6936804508817045258248) (lf 29140480991253) (lf 29140480991253)) (lf 614427) (lf 107212584632344)) (node (node (lf 84122774184073) (lf 7600896322462261133356) (lf 84122774184073) (lf 84122774184073)) (node (lf 106115557187757) (lf 97866467393556) (lf 106115557187757) (lf 106115557187757)) (lf 15638241449) (lf 1008913531800387648)) (node (node (lf 22542605918217) (lf 1008911876090232884) (lf 22542605918217) (lf 22542605918217)) (node (lf 128107132035269) (lf 134152767569976) (lf 128107132035269) (lf 128107132035269)) (lf 3293443) (lf 1080943082922737680)))) (node (node (node (node (lf 1409359877) (lf 7822338300747308433424) (lf 1409359877) (lf 1409359877)) (node (lf 128104447402121) (lf 7822284278442500816950) (lf 128104447402121) (lf 128104447402121)) (node (lf 14027432139) (lf 9002803831672416895012) (lf 14027432139) (lf 14027432139)) (lf 3440927)) (node (node (lf 11476885643) (lf 7822176178857304195102) (lf 11476885643) (lf 11476885643)) (node (lf 26941189333009) (lf 14161362986) (lf 26941189333009) (lf 26941189333009)) (lf 64327135043605) (lf 3424599)) (node (node (lf 936828446616682632) (lf 1008898681950601256) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 11437512781245968695318) (lf 114358605185036) (lf 11437512781245968695318) (lf 11437512781245968695318)) (lf 876645) (lf 878296496611885096)) (node (node (lf 12684845205) (lf 8265069181109560524844) (lf 12684845205) (lf 12684845205)) (node (lf 4362543153) (lf 6936777493816350752788) (lf 4362543153) (lf 4362543153)) (lf 7584161873) (lf 6346364587667236257808))) (node (node (node (lf 13221666949) (lf 756688303369289752) (lf 13221666949) (lf 13221666949)) (node (lf 32438747504683) (lf 7600959380553625829434) (lf 32438747504683) (lf 32438747504683)) (node (lf 14027448463) (lf 7674638259462424887334) (lf 14027448463) (lf 14027448463)) (lf 3359023)) (node (node (lf 13758734477) (lf 819741997224329246) (lf 13758734477) (lf 13758734477)) (node (lf 97318390276241) (lf 1098994319367241776) (lf 97318390276241) (lf 97318390276241)) (lf 103367511432038938879508502) (lf 3457393)) (node (node (lf 10182981059645083369476) (lf 8855446054063609479208) (lf 10182981059645083369476) (lf 10182981059645083369476)) (node (lf 12953526455) (lf 6789203536828359393292) (lf 12953526455) (lf 12953526455)) (lf 6778560549) (lf 1080971124496269356)) (node (node (lf 303139) (lf 927843783054671918) (lf 303139) (lf 303139)) (node (lf 112713432342661) (lf 127554355527716) (lf 112713432342661) (lf 112713432342661)) (lf 1675403390463279156) (lf 7822131135164449013776))) (node (node (node (lf 40134926016521) (lf 83566373748760) (lf 40134926016521) (lf 40134926016521)) (node (lf 33538124898317) (lf 8855337980866691924032) (lf 33538124898317) (lf 33538124898317)) (node (lf 62127843418185) (lf 9002812842170206535722) (lf 62127843418185) (lf 62127843418185)) (lf 3522875)) (node (node (lf 711647915559436422) (lf 7600959365160463040542) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 102266796662930) (lf 6789140484234552836104) (lf 102266796662930) (lf 102266796662930)) (lf 14564368585) (lf 107212047810576)) (node (node (lf 10671546503) (lf 954857684640104492) (lf 10671546503) (lf 10671546503)) (node (lf 103916399648939) (lf 6936714440123032567822) (lf 103916399648939) (lf 103916399648939)) (lf 1892551) (lf 1080971125167358006)) (node (node (lf 30239724199943) (lf 864791188308672564) (lf 30239724199943) (lf 30239724199943)) (node (lf 1646665) (lf 101166881374256) (lf 1646665) (lf 1646665)) (lf 134155989614776) (lf 864770297587679248))) (node (node (node (lf 6198790635083801870468) (lf 7527136356769936703512) (lf 6198790635083801870468) (lf 6198790635083801870468)) (node (lf 103915460010125) (lf 8855446071655795523656) (lf 103915460010125) (lf 103915460010125)) (node (lf 123709085556937) (lf 9002947953457562779696) (lf 123709085556937) (lf 123709085556937)) (lf 3375437)) (node (node (lf 44533509398537) (lf 7600833269868454576168) (lf 44533509398537) (lf 44533509398537)) (node (lf 33538930286613) (lf 8560136001704948105224) (lf 33538930286613) (lf 33538930286613)) (lf 1663131) (lf 954870333587488792)) (node (node (lf 828746454143238280) (lf 7379562415175108132908) (lf 828746454143238280) (lf 828746454143238280)) (node (lf 1548475) (lf 134150351650836) (lf 1548475) (lf 1548475)) (lf 15638012073) (lf 954873085252239432)) (node (node (lf 57728185999399) (lf 1008916274136809524) (lf 57728185999399) (lf 57728185999399)) (node (lf 8560226109437932765320) (lf 134153036005436) (lf 8560226109437932765320) (lf 8560226109437932765320)) (lf 3178761) (lf 8855256889685120040976))))) (node (node (node (node (node (lf 1138821) (lf 7379562399781945344016) (lf 1138821) (lf 1138821)) (node (lf 31339370061833) (lf 1008919572671742004) (lf 31339370061833) (lf 31339370061833)) (node (lf 5302231115) (lf 7674593222366639472676) (lf 5302231115) (lf 5302231115)) (lf 3457297)) (node (node (lf 7379454317793767399556) (lf 7822338305145354944536) (lf 7379454317793767399556) (lf 7379454317793767399556)) (node (lf 26941189316623) (lf 8855392030659290234956) (lf 26941189316623) (lf 26941189316623)) (node (lf 8265082710607389065360) (lf 7674692309255023198258) (lf 8265082710607389065360) (lf 8265082710607389065360)) (lf 3440975)) (node (node (lf 79724190736521) (lf 819747494782418984) (lf 79724190736521) (lf 79724190736521)) (node (lf 33538661720085) (lf 6051198665889813790732) (lf 33538661720085) (lf 33538661720085)) (lf 794719) (lf 107212987285534)) (node (node (lf 972878684850651272) (lf 8855301941074556616748) (lf 972878684850651272) (lf 972878684850651272)) (node (lf 12953542839) (lf 6936714443421567451156) (lf 12953542839) (lf 12953542839)) (lf 1974477) (lf 1080976073842098252))) (node (node (node (lf 2483200005) (lf 8855364976076177129488) (lf 2483200005) (lf 2483200005)) (node (lf 128105521160357) (lf 8265060179407863906358) (lf 128105521160357) (lf 128105521160357)) (node (lf 13758931085) (lf 6936804524210208047140) (lf 13758931085) (lf 13758931085)) (lf 3195173)) (node (node (lf 9887652990688889487364) (lf 6862963501421172195358) (lf 9887652990688889487364) (lf 9887652990688889487364)) (node (lf 35737416605737) (lf 950357388916310052) (lf 35737416605737) (lf 35737416605737)) (lf 134704470204565) (lf 3440993)) (node (node (lf 1204243) (lf 7527109343968265453608) (lf 1204243) (lf 1204243)) (node (lf 828762948696850582) (lf 6567779557548658819084) (lf 828762948696850582) (lf 828762948696850582)) (lf 1990885) (lf 1080971124227833896)) (node (node (lf 12617728140) (lf 102258474123310) (lf 12617728140) (lf 12617728140)) (node (lf 106115490054320) (lf 7674692292762348781588) (lf 106115490054320) (lf 106115490054320)) (lf 1974481) (lf 7084234350616960499728))) (node (node (node (lf 10134560903) (lf 774702701878804504) (lf 10134560903) (lf 10134560903)) (node (lf 102266125508746) (lf 8855355991966666555450) (lf 102266125508746) (lf 102266125508746)) (node (lf 44535523156041) (lf 7674674288259443916838) (lf 44535523156041) (lf 44535523156041)) (lf 3178801)) (node (node (lf 43433863553039) (lf 1008893184392462366) (lf 43433863553039) (lf 43433863553039)) (node (lf 132503030800529) (lf 6936606350433440595976) (lf 132503030800529) (lf 132503030800529)) (lf 1728663) (lf 3449251)) (node (node (lf 14295408773) (lf 918828887084220460) (lf 14295408773) (lf 14295408773)) (node (lf 12953526425) (lf 8560136003903971360780) (lf 12953526425) (lf 12953526425)) (lf 2007269) (lf 131954482479150)) (node (node (lf 88255274414894044227608610) (lf 1080969471201902638) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412634141899923931268) (lf 103365233573926) (lf 8412634141899923931268) (lf 8412634141899923931268)) (lf 2007253) (lf 756683905725431824))) (node (node (node (lf 92919001325703) (lf 864774695634239512) (lf 92919001325703) (lf 92919001325703)) (node (lf 11068316686594672508964) (lf 8265069192104676802624) (lf 11068316686594672508964) (lf 11068316686594672508964)) (node (lf 62128917192777) (lf 8560136020396645777450) (lf 62128917192777) (lf 62128917192777)) (lf 3440961)) (node (node (lf 927828394254614662) (lf 8855355976573503766558) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 33538930286643) (lf 7674593206973476683784) (lf 33538930286643) (lf 33538930286643)) (lf 15101272217) (lf 918841536031588368)) (node (node (lf 31337759285257) (lf 7379517379178834346028) (lf 31337759285257) (lf 31337759285257)) (node (lf 846779546229620890) (lf 7231970431693979353102) (lf 846779546229620890) (lf 846779546229620890)) (lf 13282160193960349040680) (lf 954870335869190202)) (node (node (lf 126456052383911) (lf 954865381221548084) (lf 126456052383911) (lf 126456052383911)) (node (lf 99135164195684672269221896) (lf 134152230699056) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (lf 7584096321) (lf 837748699420852240)))) (node (node (node (node (lf 1204359) (lf 8265006115321614434320) (lf 1204359) (lf 1204359)) (node (lf 101716168335525) (lf 1080987063388209204) (lf 101716168335525) (lf 101716168335525)) (node (lf 13893197963) (lf 6936741473815424745508) (lf 13893197963) (lf 13893197963)) (lf 3293461)) (node (node (lf 9597722763) (lf 8855364980474223640600) (lf 9597722763) (lf 9597722763)) (node (lf 1360113478899417102) (lf 8855446078252865290324) (lf 1360113478899417102) (lf 1360113478899417102)) (node (lf 696403) (lf 8560136028093227171896) (lf 696403) (lf 696403)) (lf 3211601)) (node (node (lf 114908697059465) (lf 1080956277062221864) (lf 114908697059465) (lf 114908697059465)) (node (lf 93091568025198314593337364) (lf 90169349013516) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (lf 6510321745) (lf 878307491057238046)) (node (node (lf 1269907) (lf 8265042159511796252716) (lf 1269907) (lf 1269907)) (node (lf 1532087) (lf 6789167512429386874900) (lf 1532087) (lf 1532087)) (lf 1679533) (lf 1008922877850550356))) (node (node (node (lf 10000343173) (lf 6198817661073102192664) (lf 10000343173) (lf 10000343173)) (node (lf 128104984289417) (lf 8265096208204882935862) (lf 128104984289417) (lf 128104984289417)) (node (lf 100948774286038799349235726) (lf 8560136017098110894116) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (lf 3326245)) (node (node (lf 11610988683) (lf 7600833264370896437278) (lf 11610988683) (lf 11610988683)) (node (lf 35737416572945) (lf 950373881725190182) (lf 35737416572945) (lf 35737416572945)) (lf 1098995421161226388) (lf 3539297)) (node (node (lf 12013707411) (lf 8855274917277769089064) (lf 12013707411) (lf 12013707411)) (node (lf 31339772813337) (lf 6494019602851450667020) (lf 31339772813337) (lf 31339772813337)) (lf 1990851) (lf 878304193461829676)) (node (node (lf 10551960965571011592206) (lf 123151745187886) (lf 10551960965571011592206) (lf 10551960965571011592206)) (node (lf 1663171) (lf 93469494558756) (lf 1663171) (lf 1663171)) (lf 1990771) (lf 8855121781696298680336))) (node (node (node (lf 11208351879) (lf 7084324427007554584600) (lf 11208351879) (lf 11208351879)) (node (lf 12483649674) (lf 8265096210403906191418) (lf 12483649674) (lf 12483649674)) (node (lf 53331750412361) (lf 8560226090190170095654) (lf 53331750412361) (lf 53331750412361)) (lf 3506485)) (node (node (lf 87420906365067) (lf 8264961087021922041886) (lf 87420906365067) (lf 87420906365067)) (node (lf 1080969475564863632) (lf 93467615510536) (lf 1080969475564863632) (lf 1080969475564863632)) (lf 6510288981) (lf 3383707)) (node (node (lf 3691192343) (lf 1080958476085477420) (lf 3691192343) (lf 3691192343)) (node (lf 33539064487979) (lf 93468018163726) (lf 33539064487979) (lf 33539064487979)) (lf 16443547813) (lf 123158389325876)) (node (node (lf 94569275629700) (lf 1008918473160097838) (lf 94569275629700) (lf 94569275629700)) (node (lf 5302198343) (lf 101166478721066) (lf 5302198343) (lf 5302198343)) (lf 16443580633) (lf 774698304234946576))) (node (node (node (lf 110510650499205) (lf 8855256894083166552088) (lf 110510650499205) (lf 110510650499205)) (node (lf 103915460059277) (lf 8855446067257749012544) (lf 103915460059277) (lf 103915460059277)) (node (lf 101553901350691461298487368) (lf 9002812845468741419056) (lf 101553901350691461298487368) (lf 101553901350691461298487368)) (lf 3547567)) (node (node (lf 44531361898509) (lf 8855446048566051340318) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538661834789) (lf 7674638242969750470664) (lf 33538661834789) (lf 33538661834789)) (lf 761931) (lf 1080971122617221136)) (node (node (lf 84628054252196339615170568) (lf 8264961094718503436332) (lf 84628054252196339615170568) (lf 84628054252196339615170568)) (node (lf 33539064504365) (lf 90169885884436) (lf 33539064504365) (lf 33539064504365)) (lf 15638257833) (lf 918841539252813888)) (node (node (lf 1384489) (lf 918839882200645684) (lf 1384489) (lf 1384489)) (node (lf 110514274869385) (lf 134152364916786) (lf 110514274869385) (lf 110514274869385)) (lf 3162371) (lf 927820693310439440)))) (node (node (node (node (lf 1597587) (lf 7822320286348798918672) (lf 1597587) (lf 1597587)) (node (lf 97318121824393) (lf 8855274924974350483510) (lf 97318121824393) (lf 97318121824393)) (node (lf 12249052440094493458500) (lf 6936768495413189017636) (lf 12249052440094493458500) (lf 12249052440094493458500)) (lf 3522841)) (node (node (lf 10403045515) (lf 6346436652957855711262) (lf 10403045515) (lf 10403045515)) (node (lf 26941189365777) (lf 950357387842568212) (lf 26941189365777) (lf 26941189365777)) (node (lf 1990867) (lf 8560172059089269456956) (lf 1990867) (lf 1990867)) (lf 3473749)) (node (node (lf 114910844559501) (lf 918826688061014056) (lf 114910844559501) (lf 114910844559501)) (node (lf 65424633258023) (lf 101164465455116) (lf 65424633258023) (lf 65424633258023)) (lf 1843416) (lf 954870333990141982)) (node (node (lf 10671579275) (lf 8265060173910305767468) (lf 10671579275) (lf 10671579275)) (node (lf 1581121) (lf 7674638249566820237332) (lf 1581121) (lf 1581121)) (lf 1892559) (lf 1080987068958376032))) (node (node (node (lf 11074117765) (lf 6862900447727854010392) (lf 11074117765) (lf 11074117765)) (node (lf 8560118005452542083208) (lf 7600923351756606799930) (lf 8560118005452542083208) (lf 8560118005452542083208)) (node (lf 14027448523) (lf 6936741474914936373286) (lf 14027448523) (lf 14027448523)) (lf 3162411)) (node (node (lf 13758505101) (lf 86864908632094) (lf 13758505101) (lf 13758505101)) (node (lf 91882494582086001678942224) (lf 950367285326413872) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (lf 974919) (lf 3342697)) (node (node (lf 1220629) (lf 8855355982071061905448) (lf 1220629) (lf 1220629)) (node (lf 35737953542169) (lf 6567833600744187363340) (lf 35737953542169) (lf 35737953542169)) (lf 7047258149) (lf 927848737165393964)) (node (node (lf 10671579279) (lf 864793387331960878) (lf 10671579279) (lf 10671579279)) (node (lf 46734143692805) (lf 103365099356196) (lf 46734143692805) (lf 46734143692805)) (lf 2007157) (lf 6715326490739862650896))) (node (node (node (lf 1122313) (lf 7822194189957278826520) (lf 1122313) (lf 1122313)) (node (lf 26941055131661) (lf 7600959383852160712768) (lf 26941055131661) (lf 26941055131661)) (node (lf 53331750412305) (lf 9002803834970951778346) (lf 53331750412305) (lf 53331750412305)) (lf 3391803)) (node (node (lf 113810124972175) (lf 8855274911780210950174) (lf 113810124972175) (lf 113810124972175)) (node (lf 32439284441139) (lf 114358336749576) (lf 32439284441139) (lf 32439284441139)) (lf 6510288921) (lf 878285499884830736)) (node (node (lf 10268893319) (lf 900814488306352172) (lf 10268893319) (lf 10268893319)) (node (lf 11585104750433446281258) (lf 103363622961166) (lf 11585104750433446281258) (lf 11585104750433446281258)) (lf 1908967) (lf 927848737836482614)) (node (node (lf 125355869642884) (lf 1008922871206674478) (lf 125355869642884) (lf 125355869642884)) (node (lf 13490512007) (lf 127554758180906) (lf 13490512007) (lf 13490512007)) (lf 16376463576) (lf 8855211853688846254096))) (node (node (node (lf 110511187435657) (lf 8264979098121896673304) (lf 110511187435657) (lf 110511187435657)) (node (lf 11879686309) (lf 8855355999663247949896) (lf 11879686309) (lf 11879686309)) (node (lf 132505178595529) (lf 7674692308155511570480) (lf 132505178595529) (lf 132505178595529)) (lf 3260741)) (node (node (lf 26939175837705) (lf 6862963506918730334248) (lf 26939175837705) (lf 26939175837705)) (node (lf 64324987412517) (lf 7674674271766769500168) (lf 64324987412517) (lf 64324987412517)) (lf 1007643) (lf 878301993096364056)) (node (node (lf 101715094462601) (lf 7822257251347178405932) (lf 101715094462601) (lf 101715094462601)) (node (lf 12953559227) (lf 101165002326036) (lf 12953559227) (lf 12953559227)) (lf 128108474212521) (lf 1080971125838446656)) (node (node (lf 57727112241189) (lf 1080969471201902644) (lf 57727112241189) (lf 57727112241189)) (node (lf 128107668906181) (lf 107764756545596) (lf 128107668906181) (lf 128107668906181)) (lf 3318163) (lf 7084369458605781860368)))) (node (node (node (node (lf 2483101701) (lf 8265060158517142978576) (lf 2483101701) (lf 2483101701)) (node (lf 101716705222821) (lf 8265006136212335362102) (lf 101716705222821) (lf 101716705222821)) (node (lf 13758980293) (lf 6789203550022498926628) (lf 13758980293) (lf 13758980293)) (lf 3473695)) (node (node (lf 13624500363) (lf 8264898036627138740254) (lf 13624500363) (lf 13624500363)) (node (lf 62125695688745) (lf 14161412144) (lf 62125695688745) (lf 62125695688745)) (lf 102762974726248130400632900) (lf 3359067)) (node (node (lf 7674638247921714299016) (lf 1080956277062271016) (lf 7674638247921714299016) (lf 7674638247921714299016)) (node (lf 12416639155) (lf 127552744914956) (lf 12416639155) (lf 12416639155)) (lf 876647) (lf 92362466721827)) (node (node (lf 12684845197) (lf 8855364991469339918380) (lf 12684845197) (lf 12684845197)) (node (lf 1441187618913452080) (lf 7674647256766074994708) (lf 1441187618913452080) (lf 1441187618913452080)) (lf 7584161841) (lf 684626311284719632))) (node (node (node (lf 13221798021) (lf 756688303771942936) (lf 13221798021) (lf 13221798021)) (node (lf 32438747488267) (lf 8265042167208377647162) (lf 32438747488267) (lf 32438747488267)) (node (lf 13893197967) (lf 8560081975002093977638) (lf 13893197967) (lf 13893197967)) (lf 3408175)) (node (node (lf 7527046280383705464964) (lf 864777994169122846) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 106114751766673) (lf 950362887414054962) (lf 106114751766673) (lf 106114751766673)) (lf 1777875) (lf 3482023)) (node (node (lf 10268876947) (lf 94561490026540) (lf 10268876947) (lf 10268876947)) (node (lf 12416639145) (lf 9002812825677532119052) (lf 12416639145) (lf 12416639145)) (lf 1908965) (lf 107215269134382)) (node (node (lf 319523) (lf 954865381221548078) (lf 319523) (lf 319523)) (node (lf 125908377215173) (lf 134151425392676) (lf 125908377215173) (lf 125908377215173)) (lf 13724904574675183108148) (lf 8264852992934283558928))) (node (node (node (lf 40134926082057) (lf 837753097467314200) (lf 40134926082057) (lf 40134926082057)) (node (lf 33538393350181) (lf 7822338327135587500096) (lf 33538393350181) (lf 33538393350181)) (node (lf 44535388905489) (lf 6936804527508742930474) (lf 44535388905489) (lf 44535388905489)) (lf 3195197)) (node (node (lf 7600770206283894702214) (lf 8265042151815214858270) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 133053390700723) (lf 6936714436824497684488) (lf 133053390700723) (lf 133053390700723)) (lf 1777877) (lf 878301992559493136)) (node (node (lf 12282224791) (lf 1008900880973856812) (lf 12282224791) (lf 12282224791)) (node (lf 103916399648923) (lf 6936723447322287325198) (lf 103916399648923) (lf 103916399648923)) (lf 1892519) (lf 878307492936286266)) (node (node (lf 56628540203047) (lf 1008906378532012084) (lf 56628540203047) (lf 56628540203047)) (node (lf 40136939708425) (lf 103365904662576) (lf 40136939708425) (lf 40136939708425)) (lf 15571026104) (lf 954842291477266448))) (node (node (node (lf 7379382255801213173892) (lf 8855301930079440338968) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 11611185293) (lf 7822347340931912024140) (lf 11611185293) (lf 11611185293)) (node (lf 132505178579145) (lf 6936804531906789441586) (lf 132505178579145) (lf 132505178579145)) (lf 3391821)) (node (node (lf 10035244958226898321416) (lf 7822194198753371848744) (lf 10035244958226898321416) (lf 10035244958226898321416)) (node (lf 64325524332597) (lf 8560226073697495678984) (lf 64325524332597) (lf 64325524332597)) (lf 14094516378) (lf 1008913529116033048)) (node (node (lf 972861642219094152) (lf 7527136367765052981292) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 12953559213) (lf 6272631656766815633428) (lf 12953559213) (lf 12953559213)) (lf 8855486620552901755048) (lf 1008916280780783688)) (node (node (lf 57727112241161) (lf 1080973869248479284) (lf 57727112241161) (lf 57727112241161)) (node (lf 8560262138234951729288) (lf 114362363281476) (lf 8560262138234951729288) (lf 8560262138234951729288)) (lf 3211529) (lf 7084387473004291375120))))) (node (node (node (node (node (lf 1204357) (lf 7527136352371890192400) (lf 1204357) (lf 1204357)) (node (lf 57728186064937) (lf 1080977167783411764) (lf 57728186064937) (lf 57728186064937)) (node (lf 5302214667) (lf 8560036937906308562980) (lf 5302214667) (lf 5302214667)) (lf 3522833)) (node (node (lf 1006739467) (lf 8265060162915189489688) (lf 1006739467) (lf 1006739467)) (node (lf 25841409253391) (lf 8855446073854818779212) (lf 25841409253391) (lf 25841409253391)) (node (lf 8855446076609906966672) (lf 8560136024794692288562) (lf 8855446076609906966672) (lf 8855446076609906966672)) (lf 3457359)) (node (node (lf 97316511015053) (lf 837761893560336424) (lf 97316511015053) (lf 97316511015053)) (node (lf 64325524299813) (lf 6567707499954620760076) (lf 64325524299813) (lf 64325524299813)) (lf 778319) (lf 107212987334686)) (node (node (lf 1269787) (lf 7527172396562072010796) (lf 1269787) (lf 1269787)) (node (lf 1581243) (lf 7674584206371291693076) (lf 1581243) (lf 1581243)) (lf 1974445) (lf 954876383787122766))) (node (node (node (lf 4630683653) (lf 8265096187314162008080) (lf 4630683653) (lf 4630683653)) (node (lf 128104447385737) (lf 8855355989767643299894) (lf 128104447385737) (lf 128104447385737)) (node (lf 936861435992506508) (lf 9002839860469435924516) (lf 936861435992506508) (lf 936861435992506508)) (lf 3227941)) (node (node (lf 9887797105876965343236) (lf 7084324430306089467934) (lf 9887797105876965343236) (lf 9887797105876965343236)) (node (lf 35737416605713) (lf 950362886474530852) (lf 35737416605713) (lf 35737416605713)) (lf 1098997070630109380) (lf 3473761)) (node (node (lf 3422724115) (lf 7600896320263237877800) (lf 3422724115) (lf 3422724115)) (node (lf 1515577) (lf 6936714439023520940044) (lf 1515577) (lf 1515577)) (lf 1876163) (lf 107213926809644)) (node (node (lf 103364428988556) (lf 105557411659822) (lf 103364428988556) (lf 103364428988556)) (node (lf 565315) (lf 8560136008302017871892) (lf 565315) (lf 565315)) (lf 1974449) (lf 7526956208386795044880))) (node (node (node (lf 11208302727) (lf 774702702281457688) (lf 11208302727) (lf 11208302727)) (node (lf 12483657899) (lf 7822347331036307374138) (lf 12483657899) (lf 12483657899)) (node (lf 53331750412365) (lf 7231970444888118886438) (lf 53331750412365) (lf 53331750412365)) (lf 3211569)) (node (node (lf 43432789794827) (lf 1080950779504132126) (lf 43432789794827) (lf 43432789794827)) (node (lf 132504104607889) (lf 78074452492296) (lf 132504104607889) (lf 132504104607889)) (lf 1630359) (lf 3187075)) (node (node (lf 954846693886673028) (lf 927836086473179180) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 12416524441) (lf 81373390077966) (lf 12416524441) (lf 12416524441)) (lf 1876165) (lf 107215269134388)) (node (node (lf 88255274378863047984037892) (lf 1008916274136809518) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670170696942895236) (lf 134151559610406) (lf 8412670170696942895236) (lf 8412670170696942895236)) (lf 16443547861) (lf 6862945479326081286160))) (node (node (node (lf 110511187370119) (lf 1008889885857579032) (lf 110511187370119) (lf 110511187370119)) (node (lf 97318390292621) (lf 8855365002464456196160) (lf 97318390292621) (lf 97318390292621)) (node (lf 53331750363153) (lf 8560172049193664806954) (lf 53331750363153) (lf 53331750363153)) (lf 3473729)) (node (node (lf 1187857) (lf 8265069173412979130398) (lf 1187857) (lf 1187857)) (node (lf 31339638579237) (lf 8560036922513145774088) (lf 31339638579237) (lf 31339638579237)) (lf 1777865) (lf 927848735286345744)) (node (node (lf 10330428896601853558792) (lf 7527091331768779194412) (lf 10330428896601853558792) (lf 10330428896601853558792)) (node (lf 1548349) (lf 7674692289463813898254) (lf 1548349) (lf 1548349)) (lf 108807456308923179341512744) (lf 1008913531397734458)) (node (node (lf 126455112851590) (lf 1008908577555300404) (lf 126455112851590) (lf 126455112851590)) (node (lf 99135754527527676485877768) (lf 101167015591986) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (lf 25770721376) (lf 864770297587728400)))) (node (node (node (node (lf 1597575) (lf 8855301925681393827856) (lf 1597575) (lf 1597575)) (node (lf 92919941079177) (lf 7084387493895012302902) (lf 92919941079177) (lf 92919941079177)) (node (lf 927853687049044106) (lf 9002776810074652622884) (lf 927853687049044106) (lf 927853687049044106)) (lf 3375385)) (node (node (lf 10403029131) (lf 8265096191712208519192) (lf 10403029131) (lf 10403029131)) (node (lf 1360113478899384334) (lf 950362884863918092) (lf 1360113478899384334) (lf 1360113478899384334)) (node (lf 679955) (lf 9002857885863061717048) (lf 679955) (lf 679955)) (lf 3375445)) (node (node (lf 114910844559503) (lf 819747494782468136) (lf 114910844559503) (lf 114910844559503)) (node (lf 1499191) (lf 93467883945996) (lf 1499191) (lf 1499191)) (lf 6510288977) (lf 900827138461597726)) (node (node (lf 1269899) (lf 8855337969871575646252) (lf 1269899) (lf 1269899)) (node (lf 1532063) (lf 9002776801278559600660) (lf 1532063) (lf 1532063)) (lf 131956697825452) (lf 1080980471888609364))) (node (node (node (lf 11074084997) (lf 6346391613663047041048) (lf 11074084997) (lf 11074084997)) (node (lf 6789194545579406164104) (lf 8855392018564662329398) (lf 6789194545579406164104) (lf 6789194545579406164104)) (node (lf 12322848423588720623630) (lf 9002857874867945439268) (lf 12322848423588720623630) (lf 12322848423588720623630)) (lf 3162407)) (node (node (lf 13758472331) (lf 7822194193255813709854) (lf 13758472331) (lf 13758472331)) (node (lf 62126769446953) (lf 950356289807319082) (lf 62126769446953) (lf 62126769446953)) (lf 729159) (lf 3228003)) (node (node (lf 12013723795) (lf 8855301938875533361192) (lf 12013723795) (lf 12013723795)) (node (lf 35737953558553) (lf 6567806579146423091212) (lf 35737953558553) (lf 35737953558553)) (lf 133056343867586) (lf 864785690750451747)) (node (node (lf 1288081172555055126) (lf 131948911951918) (lf 1288081172555055126) (lf 1288081172555055126)) (node (lf 1613893) (lf 96768029491236) (lf 1613893) (lf 1613893)) (lf 7852679219) (lf 6198817656675055681552))) (node (node (node (lf 13355835527) (lf 7379472332187444281368) (lf 13355835527) (lf 13355835527)) (node (lf 1417261) (lf 8855392020763685584954) (lf 1417261) (lf 1417261)) (node (lf 62127843434569) (lf 6567833617236861780010) (lf 62127843434569) (lf 62127843434569)) (lf 3359031)) (node (node (lf 113809185431691) (lf 8855256897381701435422) (lf 113809185431691) (lf 113809185431691)) (node (lf 1080969475564830864) (lf 96766150443016) (lf 1080969475564830864) (lf 1080969475564830864)) (lf 5973385289) (lf 3211649)) (node (node (lf 3691241495) (lf 819749693805723692) (lf 3691241495) (lf 3691241495)) (node (lf 33539064487963) (lf 96766553096206) (lf 33539064487963) (lf 33539064487963)) (lf 15369543845) (lf 131954482479156)) (node (node (lf 125355869667493) (lf 1080976068271767598) (lf 125355869667493) (lf 125355869667493)) (node (lf 5302181895) (lf 103365502009386) (lf 5302181895) (lf 5302181895)) (lf 16443580601) (lf 6715389541134645952528))) (node (node (node (lf 92919001325701) (lf 7379535382582227583000) (lf 92919001325701) (lf 92919001325701)) (node (lf 12684992683) (lf 7600977402648716738632) (lf 12684992683) (lf 12684992683)) (node (lf 114912858317001) (lf 6936804530807277813808) (lf 114912858317001) (lf 114912858317001)) (lf 3178821)) (node (node (lf 26939175854089) (lf 774711497971826728) (lf 26939175854089) (lf 26939175854089)) (node (lf 33538661834773) (lf 8560081958509419560968) (lf 33538661834773) (lf 33538661834773)) (lf 761883) (lf 878288798956634136)) (node (node (lf 10330573028832560988168) (lf 8855256905078282829868) (lf 10330573028832560988168) (lf 10330573028832560988168)) (node (lf 35738221977645) (lf 93468420816916) (lf 35738221977645) (lf 35738221977645)) (lf 128108608430249) (lf 927848738507571264)) (node (node (lf 26940786663461) (lf 927847081589604404) (lf 26940786663461) (lf 26940786663461)) (node (lf 114912455614601) (lf 103366441533496) (lf 114912455614601) (lf 114912455614601)) (lf 3195139) (lf 954842291477315600)))) (node (node (node (node (lf 873778601320824964) (lf 8855337954478412857360) (lf 873778601320824964) (lf 873778601320824964)) (node (lf 128104984289447) (lf 7527136373262611120182) (lf 128104984289447) (lf 128104984289447)) (node (lf 100344237589254090412032012) (lf 7674638258362913259556) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (lf 3359007)) (node (node (lf 11476787339) (lf 756691602306826270) (lf 11476787339) (lf 11476787339)) (node (lf 62125695688749) (lf 950362885400789012) (lf 62125695688749) (lf 62125695688749)) (node (lf 1728659) (lf 8560226102284798001212) (lf 1728659) (lf 1728659)) (lf 3490133)) (node (node (lf 114910844559497) (lf 927833887449972776) (lf 114910844559497) (lf 114910844559497)) (node (lf 11437233557518980268054) (lf 103363488743436) (lf 11437233557518980268054) (lf 11437233557518980268054)) (lf 1843408) (lf 1008913529518686238)) (node (node (lf 12550627467) (lf 8855355984270085161004) (lf 12550627467) (lf 12550627467)) (node (lf 4362575929) (lf 9002803822876323872788) (lf 4362575929) (lf 4362575929)) (lf 16108011726) (lf 5829855753602429288464))) (node (node (node (lf 13221601413) (lf 8855148807692109463576) (lf 13221601413) (lf 13221601413)) (node (lf 8560118009301034123400) (lf 7822284280641524072506) (lf 8560118009301034123400) (lf 8560118009301034123400)) (node (lf 114912858300559) (lf 6567833615037838524454) (lf 114912858300559) (lf 114912858300559)) (lf 3195179)) (node (node (lf 112711552868493) (lf 918821190502826014) (lf 112711552868493) (lf 112711552868493)) (node (lf 91882494649641645356941328) (lf 950373882396278832) (lf 91882494649641645356941328) (lf 91882494649641645356941328)) (lf 581655) (lf 3539307)) (node (node (lf 46730922074131) (lf 8265096200508301541416) (lf 46730922074131) (lf 46730922074131)) (node (lf 31339638497305) (lf 6936768482219049484300) (lf 31339638497305) (lf 31339638497305)) (lf 7852564549) (lf 954870334929666092)) (node (node (lf 10671546511) (lf 900822184887795758) (lf 10671546511) (lf 10671546511)) (node (lf 97926681079912863791333380) (lf 107763145932836) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (lf 64329148440629) (lf 6862900443329807499280))) (node (node (node (lf 22541666230281) (lf 8264916047727113371672) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124898341) (lf 7822320312737077985344) (lf 33538124898341) (lf 33538124898341)) (node (lf 62127843434513) (lf 6789203553321033809962) (lf 62127843434513) (lf 62127843434513)) (lf 3440955)) (node (node (lf 113810124955787) (lf 8855301933377975222302) (lf 113810124955787) (lf 113810124955787)) (node (lf 133602945163411) (lf 6125057697579801018376) (lf 133602945163411) (lf 133602945163411)) (lf 5973286937) (lf 878288798419763216)) (node (node (lf 12282175639) (lf 918828887084269612) (lf 12282175639) (lf 12282175639)) (node (lf 11585104750433446215706) (lf 114358739402766) (lf 11585104750433446215706) (lf 11585104750433446215706)) (lf 15638257863) (lf 954870335600754742)) (node (node (lf 1368103) (lf 1080980466318344238) (lf 1368103) (lf 1368103)) (node (lf 13893165191) (lf 134151828045866) (lf 13893165191) (lf 13893165191)) (lf 16376463544) (lf 79168327237648))) (node (node (node (lf 110512261177481) (lf 8855274908481676066840) (lf 110512261177481) (lf 110512261177481)) (node (lf 12685025453) (lf 8265069196502723313736) (lf 12685025453) (lf 12685025453)) (node (lf 114912858284177) (lf 8560136023695180660784) (lf 114912858284177) (lf 114912858284177)) (lf 3424585)) (node (node (lf 44531361882121) (lf 7084324435803647606824) (lf 44531361882121) (lf 44531361882121)) (node (lf 64324987412501) (lf 9002839845076273135624) (lf 64324987412501) (lf 64324987412501)) (lf 104576584825608356753915930) (lf 878307490654584856)) (node (node (lf 101715094446217) (lf 8264979109117012951084) (lf 101715094446217) (lf 101715094446217)) (node (lf 12685107373) (lf 103364025614356) (lf 12685107373) (lf 12685107373)) (lf 16175145161) (lf 918844288233209928)) (node (node (lf 26940786663433) (lf 927851479636181044) (lf 26940786663433) (lf 26940786663433)) (node (lf 8560262142083443769540) (lf 114361826410556) (lf 8560262142083443769540) (lf 8560262142083443769540)) (lf 3514795) (lf 7822239221555506102288)))) (node (node (node (node (lf 4630585349) (lf 8855355968876922372112) (lf 4630585349) (lf 4630585349)) (node (lf 97318121808009) (lf 8855301946572114755638) (lf 97318121808009) (lf 97318121808009)) (node (lf 13758980237) (lf 6936777502612443775012) (lf 13758980237) (lf 13758980237)) (lf 3490079)) (node (node (lf 1155085) (lf 8855193846986918133790) (lf 1155085) (lf 1155085)) (node (lf 35737416622097) (lf 14161477688) (lf 35737416622097) (lf 35737416622097)) (lf 102762089264516544363790356) (lf 3318163)) (node (node (lf 936845489248256140) (lf 6863008542915004121128) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12416639143) (lf 134149814779916) (lf 12416639143) (lf 12416639143)) (lf 942115) (lf 92363473453096)) (node (node (lf 12684796045) (lf 8265096202707324796972) (lf 12684796045) (lf 12684796045)) (node (lf 12953559225) (lf 6936804515414115024916) (lf 12953559225) (lf 12953559225)) (lf 7583965233) (lf 684626311687372816))) (node (node (node (lf 2617319431) (lf 7822176175558769311768) (lf 2617319431) (lf 2617319431)) (node (lf 58827831894059) (lf 8855337977568157040698) (lf 58827831894059) (lf 58827831894059)) (node (lf 13893165199) (lf 9002803832771928522790) (lf 13893165199) (lf 13893165199)) (lf 3457327)) (node (node (lf 1171471) (lf 900806791724957726) (lf 1171471) (lf 1171471)) (node (lf 132504104607917) (lf 950373882530496562) (lf 132504104607917) (lf 132504104607917)) (lf 1777863) (lf 3277173)) (node (node (lf 14295408787) (lf 837764092583591980) (lf 14295408787) (lf 14295408787)) (node (lf 12416639129) (lf 9002839847275296391180) (lf 12416639129) (lf 12416639129)) (lf 16443580645) (lf 109964249595950)) (node (node (lf 352291) (lf 1008908577555300398) (lf 352291) (lf 352291)) (node (lf 117111478853765) (lf 96768163708966) (lf 117111478853765) (lf 117111478853765)) (lf 2007283) (lf 8855148803294062952464))) (node (node (node (lf 79791760605864921497911300) (lf 954846689523777560) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 26941055082509) (lf 8265060184905422045248) (lf 26941055082509) (lf 26941055082509)) (node (lf 62128917192781) (lf 9002839863767970807850) (lf 62128917192781) (lf 62128917192781)) (lf 3350935)) (node (node (lf 927820697673220230) (lf 8855337962174994251806) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 133053122240658) (lf 8560027915313891016712) (lf 133053122240658) (lf 133053122240658)) (lf 14564368537) (lf 878304191582781456)) (node (node (lf 6715326495144419672198) (lf 1080958476085526572) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 103916399583387) (lf 6936741461720796839950) (lf 103916399583387) (lf 103916399583387)) (lf 15503777959) (lf 900827140340645946)) (node (node (lf 88859811084653856798556166) (lf 1080963973643681844) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 57729796874309) (lf 107763951239216) (lf 57729796874309) (lf 57729796874309)) (lf 8255266875) (lf 1008885487811018768))) (node (node (node (lf 7379454313395251101828) (lf 8265042148516679974936) (lf 7379454313395251101828) (lf 7379454313395251101828)) (node (lf 6936768500368374268044) (lf 8265069198701746569292) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 114912724066449) (lf 7674674294856513683506) (lf 114912724066449) (lf 114912724066449)) (lf 3457357)) (node (node (lf 10035389073414974177288) (lf 8264916056523206393896) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 31339638464533) (lf 78074720927756) (lf 31339638464533) (lf 31339638464533)) (lf 6510321749) (lf 1080971123154092056)) (node (node (lf 972878684850667668) (lf 7600923344060025405484) (lf 972878684850667668) (lf 972878684850667668)) (node (lf 12953559213) (lf 6493992585651732906004) (lf 12953559213) (lf 12953559213)) (lf 1630370142498668586) (lf 1080973874818842696)) (node (node (lf 26940786647049) (lf 1008918473160097844) (lf 26940786647049) (lf 26940786647049)) (node (lf 8560262142083443769480) (lf 134154378182736) (lf 8560262142083443769480) (lf 8560262142083443769480)) (lf 3244301) (lf 7822257235954015617040))))))
set_option maxRecDepth 524288 in
private def p19455 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1b3432744e589ca145269dc5e3120315142c748ff89c2144a47ec2ed176519ae336866a8d0f1af434348fb80b205ba47cc08f002d23de25b816891eb0ec45fe48f389a6119c28846218cda1882478cbef17f60c045da46518d8a194244ac6a50c271b14309483986f6178a239cd3b08e623dc1c388f511e2176427584dd09c6139c41c88fd11fe23e427f88f30a0a0e2c44a8189029606bc30b862e91e7119422689010b2623ea478c47311ee0e1c47a8d3b064e0d1419d88f1107223cc6b185d509ba138c47e88ff0272353c0a68d649ac734ec23988f711e20d1441c85d31ac60cec479814d064e0e1c47a8cb91ace23fc6b288949ac704d409c8d629acf11cc1c588f69a9b14140c485110d421b340a58d4c9a9f0e2c44a46179a9e185a6b2c4d50a0a062465481ae8b6712542d94d6391fa358624884aa9abf0ee42534cc5816a1f062388409084d1c6e24884a688e71f0469d871b08e617542ec85551abe178c1bd853d0b1e14bc05a84950b660c7416d800d0022001c66246a98d561aa26afcd3b08e635762d185d49ab7168c68c4d37825a0b6a239cd3b09d620e426e88fd0996178c1bd88f511e20cd409c8473112a34be0a58d37195332a40b544738f8212f4260871b07ea062c06680d509fa103c2c2847291df052c69b47c18f8234bc366868108e623bc69d859311f6141c0628d5d0baa15dc47c84511ab5357628384e309ce23fc47c84671ab70f34218408587aa1322041c08300060212239c9011a76179447f84e30baa155429e859708e615f2697c7c11aba34ec33086a11a5e17641938d3b1ab60e72697c4eb09ba138c273883911fa23fc47c850509fe119c31745718ae234ba687c5550a7a343a6aec29f11dd356e1b385e29aa304e42504d3d8b7e170c6aa4d3b9a7634f444a838b1aa223da69ecd5111ee0e1c47a81890a0a16d438d85c511fa23c469e8d311072356627583450bba355e2aa8d2a9aab16442974d5389d605fa6a8c71b1a5616442f289009a631334246814b027206bc69884a086370cb418d4d4f8d9a1a826a6c617035d34b62758d2c81a3056c0684195832a03340dc4d47866a351a69ac4d1091a34d26a5c6a91a931aac3344d47891a13440a5813902d6183c30886cd0d96185c34881af09de12826a2c4e70aee17726a1c1430345350603d83fc9a7f050409e80169a7b13fc69dccb911fd34e61e883fe9a6f14240c481ae8d271b143494d35894205ac699c6910d961842698c6910d961862697c5690a5d34b60ab817e9a5716fc694c5c30a5d349e355861e9a4b0b545f34d238c2e1b343304d2189ba1762317c4d50a21071e01481c68bf7017c31786c70bf5157e2af84c89a1b157c6864d1f808e079a68cc53d0b1d09b6048826d0495191e04882710495189632386249a0b15646824637813613f228dc55903c914662ae8cd303d509062ac821719f507160208287037609040ef85190a3a071468c808a848306ec31786310d8e1b243118637038a146c045c08b050e090268ec4e70af6176a68dc5450bc5346631a86229a2f16c416f4cc39986092268ac41f09f9022604480a49a270e8c16742e3801600440f5852905c534461b0824c9a1f168c2be4d0d80a607a265bc03b196d342e2d88c9a9a130b6c16e800d0a5207aa683c55d1a0b01340f545ed8bda00022f7c5ef000133e62a48cf88d8306dc06d43c9875210941e4441d883a13f230ac31d05b517e60b785f58bf218522dec5bd027617d43604d038a92074a680c3a9079133fe2aa857c8d7f1ae435f4cfd806a09f40e6427b806a09ec0e64cfb809a079a323c6c90c8d33e60ea8005049533de0968cce99eb1b1c3174cf38a9209ac0e74cf1849e3332677c03d0a9e074a676c03919d715340ea4ce98756013c21f855b07b1339e04a84fc8c8b18bc363864499cb15342d881d5000e0b7a671c03519ad338601a81d499bf0ea401e854f078933761d4803d0a9e0f1a306c03d0a9e07522fac5f50c19336e2a181ce8c6b1b1c31a4cd98072335e2a481d499ab0c9426085da99a7002c12446018d3e1802668c4db09551b0e2ff86738d8619ca667c5b105c133362a481ce8c4f1b0c31346af813a092a1adc12d0b620d6c17045f18be21abc2904ccb812e092240bc35905b60b74003852503a906fe0df8041050e077a409c58d0599204630180e38d9a185a070c0e10016038a22ec81308ba204422d84451049204e6658811102e11244094ccb999629d42258a789997118c22b8a6e999306340c882e088bb11a422e84511501204640c881f089e2042663c03f0aa6077a662ccb5002e04b40d04cc3813a13f2660c4bd012a32fe04c84fc997b025c12640d181a20fd265dc2a3052a261256fc1f903de2b7a65cc4e30a292ad6204844087eb062c0dc43eb87ea0fac2644401956a13221fdc401097e0fea65bc3a9094a152c1e44cb5831a063c00b4cb389d2060a658c6a3195f1b2c3484689976e08745ef45f78bee1a22239c4e108e6144a656c3d1081211bc220447b88f6144a655c383035132a630b86cd0c1d061619f84eb030505ee0c284c102f50d7e1af809b0495329e29180b5194b02cc2c74ca38b1214ba650c58b0a5d327e19482d5063505b60a6813902d90c3616a83690619024e0a781ae811f023c04984fc993b00e40ea4c9b825a0b7a64cc1bb038d) (ReplayFast.packedGroup 6 0x127c0f6872f028a254c36385c7094a07545fe8bb905ce0be40e3802917d62fdc315835b033e18045e9808916351b1e26e832717fe1c6c2ed83010a8207545dc4165893e21343128165026a2b5403b806b00c6006c4c0873309ba32d42548d611b92152c1e2401b9306006c47a84ff109a13543128327093e2b5428880770d461a944bd8caf0cee184c25081690b6a12dc398401b930613fc42684d50a22127c02a88f50d4632bc6c686c712fa1a840b880e315be006c45348f58932189424f884d0e6604d40b28ad500c601ac03b8cb512f637244be83c311e9189628b8d46856f326431282b69aff10142164d6f89e610b26a6c19106f6068a6a3cd47130504ce0ac813295bf1a843518171195e36341d786c70bde25f44bd80b5198a109c56f811b12fe100c05f842c9a8f127c5f8833d12c6254c69889810b8a362441c89711a6e0b545f54d3192a6213426a84ff0272144444a8cba8a4300042904cc7880a10aa65dc49f109a0c9c19e8dac95bf0f2c1e6897f01aa2ad2398cdbb07cd1b1e1d783b10bde25ea2fec4bd083613f22f7c57b07f50efe2e2871a877b21344be85011bae1a9430984d50192127c426857b077a0efc0ea8239064e371c6c443dd909a13fc6eb86a102e2038c0a5813788fe11c44bd897f079a10ac27981ae8193254c26e849f109a17146ca8d8902d6051419383c50ae6176a00dc84d003625ec0a5805f1b1a0ebc1ee8cc512fe031e6c986c680bf373c426401b80aa21340a580e7093e07b4398872f07b6139c2bd869107fe0fec4bf83cb075e1b1c6c680c70192006c09b805f0bde17f2479c3d107ed1b4e1988d7e8d9b012426446cb8a8a1752364c415085605c433d46c78a0e3712362c4911b151af627f8d308d7313546a645098a12351a186c329061905b6268816c8d6f0c246d846b58a0a23ca358c2a51add071e29d81c6811706f4045469d83ee2b7a34dc29f197519b60fe8cc6836314240d841df837a077a1dbc3a7076d128e24684a2885b141c21644a1891a12820d6c509035906ce28481b28867141c21944318a0e10c2215c507085510be283842e839306ec0e4465b8cda196a2f7c6c90bdd19c636486708cbb1b2432e460b8d92182a33fc6bd0cfd18e635e86388c0b1af430244bb8d8a12ea325c6c50c9504a636581288cfb1b2c33e44f78d9a13da329c6cd0ca518ee366863a8cbf197c35a46098d721b4a2f6c6c70bd915fe35b857e8a431ac429044f78d3a13da25dc69b097504a63048128835f14240d74dd789aa144628285109abf136c6af4d9789d6365a6cdc4e91b3534b619f8d2c89c30cf468e43c187520f021e3c3a9078d04ce24b8132895b124425644a9892212a2207c3ad081d0f0e1d483c2878b0ea41e243d987560f620c2c157030911ee270847a9bab005c69f815102f9374e03a80b50592048a24fccb9093d36ee2b085d6895704d40d044a7816a069224fc4ab109a260c239849f066e254a24fc7331b7626146a2897b00ba127c4c084dd094d127e6a2897b1b9e127a6ddcdbb1ba625ec02e84650c5e13fc4c084dd0b8a17626e9c4e70bb2254c2da85c51b2a260427f8d349b5b36b40b544ab8956260a6ddc14b029a36ea6e8c3d30991373e09c89529b9b03440558105002e372e0ac83f49b9302d40d04dc78e6604d40a2813f02d605240a588a701a235c26e2c1ad09e610b2348c3d108ee0ffa24ec6a30d961a44246849d0b6a17526e1c02d0102370600681469aff0534317c4d50a0a05bc44a862e89570c9c4268d7f1b85129e24885c50956129c2ea81450a8216141e24d7f909a0c9c26e898112a60d2409c8dc0893f13fc24684d502ce18443658691093e0ec46bf4dc392a60d246ca8dc1871a0e444b888a71acb052c6b24d95826a04e46ca4dbf89ce15dc2ea4d5189aa16d42e28981091a13fc6a84d71832a005a2e4c4910b9235c2692c2dd1a4936f62e485c11aa936ee4b18391114d36e60588145034136de05580169b6b0f442644db388aa25fa6d8c303061630926d7c3f1099136b60a689629b5716d42eb4da98baa15842d04da78a12052c0d74da58bca21626d1c13502cd19de36286769b43168c2eb4d9f9a5617526a4c5810a5d187e30f8d49073936761c888b09b37054c03a817c9b3311144ca4cff8baa14f467f443988e6258c4a081d9130a0a74164897b08ca158c61d8d990992156c21c85969b3313e455c8aa91a0a06e261dcab7187634342644d97867e17726cac4ab1301364e06589409b230a6c0ec8bbe9b1f027c20c4d8d891a127a6c5c4a71abe0ef42c7460382e2180a6c4c4dd0955361e19f85d892b717144ad4d858e6e34f2049c50901251a7e22f846508a625f44bd85f3995a25fa000c0010d3e17ca6c1c53d0a5d36060a5816a9aff16144be4d7d88aa164c4bf46ab898e05f234bc6ab0d2d181e33686068d0313f426484370132013c06f41718d9a1a020b3c1710966059a6bdcd3d1af317542d985709aef184c33244ab892212aa6afc4911abd1aee35e86ba9aeb13042ec4d7389fa16142074d71877a129a255c5c5095535be15782991299190e33686428c7f1af431f4d6d881213f26b5c14b1a6935a621d80e09acf32d40d0406980d2018400b42c7858e0e926b1c18b03720344066810d1a7e05f2668c49119a1195636586549a9f12341d8849c8c9f)) (q (ReplayFast.packedGroup 6 0xf6426446218d1618840d8496381c606c24a9c54b078125062c285810789019e00d80670286362403344f7880a13da453c5810e6716cc297406780ce1ccc69e801b09d63572426c54b078d1f461e68cc68d0313ac2bc83470bb910e60698016881732d40d140679306019c4bd898508ca260400d873309d61a043e8840b114e054c1c8884d08711a9e30b85108d03260c03389810d0204d44c2801b09d625ec23284ff099a1ccc353884d868e17642ee856d1a551a9e00d84eb130a25ec2398cff0ac616d425089410d2a0a7435d85a08d03006c27589831a5a1a042b9815308711a061a3807302f515ce6968d4d0725153e0a9819501a234fa0c2c5730a5d058e2a78d0080cf058c4c18185003601c403380750d0205dc6a246818aee006c6cb873309d232d40d08d4d0b0a02f400882db1af512760a983f485a31a1c3534185930216140c2849d05a1144e28984a0893b110c00d813509d213fc26687330aee12741fe83af0be73634289ccaf0d46144224ec3d31a5636fa168c57707f632dc6df4185930216144be801b09d205f40a988a705a212040c287d085a313a40be84c70aee0ffa0c2c461099a13fc28886a102e21a8c33e80e3030a11d44bf8405018610b425b81ad030e06244b8837b1b1e069a0c2c01b09d213fc2668577030a0ffc28883d11b65061600d84e90aee0fec1d7849c82c7058c4c041698312024a0b1c983130a05a43e8846b00361ccc0c2816300e201e40338cb508e60b441588513114e054c0dc85f3090e035c69f80bd034117ce3998cb500362adc34085c7997e34fa289c1690a261f420b1c983030a26140b487d108d6006c27487330a26229c0c58153037232cc0be8347028207340b1848701ae036469f4513930a11ac205c4ff099a144435080e30b8d06164c281690fa211ac00d84e90e6617cc453818b02a606e40c2804300e201e423982d10562102c1f7884d02ee34fc0578513034921360d080af0d27005c24b84c88817006c3998ab70d0234fc20584fc8d03006c6968d4d172a258c4b88953039a0b5460b8c6b06160b742df8c7a830b006c0b485f3114e054c0c581b9130a1f4423584e9030a258c659817d068e050423982d112a607341588163071e1a044b88d3705aa2ac20b1c9850fa2006c659834708e60ac4168818509d2058c60b81f3187517ce4c287d108d613fc26685110d42038c2f9469182aa37522e3c5c70d2117ce3e885f30d2306c40d98189029e25c41c6896289c30f442434169930a05a400d807509d213fc2668733030a13844be86910b6a25043498135196e128434781710d3e11dc4bf8405085e032c453871b82a6358a34fc4e907f20fec26385cf19651a4e6a68d9b07251a4668c85d489c3006c274847f1ba6127e1a3835b8af617720b4c01b0e66114c34f845f12fe25f406980cf1a7e05a202fc5790bad006e65c835b13062604348801b09c2017c27f86910a221a94348801b093e15e43494691909a135465c8982803732e400d835b8922127c6c485c509ba051438d835b094b066c2f1435b8baa022620e8ade80372604426801b0fa20d6c273897b00b2260c4c2808909fe144435286130cee1a8c657805f09420f9c2b084a486b7260c00d87d1109a261404484ff0a221a9430986770d4632bc5bc897b00b21a44698805f09420d6c1f34b79930a260c044849f0af61292576c037078912ae04f84aa8113110c00d87d108d611a4044898291ef03641fa43e9811a02f21f3c3e907ce126c47b4adf8af615cc1e24693909a13443098693197636ac25048ff86f634ea47ac04300f91cc60d9842f0e5f1a1c30e408580960212363c1391a691a466a889528cff34cc0b34625811e02f22f9c0bf018617ca307c02d00f9171e0608940894b12944a945138bc21762270c01b1afa1f4226cc43d081d129642684d509fe34c428885d70d4632bc6a841638fa22504166869b15d9006e00d84430a2e058a1eec4e30a250f2e2a38d00877b1a8407181ac82d302d466281a1077632d20b1c9830036127c0b489850af216144be8459088e25ec0b1897e82d31194229897b12fe059603b84e70af61a420b1c07709ce1a4209bc3b11b1a105433f8694822b136428a40c9816206a200dccb90035031e0ac80168037260c312884d00360324352861309aa031c02a810d0b8e05a2064cdd709fe0ef44c040c7822a213426a801b0e6605944c08145027e254c1de86a50c26371c196896307ba229c063814b02d1031e3998145027e21344a984d500360ef435286131b8e0cb44b183dd114e127c350817101c613740b18137018e1714064871a818f137423b857b09c225fc25283fd0796031a1eec0d102ba35c21dec4dd1bae14044be85c508421c6a0b2c84d09aa006c24f84ff1a62144435086a302e232bc2508d8d0b6a34744bd83b112fa11c44bf83cd128210c405f80cb114e176426083f4822b006c24f8733022a018c03581131acd04561de8115109a135400d849f09fe14443518caf094236342da8d1d12f60ec44be8dc903160f744534115909a135424f8d31067a32ec4c089630c1e053407181650229189609a805f077b36244c0411589ba12a400d8dc9034204541de45c78292052c1fa88a682cb061c0c581af114d022647f897a8037145c0b28b790036260431280e701110d6e2b085da8113) (ReplayFast.packedGroup 6 0x8da605c36309f92d966398b6505063182577c4430a1a161446cc8d9088e11643bc48d98f0211343bb475789be302a35ec3ad0926062c27e469f875a124c0c384fc88331404223840508322de203ac3a9075601d427483f88b4300240078081090201ea287cad715de30640f98c3c8a1b0ea41d58cbe83d333141d282bd0b1d05ce0f485e50a5e1af40b98dad0b320ea400483ad0756004c0078381130606a428680db1b9e1104211858f091609e41d28343068a173c2e88d408a1b36cc570417382e614ba0d7c157099105ce1c083ad0926260c1c384fd03320eb424984fd030e16d41c58389026a0ea4004801507560efc0a3834509d612e41d284c90ac20a440a481730a1a1d5c0d784ff0a26110c232845f0d3e109c46c450d8b6a0ea41d686190c3a32bc35d85a108861434287846508be1a7c21384a114e1382e1a28e0989d6176235ec75d0d79185e30b81ae8ebb124c1d584eb0992054c0ab83ad09fa06441c946bd87520efc3b887470a0a002400a86f7028e04e47048751071a0e44170875d0e1a35940c48b7305d61af2704c139065a0eb42498d4d0eba13f46b2818b0e19381e1d483be9c0b0eb42498cc89c0709a42c74cc9832213f21b9c09106c907a629781e906e60ea41df878d0ee60eb424983ab0e9a178c27e85b5199206440c587670e2e0da428486fd09d613240ab875905aa2fa2620c15309910dce1b9837b07520efc3b984930756310427584c91c03055c0a9839298831d343c68009075a124c00a86fd028e04e41c184fd03aa062c38b85090e472dcc17a8b6c86e70054125c35905c107a6297874d06e614bc1c383a1002a0b841d181e907121d620f4c76700260b540f4824b0e720db462c823b0e8507a6187800f05721c8c0f487430656076462043738a5e002400a800f1c020d0c19d82df0e9a074c39181e90eb21d0c0ec829d186e300416a81c305da1d9c39c8373187138061c083a491e71db41d88770881b033c206844089eb11d447943558b8a20e21a9c35509ea0d4a0c2c56d030937fe001800b01790f2601b8547079137f6001800501c909c606189d08123024413842b580820ad2336c1bd0cd937ee2a18227005e07426fcc55d03d137de2ac81e89beb15740f24df3816606926f8c02d00fd18ae02381e2814b0294315460183ce003c29740a58c0202926f7c55d03cd37b62118d929bd7044c2434de98d422de62668b7899f7157467d44b989d6177218cc2fb05fe30ba18bc31909720c5a361c4e709d60202053c023076e1b0c0534de784d2332a6f2c55d0b4a10ec2cb4de380423262322c0410aa60ad614282b50c8a077a5cccde317320c1460e4de385de0bb45c14dc9816606a253ac37b1b9929ce229842e8d971b2c53a844d150125fe22f897e94df11242278a7292ff114c2328a6e8d97111c22c8a78877f13741df44a9889625fa095c53d0d9502560958095002d0f160a184df095235842a58db90342372405583c500ea1a440be4de18a9209ac2c74c0b828612a2570c0b50b1d2b661ef8a7495af2b6410081f904122b5a56ccad9040607d45704ad998162b626efc02d010137760fa81f918291d5e3ab876502d21c52289c4cd0a25376e30386ac8c2f133430b4dd9961e095c5864b3b84a2095460e827d1675313e4d6823b13cd01be0378065002d302e0fe8c00966b0cac0ec8bc2964b302c59282511669302e12c825518212cbe5978c4f04be302a3d3c7a708c211ac44447a78f5a117c3d34dd5885e374e276851081b3036406b80169b9f14ac2cb403580d608cc01a81228833106435143b987720fe26e6c1910349371e0a280c89b8b062c0d24dc1811a037a6ddc52505b9197e08f812101623732316c65f0c5936de1a68bc887af0f5c06984409b6702cc6554b239b662c8c17982ef176936ce5b98be9060a2ec213ec03504f9064e0588db68267064c0994db185ba16c42f14dad870236ae0c581a29b2b14d415b4d938876121a0adc405085d031e0ad80c69b1f32f413f4c55873e178a61dc18d081e13f2604c18d05b52ce60658b31987606b2596c05906da2b4a1bac19106ea068a591cb7705da2db2313cb3904b231522ffc6270bfd2c865908b31164631441318b2c9663094412f825d16612c9e2c3858103a92c8e12b8259166d2c865908c151646096c6044b21964e2c841308c0c964f09541298b269667094412f8b329b17000c6e04d7d935e27a411d895e9ae3001400881469ad713fc6b54ca9829632a46d341378a06101409b4d678aae13226b1c4ff0941106633e84189a6311bc2134d199a3234c268ec5850b0e02f268ccd1905e2347213ec54904f934d62818d3484fb09f40ea4d51829a05aa698cbfb1a622fb26a3c3b11b1934ce13883649a630bb45de4d1d860e2ec268ccbe905ea2ed2138c27104912bfe0198146958f2bfc56380f5169d33fe19d8d448c2f185c5bc4cc7880a032c3984cbf89ce15dc1fb4cbb8676176263dc2a3020530ee3978430982f02441244bfd8b56175a5cac4610d71016e02d81029313263c2c9898896f313fc2884adf8546030408149858aaa14fc2974575818206ca2b7c56f0aea14ba4c1c3810bc526062bd847292ff030c07f46d38da6215426a899e8da71344266885680cf015c369401b80ce139400d497d8b2a14ba4bdc54707891886310843092e3))) (q (q (ReplayFast.packedGroup 6 0x13ac2ec8d571b2d1fbe69e88388fa716143e9880b1052179465c88268fa71f741c0838713060e242c687d3048e1fdc3ff85bf05ba31643f74ead84fa08ca710c53d0bad358671084ad1ac2109426d8aec9d573aac5bb8bfb06062fba755ceab16ea0bf45bd4eab85f60c245f94ea9849e163a753c2f305ee2ef2752c00b000a01ea5d1cea5004a00a45d14ea5970a009c61441c98a6a07226a8c32f1aa13a8e065814f036523ee26b88fa9d4314042308dd68cfb010c6e044178cfa32bc20b4e9f96ea34dc5f34e9d8cfe29ba74dc9c507f6122a717c3d307f9376e00980090179271627384e309150abe15782ad05622712157c7e1055e1f6a06fc00d0022037a677ccef03a6150c1fe41019bb604026c7c2390462011c0f54d6793ba26b4661c1d9123519c632a8352848b025c12244ab8b620b7220bc3b114de12ac20b466d83163a441228195098a330a318c5330cda0edc33886309a072ed41288bce9913363c01c8d02985f03d45694c279c5e26ca611cc271846322417c8c82984f309c61782e7191d309e17282ed184d1a7e1c08345074a1a7c2d5821e8d3f260c2e185bf0d3e13940b98555043d1a7e4c18381068a0e94275869f043e15b46b38279194e0b2a6b3c52b034a06a427c818f1a7e05546b34373870206441b98a748d3f13942cb8d2b07160d1474283ad03d21e3c60387950d3e1c6472b81491d33110c30b4c5984760db416a8c588193050406448f9831a23e274bc1d9051d3a56017854303a502a604380a883bf010414281de9d272ef45b6849b176d3a460c58ae689ef141c28084f69d1f118435381c6987f1a842594b89860a0c1c1768b89187e342c61b4e8d87c60eda5d0c26b19ad2e0e5cf8ba1060e2e0a6d1cda30341391e194839c896706cc0d884b31c8d016e156805a946f187451b8687095e10c2745c0c11c8536b6273812a9ac713346b14a6f899e29ba1b0c1051b590b8e191836105c609321f3c4d707cd04de22781369cfb134c23380c31cf93a2626e85c519753a1e25f85dc9bd311546b78de89d0b050c6c44e8381863a0622a84ef096612bc39884f3166139fe10b82ce9cfb0f346e94d6f88aa35ba73dc56b07a60fda73cc0cb09dd39de1968c4c9ceb11ac739c139091d39c629e85550a5d39be681827e9cdb005400481469cd7061411c4e698ad61772733c5951a5539961c689de9cc7061411b4e619456032c4d94e5f8bb217542bc83489cbb032c0d9442d85a210b2618c453019628dc0d94a5594aa30c452d4a5588ca295272dc4710239396602b833102dd395e00780130756036c2204d6f82e2038c06181b3036212dc6b74e55853e1fea729c13506ed38b609a8e2c881b11dc206437781660dda728c98f089a2672727c58912f90dde0c883768d6719c43594c7b818231ea726c1891c2d392e28086b89ba7187407186870d42374c2164e4983620a3431f861c89df28dc0d884ef09e61444168842e9c8f13bc2884e43852a08ec1464dd582e21a846eb4a378c3a038c34386a11ba9286e51b82d51435313609c8d6a986311947214afd95fa30c40f98c4c94ab114c52a48f9898a055447c4e1b88be386a6aac5b31aa9294e232845f14a539162c287749c871134533488f8762223a708ce1110c60a4c42c4e418072073271fc09f083138f61c180ac87cb0f3422283e496730f3459c4ab588e22ad271dc4470196056a51dca3b08ca11345254a3b9476114c51f44fb89f6069271cc043002d38de30c861d0caa18fc1a9828905a6075c19245fb8bf606c271ac29f020538ce047840e8fa311143e8460f9b16183a718c2a1053e1fca4b1c9630cc138be15987d89aff111c6bf437786ee069a716c19106f6069a408c5230b2d17ee4088100807f19b401f85fa8c6718cc15082a9129518ce4ec82931345000600086328e5f112406581ad0e5e056a715c5e30b823282711c24d1c46063c27e4b999732309463e82f3173d34161178d05047138a60468e278086036a0b1c03d02c50f062a383c09c4b00e40e94e038a8a380a0f2c12d05c101460f181e500a2157a711c09d04991abe35784fc8a97152c01b8d009647333c5914e218a8a151c2564e1f996a069221cc0cf087138662a681d299a3334470c4dc986fa372270ec54f1b35386e2238a6689c31d6c00b43fb87fa13841fd440d87a2103270cccdf0959385e06081b086af08ec1ab46c589b61b1270ac5250b1d384e0c880b306ee0692708c2a1055221120a2c003000a036a09fc13f028a005a57fc1a315fe0692056c18f015a0692707c3ab0926132261dc011092e30ea706c491011d1a4626086909be70b8419246ab897e1aaa6d6c043005601fa6b9c46308be112441147098e12005a6a3c4fd075a35ca60cc3830bc529be2818d468c8b07e432246cb868630622bac97f0d95144e2298a6e891f13fc289431986060c620e3c14f0ae904a6247812882db0cb40b641bb8376071a6a0c269048d32fe09c84d509fe128434780e31b4d17ce26684ff0be5172626d85c8885711341e6842a89b313f404cc09909b11b2620286c898f7016463d4c0789260eac27584c895cf0e0c6f94ad789aa13443c641e987020b1c1d4852703d2373a10fc345097101d623f807483a3087c0e8469d890201d2287cad70a1e1a7460381ff15cd30f624983ab0ba2132260cc2c30af2) (ReplayFast.packedGroup 6 0x38d402a8cb3064e0e742f2836707a2281a02dc0d7028601c40a983f5017e0d843a48a030a9e26a43f68467071627bc5bc86ad0c0e13ac71a805b00aa245c1f0c34703050f6e1c089e086c311341ed80d70286062c1b085e507c20e0c2c381a51416027c05d841914010f861c780d7072234dc35e838b00e213940a983f50a9e09141f083e989d635ea1f0c489101635f41668c5286c31134269836087a3161c2c283e903490d861c580d70d7a153c3f389a7028627c41c783911a6e0f6c09a807109ca054c1fa84eb1af633a44fa848909920a8c09b8ab7102627b206bc15309d605f403883f50316035c6cd836081af010c6e081a080e30f841e884e902a60fd435e80d7104234fc0be80710d250f8635e815307ea035c4108d3f06c3054c1fa818b09d6354c0be834706c206821e1c4911b120efc01d841d12f50cde34782ad82e21f4213dc5d50bb206141a4417f9c9a1184353413d873a348c477404f8dd2233c19b8a1f0eb60f840a9813d009e05fc49083471aa6153c3ff417f853226ca09ec337027a0b2474882ce827b054c27583370eb60d1c40d81830a9e050409e8065059a38f4270404f855a0f8427586e9119e054c1fa818b066e287c3ad8a9d0992013c2e38dab034209ec1a3817e84f7277c490833317b6173c6868be3177e07d413d8bae855b0f847428a2f09d61ba4467815307ea062c65c8a31066e287c3ad85ef12420ab44a18e911c3a1c6c3fb80d5144e15d41e186b1059228841d88c78855b0fc42f789210dd2233c1f089df1d0a28bc275815307ea062c19b8a1f0eb61fec68982ad17ca2a74264804f0b8e36ac0d08b710d5609ec1b0830b07da3a4a2e3c15307ea062c2e343f1866e287c37488cf07c2277c2f78921066613ac0a983f50eb6354c0c185db0a9e010c6f88a9f07e117be1f083471c110f8619b8a1f197228c443686e9119e277c19a89c7145e274450a836913660f841ce82930ffe3a444b743e190da277c09c84ff143e0cd426a86630cca19a465786130d52358c6c6816716f216d41d7805508860f8451084e70bde0d242ec49d18dd20e3c46749c7866e1ba4467818b011336241df803b0b8a137424885d90baa02241a446e9997228c44e388390b7e170c3ad897d1cc2165c5158e810dd21fea4e3c33703560e4a4d8c3350d2304e465443378d2228bc1c588cf066e28540c4869f10da32e451889df1306252e2da8cbe8d230e0434887fb066e0efc2e28dc71b12277c2a38c191a6e075468c46918d3e21b41c588cf070e285447780e30d4232e45188ea1144e187431f89b30182390c2c6896e8163139c2ee40ab89d602ac058869100c201a469f81511aa51a463488182928702d40c5854f034118d62048cad07a2109c08283f88a9b139c1ff451d8a9a38921f8c4c907e2060a0dfc5331d19022e67a8635037e147404548f998ca312c1438b688383070460281fd15f907060e0820315f923de5e48bdd04ae2eba414c45916f1209e14d8e969043055447b481b82fa08a40bf4815892a0b82405ce31135d1ffe72a8c268fef050405881a08fbb0a9c37647d3962203a456746cd82aa1b323d4ce3309f90f665d78bc904b22c42024c04907b11d0e65c894a8d6f16d428445b189ae354226fc38d048d0dce4a3894312962514168c7d109a6140416841b9820e06e2096c12d137e0e1419bc3731a9904b63e98337025a1f7c160890b065626b2096c4df10c21ea419b838b1172053c0c4812d0e8616fc4d6897d0656274448587bb093e271a26fc337065a26b219bc30f069604b41d185bf1a4a26b218cc4df02861d5c6a1817b02fe06a401888f8845b15540b9412d935a0e841d185d7045a252c15c82bd12161f7c18c812d066e38244304337866e015c2d882f115ee3a5461145b199062bc41838e95183904b64d683a1074604b47554319935a0e841d18319045a09d44a5422d8746175c4d683a1049e08b42d58319863216c435b812d0fba0bac1808c1e8fbb309417a8c7c8d6f0e841d187dd173d16c61d183a1135a0c645d48c23025b04b43fb431986321adc64745ab8442336a116c36d107226fa096c9ad0b620e8c2ec84e7138e382443085d70a521494116812d0442073c15f857c845b0e8419b832d121626c416082b9045a0e143ef894b165a26fa096c3a30b6234844ea8e0910c204e42ec84e7138e175c294852507422e0c0968147005a16ac48582c10fbe016457b8adb060e2bca2d5c1ed0bb2139c2d5857c8fef04b464d838505c11f761d187dd10c205ec69689b109720cac116890a8fbb0cb43e9c38913611eee1e6845101862cc23d4c21f0a7e382a374cca714e9127e275849e8d77062c6ab43dd87ba202c1c384e286e720e42df8c9b06e5138e27183dd0d3e202a271c7ff09c61eec0c487a907ba202c3748cb9104e369c26a80e30d421f4c4c1881b1a7a1404414845f0a21138e1ee838b10150f7627183dd104e1ba42f288290b2634f42c288211b7e206c223881509a61f44168c2d10a21138e1ee88270a021f4c40d43dd87ba110c2718eaf0f761fdc27287a911de187435d814b0fa6206c0c486e90b4a20a43ee82a10e5e36a473388208fef1ffc75787bb071a1fdc0a786e907ba110c3ee88390fa615142df881b12fa331c4104eaf83161f4c6abc515097a130426c83f480a7014c0f34c59867e)) (q (ReplayFast.packedGroup 6 0x138628084e08b8f22b44c88e4b12e514de29b898908b226422d0c3a30b4e0b221f7c5910b8616fc61e852e839f127c27385d507de0c7c0e783a30b420b2218fc31f1be9073e24f847309ce17542e181cf0a1e01541f785bf1972171c2ed885710b21bc442388450bca25f414e801b10a60e1c19d845305ba212c42482d518d5176e2e285bf0b86127c65c84730bb6267c39b89a1129225f414e899908a62f822edc5bf0b86127c65c85db12ba257c39484ff0bca25f400d8959070e0e2c22989510d7222822edccb90b7e16d423985db13461d0c14e85ed00360d242848d9c8bdb0e1c19d82dd12ee25b416a81d9186d176e09c83270cfe358a2e3c4e70baa16862868d3c87df139c2ea85c3039e16fc23983ef0b2216a4300850f0b4234f21f7c4e70baa170c0e785c508e60fbc19d839f074637d4287858f084606940d4818d0b7b00b40a343ef89ce11cc1a4831f0592143c1f785bb86760c8400d86b109922ae455181f5155114c609c8e9c8a3f0f4c6a684f382ee32dc1fe44ed89aa053472c44b58b8a178a033c46100cd0dd61c083750346063459185e28963258c1ce44a589a204a2250c39d1a962de224fc343068e0cf424f8cb90de2006c42b85e510b2161469e88510b26397c6df850110a61374427853710aa0f341d886c8893f0c9c24f8343067a0d1c65c8088862f0dec1c9408989e6006c04485e5054225b424d814d094a266c25885b50b8a1b4c4cf850911620e3c4bb836905aa0c34324864d0c9e194c0b88697193e0c5c1a984a1096a0a1c27684328963006c150849b12da20e44bb8369096219941ce44b1829a184c32884b0894b126c39c85951a5612943098651107225b40a6801b12ee12c664f84b102d512962ca87391a56006c332883912ee0da41ce40898a3e006c2ca8593134625bc39d8d2b0a6226846c484a5011114c626a873b09fe04e46a886110c2632bc3528d8d0a220ebc2218531132e10242f18427194612540ce8d6c8a631164750898f02ca1f5228fc51f133625a44ce814d0af216f42c28dbf0baa26444c484dd08b2266409c83b10be5147e28f872b12de34f42c28e5f1b7e259c26e896512d6035e09c80d68a3f006c0a6851f134613542dd85970aaa175427384dd131e268422685308b7716d42e285bb1341147e0a685bd0b0a147a2dec5b50a9e16bc2ddc4ff0d8d16be2e28d848a9f1ce469e451f8036397c6df851f0a6f14dc2268d988a6f263422389868a3f1374265851f131a14c44c5451f89ba132c0a6851f132a264c298c13916f222546a8451f8fa21a140b886130d4205ac24d85078a021442279c01b0e5232e44ae85e512be34f42c285931b7e255c4ac89550a02111c270cdd50fa1127e65c834306e6006a24dc135027236244cf43738e4e1d0c2f2894d0b0a34f42c989451b7e251c2238372886f104c56c441986b20b72203c5a70b1d0fc6127860c87db00bc0e64175808a05d403d41d1805e07421f0c03112f5098e1f08bad04c62f3a1f0c25b04b22ed21e8ce2503510f3e66c81a886af093c66c431397aa096c5fc4027849e009c189835706c2152419b8c9d007a00bc1e7825516de2f4456680f50bc22f5c24d8cd107b90f3e013831306ae0f3c2f08b1e879f009c1898361066e00bc561803d1632093c2a48c9d1606126c66683cf07ba0a9c15580fb163616945358a0b06860c0c58a43cf8b6a152464e8cd086c30d84587825116190d8612f825517590d5e1ab826104aa2f3a1abcb1704a62c3a19bc24f19ad0c4e0138bc9162209645d7825b17ba093c2a48c9d0342063c0c58b710bc207546688be5000600f40178bdf09360f743e980db169d009e127827d06260d841e7819f033a009c19b858f06f6023c2f080bd1a8e13f46b0802b006e0d5c1e88be5175e0c2c24d89e5047626aa1e8c2511d262b2c1ee80ef01f62d2421b8bb8879f23dc1298d02804f009c1b0ca9d04a22a62013c24f033e0cdc2a383570a8a14c4292837b011e02f400382e106c209445f2802717b10d865de802717610d5e5db825117bd0cde5b8825116d90c4e13e8bc9175a093c12e8bcf033e2dbc54d8381011e178405e8bd71ac200dc1858bd109360f7415389f0804f126c01381270b5e0bdc2de408580e602120c9c0d10325050e6bb839c82830dac1ab4129831226c207fc4e7067a0d6a06bc33714dd021627583e080e3139402d8071071627ca038c4e500b60e444ee838f01ae34dc3a6854f0fe2054c1fa89ad053e0e540a18a0900e204a42758d0701fe127c1678d67155202142e340ff940a1fc45068457091a141c05f89fb091233a41e684cf099210c45568abf01fe1a12094c4e500b60e441c780d71a6e1d341f440ff862a0c4c25d405b8716016c06b814301fe27e43a589f1071e0e4427485e51a6e35ec50540ff80b6035c0a980ff071e0e4469b81410bca301c0948153180e153c06b414181ae1d1c2a787e682531fa43f984e91af503fe0a0805b01ae04d40a983f5017e115424785f316f21a8435186ad02e2181c218842f02b612dc1e784f3080e04a4011801f01fd04a61d38537076e19bc33a86bf0b76147c2d781290bd9050603880d70e92153c3f6838f072234dc0a0846b07d2281a0a0c0710e92054c1fa80d7028226a42a787ed071627bc14f81431406016c4fb80bf03162de4356866b0c0e) (q (ReplayFast.packedGroup 6 0x30c0b680dd16f22d5c3bd847d0f1d141e223850685bf1c1c1b48cb90e0e0cd41d483bf0e2a14b4295852702e61c5c38c858715de128400d82930e0904a616f84d102521d322a7c4810a190b7e1d483bf0f1901d616f86f900ea1dbc1d48cb90f12135470286bd077e1d8c389874902521e1a16fc75d00eb01d41c4875480eb01d465c878880eb0054296830f05be1d24703878700120e1c3b182d500ea1be40a3813916e501d61c387631c0e1e1c1c58c070e2605240c4861715de1e2c22f846508d61e043bc80750dcd14de296852709c714ac0b944e18bc2017a080c1010a21128e2c1852e8863088c70c43e781d62b0a1c2ce190ba90cc6232844d13a50cae6dd81d286372b740fb8c02858f053416a831a858703541fa428f866a04e46c042379022163a00dccb90035073e0ab8325070a33da0b6c0c31cfa35bc61f408995a218ac5e1404597ce23f45f7401b8112006c1c08089065608dc0e7801b070e0e2c1c4816d09fe13340228585074a0b1c16184731bea0a3c1f38331105e22ac03387b087cf022400d8045074a073c3938d3d17f90cc60ec83e70f360cc45e143e783b23a3c5e1833110a10a3e4b088a31092259c5ca87ce846f022434f801a839f022400d869f0112006c1c3838b07120cac02281cf1142228c452882f05aa04e41968e9e839f05b4044801b070e0cac11b81cf127e21140c48983129624f211bc3870712258442481891306252c4a741cf81120cac0e7801b02da260c2a2814f070e133461882370e5a25cc2df897c846f260c1c085450b6a053c0c481690c2e18642358caf1ac604d40d485db19c202d41ba87cc839f05b4195808900361a7c1c588b3070e25e40c488591306252c4af408982da1794251823711660e444b78045039e0e3c1478e0910b20cbc2eb894d072a03444af80891bee2cd4239428f8bca25e44b780450956257c16a832917cd08de251816d0bca0cac4a6873b099a011411b85b50b8616fc4af897d0a12267442c8e790972111c2aa8ca3132d08de0b6832b0946179426680451c12216411b838d12f204a44af423783560e5441c8392839f05b42f284a30faa0e5419584ff008a2534166869b046e26742ca81cf0bb2175c70484e70ac221644c786b508ce016435286770c260f9c5f242378faa011422a80c51d062de445986a10d5a0e4431d81710c0e013c14784310206209c0eb83cd00aa11cc4c7857b046d128e0228da102da0cac26685931a7a1c9c35e8aef0e6a39e4381449b8a023a3a195c16d008a0cac6908e090bb22154273898b093626842c28593132614dc270899889370cac2f285c6865701142d785c30b7e17144ad89a10e6e17944be801b129226641c4838b070e114c4b584ab115e25d40a7818901961cbc59c8e811326262c27184e708fe1774195898082db05b41c8896d0716006c2d089770e7201144ae836906520b5424d84a30bc2175c2d98e70894701142d0816d07160e4400d896d12ba0ca43a182dd095614942948e090bae176442b84e70b4602242be449b9b6231f20b6c5a112ee22c40c487390bda170c2df874312fa266c065816d0a9e268c0dfc72f089212dc310416d8e7217b43a188b10b8616fc4be899b019617144cf85b512ba16844bb8189008a26542c289a30b76215c36981290296126c00d85eb035a0e2436886190c3625b416e8673195e184c19682d502da08b42518c81003e06fa2ddc585134617b42e185bf008a16ea2f6c5a1008a348470486d310ae17bc2e3c983003516862d088570e72011441c87ef0a8a268c2df85bb845a12e22d0c38700360e3c45883551072267c35b895c8a63003c00a815f1c1d114602c83cd018a114408186030861143e0a188fa86570b541958c7e893f30e45b0828718a10fbe0ec8373986630e41a68c368093125c24884f915fd011624f8473008a0d1419f84eb003601242728ccd1bea0b2435883ef0bca25744b683730e850fbe00d86b112be25344b7837383b22aa46008b8918720dec1c98e0107ea13242ad843f0b2d073e2e185bf1a5605cc39d404989d60cfc1a285a30baa01247028d3c80930e4c35e8d3c808b01142d1849f197201142e78c55003601242aa88390b420d241238391063a0c8424f84730d62173c2e9853d0afa163c6af86d3199a165c6da85ef15762a8c5588aaf0bca0bd46be40498b46143a022c49f197211cc19381cf008a0e3419d83910642006c1b980490b7616642c983ef0baa132c26e853110ae214c41785371cf114c62f785370b8e39e445488af114222ac02e85308b770124022833b00360e441c681cf19720c9c28785bb12ba126c4c689771162135c69745bb893e11cc19385e5131e22cc4cb805d0296140422c862e8093127c23980450676006c65c837305320c741c8838d039e0c9c2c285ed06ce01242ea85b30996137428785ef0bca16ec39d8e4e8bdf25744bb88b10252267a2ddc5e51ca2179425089a08a1f369442b4049893e073c2d08473063e33342878585008a0c842e185d10b7e30f42dd897d0ab601222f6c49f0b4211cc18f8ccd0b0a011419085e30ba230f42dd855b1a55011624f831f039e16842398349073e33342878083008a31542e280b51b8606a2022c045093e0d242edc9011305011624f85a108e60c7c1a48ccd0a1e0e2c2c98585130630ec1f7804502bd) (ReplayFast.packedGroup 6 0x30438f871d05e20b6c16e8d090956004400381250a9e16b41268b4d16b22d2c5a3823d047e076c0ee802506562d22012c539004a1482178c3891a6d079602281e5060e33dc35541e583ca011602282f117d21ab417c82fd176214745f642f185ce0bac17282e917f62ed428e8b76808b2fbc5f3804505de0bc45ba851d17e51ab65f38be905f62dca355c6ab17de2ed417f8b768d571aac5d9830516e91aae17c82fb16d90c1e47886ab060e0bf45d946ab97e60be45de45258a4a1f2c22f87c88a4b11ac230893483cb07947558ccf000e38620f2c03903ca14940e9447b88f62452353c18b04f2069234ec4770b2d1a6e0c58db8868334f46df406f868201bc0bd43bd9d42052c1de4697849211f4123819709f91a4e1c3824686bf0d7c357467f868606142eb467b8a6a080c64c46778a46163a2edca7b07622a322a0c5bf0b6500fe2c685da8033006401f43eb9a221cca1e3c3c719ce012a1e3c54107d6132426e83c7078205140da841c8ceb1554335457d8a8608842be46738992012e02586c08cdf1434335cd2b0bc50fe627383f88cc70b5402746038c062b8a329c203176918ee260863b1ae9193e003807e8c9b152431846499c621f5c15989ae8c7714fc2ee46038c06312a318c27f1642006a317c5e5009d18ae1a986530cc1181e57581fd18ed180e1018c028c03125c40a449389d6361a1ffc495092626121e5c491098612f41e583c100620ffa2f7c495092634a22f6c4c5097a060a2edc0310795159e29a81f50aa6159a2e3c5550b7505de0bb85bc803f0f8c00f45bb892a124c6c145af8b4e165a125c495092e092a2d4c02b0926125c0468e388b43124427e40db801e004c06d4561899e353a2a7c00d0022036a10ac21502bd0f661ec829f056627621ecc7df054220aa1b0c36107b109de13b82cc838b2d9c6318c49038a30aa286c0150b2632e429b8744899728340e1893a895316a46c9401f803e18c2033c50100cd106618e8418890b04147144245875a0912218c02f0861027604e840e88fb027412442d18b26005209bc4cf026d091672b8014835f2d3c1228bc882e3156425c415f808e37ba098c131199d056e223882482a71e9c3d5889308c6221a061cb0916160bac5834075819606c200accb9002a01d4702876680eb06bc061815302be0e3c00a80750a1614b4295852701ba1d7c2a7815a82bf00541c7876082a7373c0d780c30a9e236403a81530e220b4438741538a9e054c3bb84d311b211f403a41538a9e236403a8e070b32054c0b886a10a0e2de4269815e82a7153c3e88e3b0e7d037626987d102e21582061c1af0d7a132c007801301ba054c285801500ea0ea41d580c3090a139c2bb83fd00aa16841d483bf1c0a11543b0876516f21ab430384a90146161c39640c387520efc22a850d0b42030c5b58e050ec21d941d8875e8b43381438544cb8a160054296852b0a4e05cc702876886b7139c1fe41538dca054c3768075002a1b7c22383a9077e0f740048013107216d468e8e2d091d06be70280150a5a149c285852b0b0a056e0b9876882a714b429585270a1605ca094c5870035035e273834306b5005606b8153197204a403a80150ee61bf41c4838b0eb21c5c298814d0312139c3dd877c802b035c0738153025201d4004852b001e06bc280815b07120e2c6e781eb0a62132c273807d0d96005437a86f31d1e1bba00ac50100120054009800f1d061c24033870082b7115437b8ea10d4205c40ad80c50e7906be03a85a11d0606ba2d0c07508aa0e241c58dcf0a62132c2c2871108fb39e43a0415f8f1e153c3bd40d781ae054c65c815f0daa1bac26a847d064e0cec36d838b0dae14c40c484dd0d220f7223ec0d702be32e40a986d500ea11f41c586d688fb1bac296852b0a4e073c26a8d450db21b8c47780cb03d30f342268dd282bf035c0a98015001e0e244c181e90d7a057c61e40d7997204a4296852b0a4e1b842d0812908fa1dac0a986f700ea0ea43b683bf0ee2035c3a3447d825232e4296852b0a4e153c23e45618d42141a20ac52d0a56149c0e7c1730dd905b60cd84fc82a71a7c0a98415197204a403a86e102da06be35e870c82db1dcc22a83a90312053c30b87570ee1054e275812909260eac0a981af0ea1054e2758cb909260eac0a981af0a5a14ac29386810b5d054e2b08345082a32e403a8009002a004c00781cf0eb21b7422a8c0702a63514384816d0ea5073e1a284eb001214ac007815719fe32ec03f81e7039e06022b0ccb9069614b429585270ac216be0b9804e8ac30d1429680150a56003c0ab81e71be5105665c812900ea10541a281e8882b14b429585270ac21dcc22683a9077e1dc427f852d0a56149c0b98e450eda23cc156c405055a19ec20a45a182e639122b0c76b0d3a11f60b98774825332e423e85610252168437e447d8ac204a423e8cb90df9158635e85610b430eac24984eb035e0e542c1c34b0725158609486bd0dde01d41d48561077e1bec2668e790de5158603a845315de1bfa23ec153180d04a635e812885bf0ea41df878e82530b7c47780e30d4206240a58075075214b42958527197205cc1df8ad70252141c1d483bf08fa1e142b0878288fb0ea41df83ad08fa160c2c280b50f1e3a64213458387520efc37683dd0ac32bbc30b447d80ea004c00780e708aa))))) (q (q (q (ReplayFast.packedGroup 6 0x7c601782b681ef07c407b8c38841331cc2098c7481ef07c41048ae281eb03d45758b3701ee31d205bc631016e0ee400d440b80f6006a05ec5bf0bc500de1e48425006e383405e4251954e2acc1288a9a870b1514710407b84c62c5a016c02d00f507be0578d3f081501fe100831b156630e460a807f03dd08061008c391bba31da18dc6af063630e2105c5cf0bc508163588bdc8407081463b8c6f04162baa0ffc1ff182a2bac1018c7681d303a436542b78d860e12103c20715a505c66cb817103d5081e3298bf881df03bc23940f1840e2f72045c08b0c4503a60788b4301d22d9a078c0f701e22c020fccb67050e318a07dc0fb093d07de15b8c2a80ff174c0ba8daf00fd07c630381f903ee2bea0f7c1f103de31ba357c31b0d5e305236bc1730e491b56017821f0daa0e1226dcbb5178a07c45f743f389ba139c66e403d807a0fcc0b18cdf09b60e1236ac4e701051b4e25c88f504691b3616480b3059d1b2e57c8ac501da2b2223dc47b18851b265808b5d16d214d45ad46c18aa62f12316c603183e0ba45c2460385ce0bfc5cd4565981a300c1438b5a8aa72c5c5da85358aa614d42b2862d1bc507ce0f9860283eb334c0f141f383e607d40fe8adc83e730b457d81f318951afe1c6824c8d5f07cc57544738d5e2cda1f6c597081a0932040c00b000a02021dbc09d08e60fb207ac0f5076d1ae616f874f0dfe39dc38c467b85be1da43ba874f0dfe129438c4201840207bc0fc8c2c8403300c1008c4a8a2719ec28982af0536203a33dc7cb0cf624ba2b3c02f1d2a159a35bcc8518560bcc5d240118022090c30a46b59816388a22cc45919250c4606383f48507137c28c428181c20e3c65e40fb81f62d7c1408b5c81f70a0c18840f581f603d45a146b3846215746c74207840e2d521f1c3e318e519163ee87748acf38642eb407b9b1601ea29dc09700950ede56280f915a903be0778ac501d62b22077c0ef01ea2c0203fc07f010613ac3664209841207dc625420781de2b4a102c20715f6081464642078412081c57941ff83fe2b741048c2c83ff08040ff8afa86370c6c0ff81ef15c500a629d8029076e1acc2b3453384d21a5a133c267182d147e2758c41090902960758644803b0074052851e87e70fcc66f415b82b6207a0e8c54904ea0742053c08701da0f7c2098533014d19e62a38aec8a270e5414c82ae83d307a41978678851f1344147445b8a2629dc22d8a7e8c6f221c447887e87db18dc12641cd9c020e4c6038c5882f70fb40e6803902f51ac66178b16854326b41508a0c8d5f2bac0748b608d23093c1288255176a338c58b456f994215bc717467b853e24320bfc50102fd12a608784a88a3f007433d44f38b22164c00a8d2a89d313a428f44178a06105a0bcc17909e518d62688690845b14f411641c180aa0702269c4770c690f9e56387d301de0f9a03ac4d300e90de61bc801a8d5b0aec00d46a392820efa30fcda7066a187a33cc33513b919c61ac8d3688d336242e284688c43273451281d9126515c622080148abf11fc73d44f58aee13d21cdc4c10ba9060e19e805e80a7014c1924155867a2272030c15500c2060a029c4c90abe014a137c26f048d054619f801509d615dc2e785711af2125416d800d02a225c2194cbef07362f720f4c867065221aa03ac0cb03d201d22fdc78512f917e629485968be7330c4ee45c1818a29ca2d6ca3b14a228ec51e8a3b089e29222b0c4e70ba9153e06a8ab48a7310140658621096e1cc20dfc0cb037d14862fc86788a3b163400d44e58aaa17721f4c3e9138512ae0b4823b0ce218621f4c5e513ad0bc613c82ca81270bc447083e914ba024c1c38a4081270bc447083e914ba1e0c04988851ab2382a049ccb91506135417888e103120fa452e83891446024c0a789cb0f0614745428c3114fa1654695898285e30bc41c58a5c85e30fa447082f10d762a0a178c4ab07d223843c185e5150a34f41c885930b22178c61d82f089570fa41c788e087d332e454184ab09ca22143c184eb0a42164c69e83e914fa176418e89cb1d46288a290ccb9150614763c18593068229f453889cb0196113451b44e58f060d045388cb91506052c2c98a7d1396032c2268a371cb912ae2f28a8488e70274605427f964209fc239447b98ba0a1c5b14479861631b2237cb25165d11a62c283bf007636fc4bd42f185b60bc21eac34307490ef6007852b03d50afe1d682be87732ed45e7825117b9026e124809b03490d3628185608657249c495892501ba248a18cc5c10bc50afe1d582bf00290c461428c3485fb0c0c5de42d7802e0b5c2d942f18bc2229a15fc47908810a265b78b7104aa2c0a11fc02f1bf633ac2eb423d84aa2e445cb82eb172507960f28b8d18be0bdc62b41e583ca2e3c1748c5a83cb0c0c1758b8a83bb2ca412a8c0e822b1a8c6eb4095876211642f94025870e0e2c1d083a3057a0afc15c829103ca24743e289030e42244444b81891c9a030430e86050c7e0e24487814f004a07740a2854f01c208f42fd8adf013e01540d481151236185c48c823f107a069463d83bd012a244c48a83d509ce11bc1dc423f83ca225c487814f1222062448d861712321c8418c4115822a13940a3423d88d211ac231891308f6246a0eecb5116a62d541a681db86220a22012c7c51206244444b8389121e) (ReplayFast.packedGroup 6 0x944047809d0b2e178c01a843f016e029e2e68672812f000413e809d012e08cc01a8485031616a426c40978b2e000404b827d014e10fc2bd820b045e00ac47a8aa10a3d029e04e8034812f000413e809d012e08cc0828034812f025c000409d8002108c13e809d0aaa16546f58232813b0004211809d1b26122c04880fb0a1a27142bd8d9e813b0004211827d022608cc04bc0b31ab500060f68001013a02a431880cf012e15542ca867703be0a0412780eb103e1f8405383cb076d025e05486310002034c65e8097071e035c713823281af16ec2cb843d0d69034e04e80348153027400080a90b2e15540ef80d30b1a0f3a069cde101a6371407040d381d603ec3f040a98a920274054858d0812167a054c595013a00d421f843d01a602a405882230a9902a604e85490b1e072c4bd80a881a7000404e8549006a15ec2e383c701530064335409d8002027431880cf090e122c2ca84350af615842f786b4813b00042a4809d0b1e108405485970912155405884e7044638ba054c5e30b2a10ec2f7869701f6143405e897c813b00042c6826b090e364c245859501f614342bd8d2b0ac1018e2ba8a7b150e11145454005831a13f2000c0e703da00040028631013a165c2aa823303be018c03b80cf015232f404b838f01c9033e318858d08fa006a054c5510cee0f8412780a90a6a1b2415a8c4b165610dc624409d800a18c4000859502ca00d4067843d197a332c68883630b1a162c2a085a112fa0f0400c4035875619aa002c001000a165c2aa81df013a034c2c6803519ad034e2cb85550246018c11185dd097a136466081b501c9027608e806b00ee335c5d0858d01f6273c4e989d901ba2722002c001006e165400280730f8202061d4866a80e7033c06a80d302ca16542a4858f19be072c00c8d2b12fa116c21c82d705b20e4a00cc52d02e61e1416f877f0f2a0ec422c40058756047469582270446175a000c0010c6200142cb8555046601dc241858d08361ad412f801a800b0004318859508e2059421a800501360f841df80730c62183411880111cda36ca008c58b1a560fac008845a800b1834119400181ce07b404080150b2e14a42a885550ab6035c208858d0842178c00d8ced19ae02740018005000e00bc19e85d11a2e092400080e5036e13245598a9b04aa2a3a000c0fb01e6000400c8255025d035e2a4848300ee181c05840818b2a11c421d8de1041100de0bf8081074600dc165827509b6009201bc081057205fc11f803703f207b41c38d4107460e241ca80d7017a0e141df858f0822108c20f82dd050a08d4743821f0b9e183c2208ba3025a11ec2b288f90c060724314860903a617a2096c12d17f22fdc5e28bb517ea0cc42cd8028850b0e2c0bf823f01020ae41d183850b1e108c12280bd030908fe0fc80810572006c1c38d4100f507e613e808105720f3a0e9c59b03f231220bfc08102fe0e8c15e838515c105fe040817f057a006c349807a82ff0af41608ccc810715546878597087e0fe2040c3d501021634041801b0772163466640f9816a18c2054c0a9166d027611f8e62810302041c380f907aa02740e9821f03be0804486893b108624b449a87cb09aa05fc1c5889e83a715541c582450cd503e604083d5013a03e40ef8201070e24b410f884312760e2c1c4889f009e24741968d65026a0dd207cc3870aaa356c68783ed016618c204ec3870a9233f46f0858f07160e2404e81df008239bc0e9890d1bfa03ea04ec389070e15540e98596810716343494081870e0a1410f83d50102027421084230106165c244852309ce38bc02086d501f2093413f4083884610ec656808301ee03bc3e180fb0b1a091a04ec21f090e27142ca838b071217542988d2a81030f54142821f070e0274238842308fe165c29183d1040209fc65e824d010204621e8c42307a102761ea8285070e188c2cb84830a46156c2b080b109ce1714020803d013a042465e827e813b10c4089827f013a2a8435a443187fa0f2408c403d89ce00f42188e2e8c470f541428595070e0e240e983a50c4615144c14623840206ec2e8898283a716542a481d3000e002416d897d1a5616ca142c5550b2e10ec142460d8b761ad2142c555070e171c711820981f619ba053c1df01f6024410485350d920a146258b2b014e3122303c0150b1e0e9c24185d10b8a058c2b7412f986a318400f8ae881db04bc16d408b98962da4632808b01d917fe13e82308ba7087403d45cf84fa08d401586d28b3f1834213858e800331dc5b4808700022da22b8c935127224c41e083b10a6911ce2738dad0a9a156c0dd43e397f216745ee401980320f8c57541df83be167c2cd8c7688b716cc65043a78ac2120a0efcc750b3a325a0dec97f08b506ee2ea85bf0dae34aa079cb2b168a2b1400f8b4081db30b40dd8c9481d703cc07580ec824f11cc59b4041840203dc011c02f03a500066258c95190e2e9c0de804103be0e9c01181270001006607b8c39166e31dc00c8aea8a6b2d046238c290a6a3252104c209166d127e13e811c87570eac1d6857081e703cc580447d88fa091c12f8cc881db2d840768c7481e72cdc0798b4288e7080461c8c150a6a31da209c6c117f103e610f8ea4815330541048b6118e600840dd85ff015103ae07c80eb16cd097e5538ab304be2a3a15bc6b9009d)) (q (ReplayFast.packedGroup 6 0xa4008800100960b34109858d138a1772025c011000203bc2ae8597014e02f414186310a92073c4be4029802200042ac8e7f042215ec31885c7009600d2010c011004200a4178800100220084014806d00a233f40ff80f103be1f2a028c4231d3627141e484911d120142014c001068600a4034407f8aba25f42d740298686000410b83a480430044000802900da01fc01082cb04ea081c012402181d2077c3e581ff040633cc0108ccc80ff0004008802900da01fc165858d1d362714040407f80020044014806d00fe139c041801b199a01a412f833b00a1020e000858d1d3602061d4855d1b3d01fe24580690b1a0cec66681f50c6101b61c4851a805300440008343005201a62ae802307120ef2014c559042e08442bd86310b76012c1d580288097122c2c686968087056c41540418846122a008c0110b4e0102008c041002200042ae85a51a3e0482020c011000215742cb81e7001e01042ae831f004501062ae8d0f08ee00d2010c33b1cde000c6fc401180220b140008213042e15742cb802108e2102474384408043004415d809c80272d046148c95004231ca008c0110002169400982190241004e00885a30002004c359804100360a0c1dc4041871a00042ae82bf094612540598e230c61004e00080110b4a004a010c0211b29004e107849e8023000400980410506157419e83bd0021010602080010aba165c02180b71a75010e2a4820f04fa396c2c74041800202cc318820f0231004e000855d00820a0c171802b001e004c35f81ea80830e14000855d0b2e059401e852d07520eac286817308e22d942fd82df07621dfa01ec001006f1574335402b9a56116a014c0bd1a5619fa011cd2b0bad0006000801d8b220b4433540018002007467e80370d9a008c0158201007a37b40ef85130f9624ec61c8c1518ea31dc2308467005214942128c728057008c01b8001003a1b342aa8d0f09ce165c015808d0096171c6da402b812233f401e80fb06360abc015807e804700dc000801d0d9a33f40118201007a04240ef8725194e19aa01ec09101f6243448585e51211008e000801d004600f40828083007f12d41e4403d8aaa14f400e8023075602f429740238a7a108c652401d800200dc01182cf0046000401b82c904ea163400e810f021600fc0f98473007a3a4461d8c19195629d46fe85c5039a051a01ec0010b1616342ca81bb09ba0f0400c803c807f042c0878001006e0b2404183a90aaa00f66958c18803b010401e83ab000200dc01182c90b1a039c01a855b0b2a007401f83e1077e30ec0568cab00d2370a01fc4e70ac20fdc2e2803e803b008c0008037059200d42ca858d04ea09a412781f308e6178c2e289530ae2022c0de8b4316ce2be461580870039010601e83ab0ce900f60118001006e0b2408b803d0b1a01042ca8483074e139c7178cb7195501060118001006e0b2413a8117007a07cc2c5858d049e165c0dd847709ba15c40b985bf183100f62aa869d1a1d008e0118001006e025c01e80991b2601b4127804103be144c0938081008607c2040c0f501ee1f2a020c5551a1e171c2cb84e7087e36d41e383f90a7606dc318814502ea159a01ecd1b0002025c011803d010203ac0ef80410f9502060008487138a165402081ba807b155401a8001012e171c2aa8023090e10d433786b501f5008e0008097007a008c036cccb0c9a163a011c0230002025c01e806d049e020402181f10402023a040c023024501b604c8d0f1ab6171c040806d0d6a39ba040c5550102020a01ec11f0047000404b8023087604342cb84830a46155405884e70ac203dc01e8e2f0b8a09fc6808cbd071e37f204bc58d199a033a011cd3b0002025c127858b014a008c2cb8483074e02c401e83b7008209fa011c001012e093c052858b086a026c35a80230c61026e2c58001012e03dc04d40a595562a445598a8f15821674052409b8b2a10d40dd84bd0d6a19ac0048e6e812f15546878477002a19aa047c3e30825000601b8001012e09e404781070599023e01b8001012e09e404781110599023e000809704ce026c2088425011e034a04dc2790139025e00081ed006e025c04d80d7059a093c13a858d09522fdc5fc8bc50b36154a06bc0010576006c04d8de70ba6000415d809b0216025c1e782348137025c00081ed006e026c166824f04d209d42c6858b01ae038411483ab0bba175c05884b909ba16fc4be860f08ba2e9461581c505fe322a070c001006e026c1668275012e08d419e8dcd1b8a0e4a06bc001006e026c166858d012e122c06b82290161035e000803701360b342c684870b2a025c053c58d09163a6c2b083a90b7e328204dc0010576006c05381d1013601ea053c11b0002029c5508532814f025c00081170576029c11b84110842034e5aa8bf9179e2f145698bf5050e007a053c001057611c4000809d9a36101a04bc001012e15542d7808f087e178c0d2818f09f2029a04bc001011e379c11082bb0815023e00085550b5e00dc04782cd0b1a00d42bd848a811f155415d8d5b08e200d2000c001013a023c2aa859503be024404b80fb1d5a02a6082867c812f27644e985ff068e329c43189af0bc61f842da85c508aa39cc4eb408f813a000413e80970b1a006c04882511a2a023c119803503161212047c0970002163400d827d0122) (q (ReplayFast.packedGroup 6 0x231a053c86907121fcc04c89e9009e05a430d861309da24741a189e9009e05a430e863f004a0e046d883a5052226bc1238d7d01822f340ed8bca813302641c389f481330264053886881330d5450580990fe620e473285b5065e02dc7298d6a816f02643f9837b013623fa053c39501321fcc0d5809c81330d545058015107237a42df85c30105018600a84eb014e0e041a280610132032470f40a780e2027600a84eb18b215cc1c98a751c260272016c36d0001005600a82d1016e034c70286bd0cf5005600a802d05a2149c012858e802b0b4405b852d0a56149c00a86ff197205ca00accb90a6e10540538795017611842338785002a1dfa05dc53705be14dc3ca8b790d42038c702876911de1af438c4015802a0ea41d680bb1a61029e70380b71cda033c00d80a701a61bfc3c7874f02720b345b840d38a4e32e429684e2819f00940678ddb08461af412240cf870202dc1d483bf1cda06a205bc69f0eb902ce1cc800081630a4c056c383003502ae6088c1b05ee2dfa053c64505560aa437040a5979e1a445ee409d833e02d42f1812b09e6163a04dc191094d02661a280aa80ff01fc5ba407b85ea2eca033c2631bb201ea012c025057a019a046c19704860d92020c88b01962182016c3a9198a0052012c587004a0dfc3538066804b0e241c3869f19720dfc0208db10a82019c15c8275011a260c2e285c3005a39b46c581e3004a0262046c06704f232aa012c0770b1a122c020807706fe25f42aa845d004a2bf40e0808d03f62b9204cc5c30b6a32840b982b70f29019e1bf806680d32e6403482fb05ca2e0204bc0c104e1023e2da8080811b311464881fd15e9022e2b685dc810f139c6e8407789ce39a2012c02500cf0e94020c38706fa010415e80b31b922b9c0c68345068630642e285bd00ed01061c585870081015e28084ff012501061a2837d070e0e242c68983074602b42da824d068632e42e285bf1b6237d402b80870116010402788cd117620cc73a88ca8083010446282d50135010602088970a4a226c739882c808301040338d91116d0106418883700820fba045c899011e20d2043c7b50f6e1ebc3df80a50f65015e1c483451306174429883431bea0e1c1be8db10b7e171465c80ad049a162c2da83a30b1a0c9c04c8057010e013c045808d0001022e04582a3120902366db8bd8810f0624043808d123624dc31a8840811b053c046837303b218844d6886113aa140c3634087829e06240b4861b01c6184c35080870a4a185c41f8ea10125021e0a78d9109da217c0a9861680af0e246fa80571d06021c4be8a1080af015c49540879d06021c04e8d911252133404b409d90ba31344de40999bea0f7404e80990fc61fe462687a0813306240a780990162029c3cc40b1989a185c3f9845f0fd5029e3d6879d014b0a741f7409d8fca1e8c62688008137162c47688e30e2e22e423182a318d625f424340998b1620ac3de86eb103a1f7c0c4814f0e5e25f44114097923e1f1c483849b1249023e46988c900ce234202bc9bf03da21d446980571001023604787df0562276202bc05705360304567808d169d023e14d829d105502367528e2681170a7415887d8801b33dc667800d0301021e4be89e2801b0034327408392fa281a040c82919620d3203fc30116d9013627584f30b26176402685d4800711ac001407d88aa299a03bcc89023101ce27385d90baa15ec1a4404780e6117c02340739112114c441404185460102036c38f048d01ae1d5865e80570dac0154019888a0062031c1bd00c5001624b800480d30be4301405f89ce157a028ce050fdd01362b4815080972ccc0ee4047888e2232020c2b1107500fe18a828a807b17842c08d54806f137c1c940359c2e030471b402b854a0ce409e40299ada165a011c2c3098e153a010c189037d00661d885030559004e26b852107c9004628b8515031617f2007c32f029a143a005c18b07ea06840ac85bc80133a9c5f6830b1761000e22f8806800300042d38008800300040018cfb0002002c0f080090426003c0018241009a175c0b883850b7e01fc0b9838d072219ea007c389001700046838002801300040048cfb00050026000800300220024279805e8013000400780090002003c10c821b0bae083c0f6800301ce002c086810500ee01ac66583a503be0ca41278a5b17f2177426e884d14d6004c1da83b307be07dc63a400f801e00040018011867a341a007c00300223414007800106460e442a080db1cd500460008211001e0e9413e800300020814194880f1bca077a007c385000600040078d050472078407f838d197a18c408480b70cf20c8c6ad80190055003e1d28001042217741f98001000609f42ae8de50b2e1f04039400b820a083c31840038002000c10a80010006057c000800300220026023821b043205c42eb820f0aba1acc69580ff001201f2001c0110002003c2c285870042000c6ff8dee8007003c2d38021001e00046f785870006002c59382490c61008600785870b0a004400080211bb600da010c00f0b4e003c2bc8587000200841d5855d0046083419e85190c6100862d2800f800200846fa855d0b2e0c7c19181e7070a1504007897c804300841d5803c804300840148011084600fc74d4029802200042ac857b008200d2010c0010042157401a40218042) (ReplayFast.packedGroup 6 0xf6c041c08301a3164c2c2837b015a30ec279803d031e18542eb4073872201c403940cf82563aa2029c2c30b2a130407680f70a82033a006c1570d0213ac19f85dd092635141ff800d00a5032665c88c5070222f42f2805f021a16142c988bf11820374461409b852e0aa44d340838bca017a035c06b033e17846b0406b8d3601ac24086a280d7062c0d080c9036e0344082806b02360b146ef80c902ba19c42e480fb0221013e65c81e913e500460088047106e01d405680010a3a1aea008c047106e013c00886ba809f01d40908047106e0e2c43e807510ee218c0b4823b0722013c02f82d506a6196431f8001051a02fc1fa84c101da1504069407580ea011c41b838b10fa0dac1c7887680eb009443e8047106e0e3c0418876808f017c03a804f008e21f4012838710ee218c1b682d50955011e0238cb90059011e1ca8075035602dc44884cd0726218c1bd88390a8a16fc080888d01963a0c27787ad0136011a03ac05f071221f465c838d005a21dc431818906d206641938333108603fc4408075111a165407b85d90bc6175c25e80ad030a063c149823b1ada2f240cd857d00fd06661c68cb9071206ac00080ad052600dc11d8bcd17920cf40784197826a05c20cac36f06da28e2045c24f0115006e71e801a8247093c0914193849e0f3a046c08d00350096012801a806f093c01b406d849e01b20c7c24f1ab5044e089801a831b093c3494185849e0d7a0c0c24f035d05fe1278e4082f7093c66d4175849e101a0b9c24f0b5505c61bb801a82d3093c7084165849e18ca0afc24f1c29056e127824682b3093c6654153849e33b20a8c24f11fd05161278816827f093c672413384ea006a097c24f03a904b6139801a824f09e400d40f1849e0b22073c24f0595010e12782cc806b03c400d402d80be00d4012801b0702010c0168a5080870e1c01ac04311da00d41c78a508087039c536804314a2020e1b4805e806b017c01a808314d9039e0008035806a02b204bc5e1092502161b78e46806b017c536808511da00d40218392806b29b41b78121006902161c880e6806b29b4127863313b20dbc528823b012e027c4498157067e00d4415808512760b24265817b0666304a01ac1890069039e536824f0c6627641b7804f01ce224c24e80bf0242294411d82d506a6196431f828c82430dec00040e794da058409380b71519025e1c888ec8117039c1668bc8808706441bd88390002151402f836f0116006c18c858d071a013c09085a10202053c41584031516025c021873081170dec000836f0036384c1ca837b00020dbc00d858d151a20e42da8509112602cc4ec882b150e2a3441c85b501ee022c02781c70c3232bc1a68a7b00ee15ac274408b89d62a1c0ab833f1b2e022c03b8557059e0f042ed8400824312440c8837b107200041b7801b06ee16340908d0b0b2a0edc1b24127912605341878335027213440c5812d07b2354430986651c8e0d9c1b481a3024e2942096c9d9112604e40c587910f2604b4528836905aa3a44336801b04762a6c1a986570cb6192c328830d058e16e42db85cb0bce1b4427e85f10806177c2bf412d9a9a224c0a6830f066a04e40c58127907216d41bd8499112635c468583650492163469a8a86823b02e408e41238066066468a8624802b00540c94121802a38aa06cc01501b100f600a803c823b00540f74117802a0c42089c0150add044600a8d5480df0054037410d802a0d02085c0151a91031e00a80c68213005462c4107802a0612082c0150789040600a897c81f700546de40f7802a34aa07ac015196903ce00a8ca281e3005465040ef802a14ba00bc015002d011602283071a161aaa075ca5514b229942278a6c80ff01fc07582ff05f903ae5f9830b176501fe03f8b7a81b70794074830305ee036a074c23d018503965be8255160903860128cf881b72cec634404381c2036c021844b08aa2a1a021c04301c335cc070845308ae2072070cd73103211ac53f40db9516056c2308a8081af00540438d2a8097012c3138c1a81a71784067c01504f5032600a80d1032a04fa05dce91003502de6c484b503360262058ca9b1a8d029e04f80b10165027e19a83690279020e1b4800080d301a4316405f80be32e4506405f802a26bc05389f5010601c40c5838f072221a4027832f0132282c02f85951a56178c1b3838304de006c6be829315360e7401486691402163c3548dad105227f202fc083031602645058a070bf2204402f4099896a17141e183830d89017e00a80a713ea020c1c8838f05ba01c4434804f09aa13fc04c81351aa218443098caf0d4a36345bc8507075e11542268a010a5e1fcc02f89fc81330054041818b026602640c981a0813313fc05389f5010601c44348391009e0cbc26a89af0fe6192406284550202128404f83670351020e00a80a7118e02641c9808318b221a2041c015118e02644f48189014e27d428584d511de052c30d86130106000425a85e3072e0dac50585451a5616fc0b7801b0c2e25f42aa855b00aa1634221854d0ae9020e00a88c7014e27d404c89e9135e23bc30e863f0c3219540c4839306ce0e0c00d8d7d00560a4c1a9891d1c920a2c169833d0196075c2a083250c76020a053c69f014e0e2c4638099004a006c1c082470bc6151457081a919b2019a053c0a70716)))) (q (q (ReplayFast.packedGroup 6 0x1560c6802480a713cc6ae404f80a6013c5de805386020b9c5f6404f85d62ec2026c0e30d4218743438507095e35fa023cbcb05ea2f5a020c0ab00822e4417a8b9680830bcc23c400980121c8c5bd4013897a004a01fc18b034100de5f9807b17cd00c65ff8bf106022ee2015c35d1811009e5dc8beb05ea2ffa011c02300fa203a011c02314ca115c406402388d6114c4044017805a386c5304015997203ac0068015005a237c22688e8802b32e400b8015089e237200bc46508a6236a00accb911ce0034532400f82fa02a40d0400d802e00542ca8593001e1794006800b197202dc07b8493008e129405389d6802b005c01184f30b22168c00a810a8047003c2f2800d03560e5400580b70046274c1f48e83094a1f8404e8010804702b400785e5001a06240d58395001608ec1498e49013e03040658011013a209200bc1ab072a160c006400f815a32e4011802d055200ac0078027001a06241a581ab072a218411d80b7006e005c056823b19720d9c2ca80f7006219641a982d30a8203cc077818f070a151c2b0833d10fe18dc420856318cd00c62ca80f70476002c65c83670c7218fc1328e8b051a070c3d580bf10820cf42ec85d7097e2ad40c74023805602b40078027001a32e4011859310c208ec0c4801791160104146863d0c821954693814109e2005a011ccb9054a008c420402b815a003c006800b1972027c252802b00620aa449b80230059005600a85b2801f009c006800f001632e4435809f094a28b4018ccb9015a11a40b24027801a0d2c0d58395012e0e4a00bc0cb035a0a3425b86410bee10ca006c37b001e00340138017009a18ba006c027002e06ac0068395013900362498d970a7e179400688030b7e04047418a4a804f32e40078a130212005e0058cb906f6005c43a833502960d9c05689bf05260e74330866501c6184c72e828f149229342c980b6802f17941bd800b06ce005c43b8335015a02dc52789c1051e0a4c0a1401786f606ac1ca8593021a161400b8031004e21cc43780dd10e100c64dc89bb01ba26da013c14b00160ccc1bd836705320e7430f86610cca061c0718613078639741478a46802f164c65c84f3021a16141c981830655005618e85d6801f0dec18781ab072a0e4a005ccb9002e002c193800f10ce1784704400b8016017c00b8cb9001e219c1bd804c8017005c65c800f10ce002c462838113e60d9c00a837b00c2279c3f88189096203044d6400f802e32e400588c5070227cc0078161009e0d9c1bd80ad13ce04f414989ac801f003c00b8cb9001623141c089f3135a0d9c150837b13ce23bc09e8189015a186430e8327189e195431f83530516392416981d7019615041928a050c760402007c00f002e32e400588c5070227cc1b3837b015a279c015813d12360c9c270400f9972005c1c089f3015a0a9448d833d001d005665c8017070227cc15480ac801f005c65c838113e60aa4270805e801702b465c8017070227cc038886700161fc41c8804f13ba05341b3800f002a28144d6829f073a199430988fb13f6139c3338605017e009c2cc84750aee13d469c803100aa03640b380fd020605bc09280a3014211b4268813b0c161a32013ccb9002e0e044f9800b0fe2003c4d6829f017e010c1bd8c4f0301008e2f08182802b32e400b838113e602b400587f1002a017c159837b001e0564627808a802b0dec1c88429001e002c06f82db0079004e2f085d4801f005c65c800f07222772007c0ad002e32e4009838113e601c4433800b0fe20d9c153800f021a27ea009c367002e32e41c089f300e2219c00587f100be0acc1fa815d009e0e7433286130316005400980551b45005600a80b9015e045a00ac38100160dec13680ad0086009a009c01719720e0400587f104ee0f9a005c18b00e2008c1fa8dcb098a005400980990342002c27e8d71023610d420d840e80270e0465c801700e2008c1fa815d009e372c00a814910ce1614035859313fe2824502803f090227ec1d8801300aa017408c82c5123500fe1c08017009e32e408f811b058a01544d683490be60222011c02301aa033401f4023802e32e41c089f301aa0a84011403f871e32e400b818b015a056c62780b080470e3c00b8cb9140a26b405f818b00be02b40ad8c4f036e2a6c14684fd0b2e190420180870bee27ec227842e802f0dec0418381007e219406980230312013402f80b713e2005c27f84cd0c2e14440a786a113b6038c24981b1134e170c2df80cb020227ba00bc3810106114c00b89ee807f0e0404189a70046052c26a838101a60624041803f00be30c44f780170c2e02dc4f840178702020c221846508be11ac4f589ed0fce139c20484d3081a00141eb83bb002d00fe2c98585021a27bc4f680dd13d5008e1c08083004627ac06485e100e5008e02b805f01060324038886509aa02b4062818b01a614141b3805313da008c4f783cd072201b405b89a713b627c411d814d091a2a6c27e840308561a0c342868b0caa12ec321809b007e0d4a029c07101ba27bc161815d00a5015e04180c900e22194062818b00d6164c2c289f113de27b402b8447080a04344f584170229031605680c90702020c038886503161f9c069815b134e08ec14a8a9b09fa03b402f804308d6314c0c08435018a27ba076c593021a27bc22889ea81a7) (ReplayFast.packedGroup 6 0x139407b40318052380c024803100160d1c16786cd006e0272024c029000203dc504859518760da4526838d0322011e68b800c806300a42da80010062221c4ff83690a12290c1c788e28063133c01485b5005a010c1a681370d3217d40188e9d1b02011c02e839102a900c601480311115011e2678e9d02d636042d880590292233451482c30ff100ee01f80170073120c5f040318b2a03da004c029004a04c40044007892e00e4300800702f2007a00bc59501ee00a2001c00b00020c9c01485b50a8a000c01880b70b7e17a453581010d9e005c32e8371069600ec02388d7067e3134008403b805215142df810118760d2c66783910cc600f2018c00b02a20652001c0290a8a3aa4001802b8052174407b855b001e0cfc19080310991003e01485450b7e040461d80471a2e015c015400380160e3c1c880bb001e00ec00180b7143600f2023c00b0725003e005848d007600a42a285b5000202ec00780030b7e00f45078a1702020bbc1a783511432358c27b868e801f002c01d80290a8a16d400080bb001e000c2df803d02020bbc16a8a351ac626d434a8687146610142e0403d8176062c01485450b7e04042438abf09fa1ea401e404581020c2404a402b80520e340c88a751a2e00aa005c3870015001e00380788087001c0304041800e01b201fc007016500f600384fa8077001c6d84037800e3712018c007009100be0038afe8057001c6994029800e178a013c0070349009600381a68047001c0d14015800e06a2006c00706c9002e003800b0c8e038402a400b8016001c03680248017020c002c0070a3a0224003800d0b0a002c28e80e707460e241c38db100aa107c00280230092005409180688047001c05c80af00de01942f68122802b001c00683a300aa108c2c485e31972147403d8007017a03dc03b810100f9002e003800d002a0e8c28e8cb905820e24005801d00ce108c03d859b00e602f41164015800e03e2006c0070a3a0224003851d001a02d4033400d8b0a204a005c00700890026003804b0d6d00060008007870202b4004835704fa00fc05685e100120cdc003800b001a33c4106804101320c5a006c3590c29002e00480ad07e20d5c06885e1095a0cdc01780070a9209f400a8027001602341ac81451d520b841c885f908121f04213828900a60054005800d1ad20f9a00ac009025a33c410e81730bc2175a006c00d07b9004e06e8a628013009c00a80ad0012067c1b0400980620dec01b800900260c7416e824b005614a40144013801202b42f08015004e002c2a0802301e6067468a85550025002601880ad06f600dc2f0800b02be106400440378b26161401e8c3b0c2900562d38031015a0e7c078822b0bc20e6c2b0833d00860dec00a8392806302b4018800b033e178403f4031804e0d842d38030802b062c04283f50586068408780148063178400585d70aaa171c0c78597081205b403f4027815a178441c815a803f051c0bb803b06b5005603886ad0742067c0cd815b001632e414880270b5a018c00a84110062150401b804f020e08a41098013012e1074023823b04b21a245dd801f1595011e0238bac80630e443384027801600c4013833d0ce101c61d080f10159014e2f080ad00a6124c27585d502563aa42e3855501e61504015802880a713ac029406580ca01c203ec07d0039026619e8cd4812f2eac5e082f5178d02160c581b90085012e0258b9d060a3082025c2ef05da2e1a020c22502f5008e025804108de0bd417b80e4801b04e4006400f8fea32e4406808b07ba133404b880f01321ff43ed8393001e178c056826f0109003e0c58097197220342da85c30b7e04040118e73091e003409a84eb1c02003c24e4099997220341c788390f721f6c2e185bf029e30c40808808812f32e440685850b260434403880901ba2012045c469016d021611d808a80d301a45cc407980f2021454a83051549021617782ed152501e655e8aa705e62a5a006c0970f4a01e43cf836f001a32e4000400d812e1e9403c879f06de0dec00687a30f2e0e443ce87a104760a4c04282d50c55025e03c83870f4632e41c0800106da1e7a03cc0250f4a04a40088cb90bca1eaa01cc0790072124428e816280f30fc401cc079005e0cdc01c4079897a130c2e383fc807309f427c8039015a069a01cc495098612f401c807907fa33bc2a1812f022501e624b84910072051c13e84f900f205fc05681a480ab009402a806681070154041408d81b60794074808d04aa31b41748c70811b036c04b8b3e81070e0404680250352020c0a985e281070234041409781b6030c1748b3c809f2c7c58682f5162500de0278036811b02341d1809107020224012408d93060e041d2854502ea0092045c08b00862f22045c293052e203a044c06b014901ce0398bf88107019c012407d80fa113c2328a0480fb27ec22989f680f72f4c5fb8257177101c608e807080e70c4c5ea8b1d04ae33f45dd407181ea0692036c27d032501ae035826104ba094c5d6827d161d01ae5e4825b04ae2c4413e8bae80bf32e44d6805f00d6269a02fc05f071622d202fc05f09e6260a02fc387134a062402f800b0d3e216c0a584b5130602f44d585c30202185c22989a880d7179400ec05f00160072026c405088e032c02681b3096612dc2164061872e000202bc3790119)) (q (ReplayFast.packedGroup 4 0x16d4045800f1d060054026844707d227043f08197091d00561e9856b0b8616fc080808b148a207c61d84e9003e05c2007c5b51512292c62684e900e9000e00580290a8a003c004808b002e16fc7548035187615ac03b83d3000627c44f689ef0056016c00f8e3f0029004e0c58023006e00cc27380290176006c2e285bf0a96031c08b8035010e16a42b583fa801f002c014854514be00b400480010116005c2df80f70bd63aa453289f3045a01dc1e986cf1876112432e837106960b8400380d70642003c50e82d50079002600580090116004c52f8a6914b2005c00c8a648027002c004802514a6022c01485b50062004c04989ed00060124739887a8063002c01485b500120094529808b14ae27ac00180491ce621e2009c00b002e022c0048013011e00a2012c00b011600245358a5b14c2005c00c8a668013000400480250bca022c00b801d06d200c452289cf01262a041c784cd1cf22392018c369006229e451f89c9009a0e3c46f403181ba01145444009804a022c0044025802e018a004c031026a00ec01485450b7e3aa46a68101024e04cc24180250012061c0c589ad13fe281429c88c4806300fc000803113f600a407b83690b2a28f401c8c3b071a064470180468063010c01d80290a8a00c42df810109062fc2024c02909d6) (q (ReplayFast.packedGroup 3 0x665c8001000604a40ad85a700d5001665c8003800614740018029001206441c68007000a04fc006400982b6010400240078122009a001c00909ce033c0058003001e00b402180090002004404580290b6a16fc07b822d00ee0f4c0098369000e293452180d70a06052470086c710e9004e00b89ff140a017c4f3801300422312008c00906aa20e42df80350ad601dc2748191002e30ec017400f801e0024273812b1d52004a007c0090006010c00080290bca00741b4836f0b8616fc08085b5011600d42b58077001e23ac47288d511d2111c2748e730021003e00585bf0bca00741b785c3006a01dc2b583690202) (ReplayFast.packedGroup 0 0x80510009))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok19455 : (runProg 6 (evenMask 217) (s19455,get4 s19455 0) p19455).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H2_R1_H3_R1_H4_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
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
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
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
  have Z247 := (m.sepC 5 (by decide))
  have Z259 := (m.upC 5 0 [7, 1, 21] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z275 := (m.upC 5 1 [4, 7, 13] (by decide))
  have Z281 := (m.upC 5 1 [4, 13, 21] (by decide))
  have Z282 := (m.upC 5 1 [4, 13, 37] (by decide))
  have Z284 := (m.upC 5 1 [7, 1, 13] (by decide))
  have Z287 := (m.upC 5 1 [7, 13, 21] (by decide))
  have Z288 := (m.upC 5 1 [7, 13, 37] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z291 := (m.upC 5 1 [1, 13, 37] (by decide))
  have Z293 := (m.upC 5 1 [13, 21, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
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
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z463 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z486 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z492 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z498 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z556 := (m.upC 10 1 [14, 2, 42] (by decide))
  have Z557 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z565 := (m.sepC 11 (by decide))
  have Z573 := (m.upC 11 0 [10, 3, 27] (by decide))
  have Z579 := (m.upC 11 0 [9, 3, 27] (by decide))
  have Z586 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z587 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z588 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z590 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z591 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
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
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z671 := (m.sepC 13 (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z705 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z714 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z719 := (m.lowC 13 1 [12, 15, 9, 5, 45] (by decide))
  have Z720 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z721 := (m.lowC 13 1 [12, 15, 5, 29, 45] (by decide))
  have Z722 := (m.lowC 13 1 [12, 9, 5, 29, 45] (by decide))
  have Z723 := (m.lowC 13 1 [15, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z746 := (m.lowC 14 0 [15, 12, 10, 6, 46] (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z748 := (m.lowC 14 0 [15, 12, 6, 30, 46] (by decide))
  have Z749 := (m.lowC 14 0 [15, 10, 6, 30, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z840 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z846 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z849 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z894 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z971 := (m.upC 18 1 [19, 26, 50] (by decide))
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
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z996 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z998 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1002 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1006 := (m.upC 19 0 [23, 27, 3] (by decide))
  have Z1007 := (m.upC 19 0 [23, 27, 51] (by decide))
  have Z1008 := (m.upC 19 0 [23, 3, 51] (by decide))
  have Z1009 := (m.upC 19 0 [27, 3, 51] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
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
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1037 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1039 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1040 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1041 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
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
  have Z1117 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1169 := (m.lowC 22 0 [23, 20, 18, 30, 6] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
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
  have Z1215 := (m.upC 23 0 [21, 31, 7] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1218 := (m.upC 23 0 [19, 31, 7] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1242 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1245 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1246 := (m.upC 23 1 [19, 7, 55] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1374 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1414 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1416 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1419 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1421 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1424 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1425 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1427 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1430 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1446 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1448 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1457 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1459 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1473 := (m.upC 28 0 [29, 24, 60] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1517 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1520 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1521 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1530 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1543 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1553 := (m.upC 29 1 [28, 21, 13] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1555 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1559 := (m.upC 29 1 [31, 21, 13] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1561 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1565 := (m.upC 29 1 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1608 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1638 := (m.upC 31 0 [29, 27, 63] (by decide))
  have Z1640 := (m.upC 31 0 [29, 23, 63] (by decide))
  have Z1643 := (m.upC 31 0 [27, 23, 63] (by decide))
  have Z1646 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1677 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1745 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1746 := (m.upC 33 0 [35, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.sepC 34 (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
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
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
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
  have Z2070 := (m.lowC 39 0 [38, 37, 35, 47, 55] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2081 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2085 := (m.upC 39 1 [38, 55, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2087 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2094 := (m.upC 39 1 [35, 55, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2097 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2212 := (m.upC 42 0 [43, 34] (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2232 := (m.upC 42 1 [40, 34] (by decide))
  have Z2234 := (m.upC 42 1 [40, 10] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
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
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2274 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2301 := (m.upC 44 0 [45, 12] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2449 := (m.upC 47 0 [45, 39, 63] (by decide))
  have Z2452 := (m.upC 47 0 [43, 39, 63] (by decide))
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2503 := (m.upC 48 0 [56, 16] (by decide))
  have Z2505 := (m.lowC 48 0 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2506 := (m.upC 48 1 [49, 50] (by decide))
  have Z2508 := (m.upC 48 1 [49, 56] (by decide))
  have Z2509 := (m.upC 48 1 [49, 32] (by decide))
  have Z2512 := (m.upC 48 1 [50, 56] (by decide))
  have Z2513 := (m.upC 48 1 [50, 32] (by decide))
  have Z2518 := (m.upC 48 1 [56, 32] (by decide))
  have Z2521 := (m.lowC 48 1 [49, 50, 52, 56, 32, 16] (by decide))
  have Z2522 := (m.sepC 49 (by decide))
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
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2650 := (m.lowC 51 0 [50, 49, 55, 59, 19] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2659 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2663 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2665 := (m.upC 51 1 [49, 55, 59] (by decide))
  have Z2669 := (m.upC 51 1 [49, 59, 19] (by decide))
  have Z2670 := (m.upC 51 1 [49, 35, 19] (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2672 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2705 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2771 := (m.upC 53 1 [55, 49, 61] (by decide))
  have Z2773 := (m.upC 53 1 [55, 49, 21] (by decide))
  have Z2774 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2775 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2818 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2821 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2867 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2869 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2870 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2876 := (m.upC 55 1 [54, 39, 23] (by decide))
  have Z2879 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2956 := (m.upC 57 0 [56, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z3019 := (m.upC 58 0 [50, 42, 26] (by decide))
  have Z3031 := (m.upC 58 1 [59, 62, 42] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3285 := (m.lowC 63 0 [62, 61, 59, 55, 47] (by decide))
  have Z3286 := (m.lowC 63 0 [62, 61, 59, 55, 31] (by decide))
  have Z3287 := (m.lowC 63 0 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3392 := (m.bitC 7 0 (by decide))
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3399 := (m.bitC 7 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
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
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3538 := (m.bitC 22 1 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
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
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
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
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3888 := (m.bitC 63 1 (by decide))
  have Z3889 := (m.bitC 63 2 (by decide))
  have Z3890 := (m.bitC 63 3 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4016 := (m.poolC true [7, 35] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4024 := (m.poolC true [7, 38] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4036 := (m.poolC true [7, 55] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4104 := (m.poolC true [11, 47] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4224 := (m.poolC true [14, 37] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4261 := (m.poolC true [19, 25] [16] 0 0 (by decide))
  have Z4263 := (m.poolC true [19, 25] [32] 0 0 (by decide))
  have Z4264 := (m.poolC true [19, 25] [32] 0 1 (by decide))
  have Z4296 := (m.poolC true [19, 47] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4316 := (m.poolC true [21, 22] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4324 := (m.poolC true [21, 26] [32] 0 1 (by decide))
  have Z4328 := (m.poolC true [21, 28] [32] 0 1 (by decide))
  have Z4329 := (m.poolC true [21, 31] [16] 0 0 (by decide))
  have Z4331 := (m.poolC true [21, 31] [32] 0 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4344 := (m.poolC true [21, 38] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4352 := (m.poolC true [21, 47] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4388 := (m.poolC true [22, 35] [32] 0 1 (by decide))
  have Z4392 := (m.poolC true [22, 37] [32] 0 1 (by decide))
  have Z4404 := (m.poolC true [22, 47] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4444 := (m.poolC true [25, 38] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4452 := (m.poolC true [25, 47] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4488 := (m.poolC true [26, 38] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4496 := (m.poolC true [26, 47] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4528 := (m.poolC true [28, 38] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4536 := (m.poolC true [28, 47] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4592 := (m.poolC true [35, 37] [32] 0 1 (by decide))
  have Z4596 := (m.poolC true [35, 38] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4604 := (m.poolC true [35, 47] [32] 0 1 (by decide))
  have Z4608 := (m.poolC true [35, 55] [32] 0 1 (by decide))
  have Z4624 := (m.poolC true [37, 38] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4656 := (m.poolC true [38, 47] [32] 0 1 (by decide))
  have Z4660 := (m.poolC true [38, 55] [32] 0 1 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4693 := (m.poolC true [47, 55] [16] 0 0 (by decide))
  have Z4695 := (m.poolC true [47, 55] [32] 0 0 (by decide))
  have Z4696 := (m.poolC true [47, 55] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4746 := (m.poolC true [7, 11, 47] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4779 := (m.poolC true [7, 14, 47] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4821 := (m.poolC true [7, 22, 47] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4829 := (m.poolC true [7, 25, 35] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4833 := (m.poolC true [7, 25, 47] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4844 := (m.poolC true [7, 26, 47] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4877 := (m.poolC true [7, 37, 41] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4883 := (m.poolC true [7, 38, 41] [] 0 0 (by decide))
  have Z4884 := (m.poolC true [7, 38, 47] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4889 := (m.poolC true [7, 41, 47] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4952 := (m.poolC true [11, 21, 22] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4957 := (m.poolC true [11, 21, 35] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4959 := (m.poolC true [11, 21, 38] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4961 := (m.poolC true [11, 21, 47] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4974 := (m.poolC true [11, 22, 47] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4986 := (m.poolC true [11, 25, 47] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4997 := (m.poolC true [11, 26, 47] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5024 := (m.poolC true [11, 35, 47] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5029 := (m.poolC true [11, 37, 38] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5037 := (m.poolC true [11, 38, 47] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5042 := (m.poolC true [11, 41, 47] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5047 := (m.poolC true [11, 47, 55] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5202 := (m.poolC true [14, 19, 41] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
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
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5227 := (m.poolC true [14, 22, 37] [] 0 0 (by decide))
  have Z5230 := (m.poolC true [14, 22, 47] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5242 := (m.poolC true [14, 25, 47] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5253 := (m.poolC true [14, 26, 47] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5277 := (m.poolC true [14, 35, 37] [] 0 0 (by decide))
  have Z5278 := (m.poolC true [14, 35, 38] [] 0 0 (by decide))
  have Z5280 := (m.poolC true [14, 35, 47] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5287 := (m.poolC true [14, 37, 47] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5293 := (m.poolC true [14, 38, 47] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5303 := (m.poolC true [14, 47, 55] [] 0 0 (by decide))
  have Z5313 := (m.poolC true [19, 21, 22] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5320 := (m.poolC true [19, 21, 38] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5322 := (m.poolC true [19, 21, 47] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5335 := (m.poolC true [19, 22, 47] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5340 := (m.poolC true [19, 25, 26] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5344 := (m.poolC true [19, 25, 37] [] 0 0 (by decide))
  have Z5345 := (m.poolC true [19, 25, 38] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5347 := (m.poolC true [19, 25, 47] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5352 := (m.poolC true [19, 26, 28] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5365 := (m.poolC true [19, 28, 37] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5367 := (m.poolC true [19, 28, 41] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5392 := (m.poolC true [19, 37, 47] [] 0 0 (by decide))
  have Z5393 := (m.poolC true [19, 37, 55] [] 0 0 (by decide))
  have Z5403 := (m.poolC true [19, 41, 47] [] 0 0 (by decide))
  have Z5404 := (m.poolC true [19, 41, 55] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5420 := (m.poolC true [21, 22, 28] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5422 := (m.poolC true [21, 22, 35] [] 0 0 (by decide))
  have Z5423 := (m.poolC true [21, 22, 37] [] 0 0 (by decide))
  have Z5424 := (m.poolC true [21, 22, 38] [] 0 0 (by decide))
  have Z5425 := (m.poolC true [21, 22, 41] [] 0 0 (by decide))
  have Z5426 := (m.poolC true [21, 22, 47] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5436 := (m.poolC true [21, 25, 38] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5438 := (m.poolC true [21, 25, 47] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5445 := (m.poolC true [21, 26, 35] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5447 := (m.poolC true [21, 26, 38] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5449 := (m.poolC true [21, 26, 47] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5457 := (m.poolC true [21, 28, 38] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5459 := (m.poolC true [21, 28, 47] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5473 := (m.poolC true [21, 35, 37] [] 0 0 (by decide))
  have Z5474 := (m.poolC true [21, 35, 38] [] 0 0 (by decide))
  have Z5475 := (m.poolC true [21, 35, 41] [] 0 0 (by decide))
  have Z5476 := (m.poolC true [21, 35, 47] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5482 := (m.poolC true [21, 37, 41] [] 0 0 (by decide))
  have Z5483 := (m.poolC true [21, 37, 47] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5488 := (m.poolC true [21, 38, 41] [] 0 0 (by decide))
  have Z5489 := (m.poolC true [21, 38, 47] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5494 := (m.poolC true [21, 41, 47] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5499 := (m.poolC true [21, 47, 55] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5514 := (m.poolC true [22, 25, 38] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5516 := (m.poolC true [22, 25, 47] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5527 := (m.poolC true [22, 26, 47] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5537 := (m.poolC true [22, 28, 47] [] 0 0 (by decide))
  have Z5538 := (m.poolC true [22, 28, 55] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5554 := (m.poolC true [22, 35, 47] [] 0 0 (by decide))
  have Z5555 := (m.poolC true [22, 35, 55] [] 0 0 (by decide))
  have Z5560 := (m.poolC true [22, 37, 41] [] 0 0 (by decide))
  have Z5561 := (m.poolC true [22, 37, 47] [] 0 0 (by decide))
  have Z5562 := (m.poolC true [22, 37, 55] [] 0 0 (by decide))
  have Z5567 := (m.poolC true [22, 38, 47] [] 0 0 (by decide))
  have Z5568 := (m.poolC true [22, 38, 55] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5577 := (m.poolC true [22, 47, 55] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5593 := (m.poolC true [25, 26, 47] [] 0 0 (by decide))
  have Z5594 := (m.poolC true [25, 26, 55] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5602 := (m.poolC true [25, 28, 41] [] 0 0 (by decide))
  have Z5603 := (m.poolC true [25, 28, 47] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5618 := (m.poolC true [25, 35, 38] [] 0 0 (by decide))
  have Z5619 := (m.poolC true [25, 35, 41] [] 0 0 (by decide))
  have Z5620 := (m.poolC true [25, 35, 47] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5627 := (m.poolC true [25, 37, 47] [] 0 0 (by decide))
  have Z5628 := (m.poolC true [25, 37, 55] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5633 := (m.poolC true [25, 38, 47] [] 0 0 (by decide))
  have Z5634 := (m.poolC true [25, 38, 55] [] 0 0 (by decide))
  have Z5638 := (m.poolC true [25, 41, 47] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5643 := (m.poolC true [25, 47, 55] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5656 := (m.poolC true [26, 28, 38] [] 0 0 (by decide))
  have Z5658 := (m.poolC true [26, 28, 47] [] 0 0 (by decide))
  have Z5659 := (m.poolC true [26, 28, 55] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5676 := (m.poolC true [26, 35, 55] [] 0 0 (by decide))
  have Z5681 := (m.poolC true [26, 37, 41] [] 0 0 (by decide))
  have Z5682 := (m.poolC true [26, 37, 47] [] 0 0 (by decide))
  have Z5683 := (m.poolC true [26, 37, 55] [] 0 0 (by decide))
  have Z5688 := (m.poolC true [26, 38, 47] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5693 := (m.poolC true [26, 41, 47] [] 0 0 (by decide))
  have Z5694 := (m.poolC true [26, 41, 55] [] 0 0 (by decide))
  have Z5698 := (m.poolC true [26, 47, 55] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5726 := (m.poolC true [28, 37, 41] [] 0 0 (by decide))
  have Z5727 := (m.poolC true [28, 37, 47] [] 0 0 (by decide))
  have Z5728 := (m.poolC true [28, 37, 55] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5738 := (m.poolC true [28, 41, 47] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5790 := (m.poolC true [35, 37, 41] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5817 := (m.poolC true [37, 38, 41] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5823 := (m.poolC true [37, 41, 47] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5853 := (m.poolC true [41, 47, 55] [] 0 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6234 := (m.poolC false [15, 17] [40] 1 0 (by decide))
  have Z6242 := (m.poolC false [15, 20] [40] 1 0 (by decide))
  have Z6246 := (m.poolC false [15, 23] [40] 1 0 (by decide))
  have Z6254 := (m.poolC false [15, 27] [40] 1 0 (by decide))
  have Z6258 := (m.poolC false [15, 29] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6715 := (m.poolC false [3, 5, 15] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6732 := (m.poolC false [3, 6, 15] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6764 := (m.poolC false [3, 15, 17] [] 0 0 (by decide))
  have Z6766 := (m.poolC false [3, 15, 20] [] 0 0 (by decide))
  have Z6767 := (m.poolC false [3, 15, 23] [] 0 0 (by decide))
  have Z6769 := (m.poolC false [3, 15, 27] [] 0 0 (by decide))
  have Z6770 := (m.poolC false [3, 15, 29] [] 0 0 (by decide))
  have Z6773 := (m.poolC false [3, 15, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 27] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 27, 57] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6885 := (m.poolC false [5, 6, 15] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6901 := (m.poolC false [5, 9, 15] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6917 := (m.poolC false [5, 15, 17] [] 0 0 (by decide))
  have Z6919 := (m.poolC false [5, 15, 20] [] 0 0 (by decide))
  have Z6920 := (m.poolC false [5, 15, 23] [] 0 0 (by decide))
  have Z6921 := (m.poolC false [5, 15, 24] [] 0 0 (by decide))
  have Z6922 := (m.poolC false [5, 15, 27] [] 0 0 (by decide))
  have Z6923 := (m.poolC false [5, 15, 29] [] 0 0 (by decide))
  have Z6925 := (m.poolC false [5, 15, 33] [] 0 0 (by decide))
  have Z6926 := (m.poolC false [5, 15, 39] [] 0 0 (by decide))
  have Z6927 := (m.poolC false [5, 15, 51] [] 0 0 (by decide))
  have Z6930 := (m.poolC false [5, 15, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7037 := (m.poolC false [6, 9, 15] [] 0 0 (by decide))
  have Z7053 := (m.poolC false [6, 15, 17] [] 0 0 (by decide))
  have Z7054 := (m.poolC false [6, 15, 18] [] 0 0 (by decide))
  have Z7055 := (m.poolC false [6, 15, 20] [] 0 0 (by decide))
  have Z7056 := (m.poolC false [6, 15, 23] [] 0 0 (by decide))
  have Z7057 := (m.poolC false [6, 15, 24] [] 0 0 (by decide))
  have Z7058 := (m.poolC false [6, 15, 27] [] 0 0 (by decide))
  have Z7059 := (m.poolC false [6, 15, 29] [] 0 0 (by decide))
  have Z7062 := (m.poolC false [6, 15, 39] [] 0 0 (by decide))
  have Z7066 := (m.poolC false [6, 15, 57] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7173 := (m.poolC false [9, 15, 17] [] 0 0 (by decide))
  have Z7175 := (m.poolC false [9, 15, 20] [] 0 0 (by decide))
  have Z7176 := (m.poolC false [9, 15, 23] [] 0 0 (by decide))
  have Z7177 := (m.poolC false [9, 15, 24] [] 0 0 (by decide))
  have Z7178 := (m.poolC false [9, 15, 27] [] 0 0 (by decide))
  have Z7179 := (m.poolC false [9, 15, 29] [] 0 0 (by decide))
  have Z7182 := (m.poolC false [9, 15, 39] [] 0 0 (by decide))
  have Z7186 := (m.poolC false [9, 15, 57] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7293 := (m.poolC false [15, 17, 18] [] 0 0 (by decide))
  have Z7294 := (m.poolC false [15, 17, 20] [] 0 0 (by decide))
  have Z7295 := (m.poolC false [15, 17, 23] [] 0 0 (by decide))
  have Z7296 := (m.poolC false [15, 17, 24] [] 0 0 (by decide))
  have Z7297 := (m.poolC false [15, 17, 27] [] 0 0 (by decide))
  have Z7298 := (m.poolC false [15, 17, 29] [] 0 0 (by decide))
  have Z7300 := (m.poolC false [15, 17, 33] [] 0 0 (by decide))
  have Z7301 := (m.poolC false [15, 17, 39] [] 0 0 (by decide))
  have Z7302 := (m.poolC false [15, 17, 51] [] 0 0 (by decide))
  have Z7305 := (m.poolC false [15, 17, 57] [] 0 0 (by decide))
  have Z7308 := (m.poolC false [15, 18, 23] [] 0 0 (by decide))
  have Z7309 := (m.poolC false [15, 18, 24] [] 0 0 (by decide))
  have Z7310 := (m.poolC false [15, 18, 27] [] 0 0 (by decide))
  have Z7311 := (m.poolC false [15, 18, 29] [] 0 0 (by decide))
  have Z7318 := (m.poolC false [15, 18, 57] [] 0 0 (by decide))
  have Z7320 := (m.poolC false [15, 20, 23] [] 0 0 (by decide))
  have Z7321 := (m.poolC false [15, 20, 24] [] 0 0 (by decide))
  have Z7322 := (m.poolC false [15, 20, 27] [] 0 0 (by decide))
  have Z7323 := (m.poolC false [15, 20, 29] [] 0 0 (by decide))
  have Z7325 := (m.poolC false [15, 20, 33] [] 0 0 (by decide))
  have Z7326 := (m.poolC false [15, 20, 39] [] 0 0 (by decide))
  have Z7327 := (m.poolC false [15, 20, 51] [] 0 0 (by decide))
  have Z7330 := (m.poolC false [15, 20, 57] [] 0 0 (by decide))
  have Z7332 := (m.poolC false [15, 23, 24] [] 0 0 (by decide))
  have Z7333 := (m.poolC false [15, 23, 27] [] 0 0 (by decide))
  have Z7334 := (m.poolC false [15, 23, 29] [] 0 0 (by decide))
  have Z7336 := (m.poolC false [15, 23, 33] [] 0 0 (by decide))
  have Z7337 := (m.poolC false [15, 23, 39] [] 0 0 (by decide))
  have Z7338 := (m.poolC false [15, 23, 51] [] 0 0 (by decide))
  have Z7341 := (m.poolC false [15, 23, 57] [] 0 0 (by decide))
  have Z7343 := (m.poolC false [15, 24, 27] [] 0 0 (by decide))
  have Z7344 := (m.poolC false [15, 24, 29] [] 0 0 (by decide))
  have Z7347 := (m.poolC false [15, 24, 39] [] 0 0 (by decide))
  have Z7351 := (m.poolC false [15, 24, 57] [] 0 0 (by decide))
  have Z7353 := (m.poolC false [15, 27, 29] [] 0 0 (by decide))
  have Z7356 := (m.poolC false [15, 27, 39] [] 0 0 (by decide))
  have Z7360 := (m.poolC false [15, 27, 57] [] 0 0 (by decide))
  have Z7363 := (m.poolC false [15, 29, 33] [] 0 0 (by decide))
  have Z7364 := (m.poolC false [15, 29, 39] [] 0 0 (by decide))
  have Z7365 := (m.poolC false [15, 29, 51] [] 0 0 (by decide))
  have Z7368 := (m.poolC false [15, 29, 57] [] 0 0 (by decide))
  have Z7377 := (m.poolC false [15, 33, 39] [] 0 0 (by decide))
  have Z7386 := (m.poolC false [15, 39, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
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
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7692 := (m.poolC false [24, 27, 51] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  intro h16 h64 h78 h80 h81 h87 h90 h118 h124 h126 h127
  have u16 := negOk (f:=f) (i:=16) (fun eq => h16 ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := posOk (f:=f) (i:=78) ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mpr h78)
  have u80 := negOk (f:=f) (i:=80) (fun eq => h80 ((cell (p:=z) (x:=15) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u90 := negOk (f:=f) (i:=90) (fun eq => h90 ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u127 := posOk (f:=f) (i:=127) ((cell (p:=z) (x:=62) (s:=1) (by decide) (by decide)).mpr h127)
  have u1 := Z1
  have u65 := Z2
  have u14 := (R u78 Z671 78)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u110 := (R u126 (R u109 (R u78 Z2365 78) 109) 126)
  have u111 := (R u127 (R u109 (R u107 Z2420 107) 109) 127)
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u123 := (R u127 (R u124 (R u107 Z3031 107) 124) 127)
  have u60 := (R u124 Z3052 124)
  have u125 := (R u127 (R u126 (R u109 Z3134 109) 126) 127)
  have u62 := (R u126 Z3158 126)
  have u63 := (R u127 Z3211 127)
  have u128 := (R u64 Z3264 64)
  have u119 := (R (R u127 (R (R (R Z3258 u111 111) u123 123) u125 125) 127) u128 128)
  have u95 := (R (R u127 (R (R (R Z3260 u111 111) u123 123) u125 125) 127) u128 128)
  have u31 := (R u95 Z1572 95)
  have u117 := (R u119 (R u118 (R u113 Z2708 113) 118) 119)
  have u55 := (R u119 Z2787 119)
  have good : Claims4 f s19455 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),Z4854,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1002,(R Z5628 u90 90),Z1002,Z1002⟩,⟨Z1889,Z7399,Z1889,Z1889⟩,Z3378⟩,⟨⟨Z191,Z5025,Z191,Z191⟩,⟨Z1149,Z5819,Z1149,Z1149⟩,⟨Z2094,Z7692,Z2094,Z2094⟩,Z3680⟩,⟨⟨(R Z377 u16 16),Z5323,(R Z377 u16 16),(R Z377 u16 16)⟩,⟨Z1322,Z6892,Z1322,Z1322⟩,(R u45 Z2331 45),Z4192⟩,⟨⟨Z615,Z5467,Z615,Z615⟩,⟨(R u126 (R u78 Z1561 78) 126),Z7191,(R u126 (R u78 Z1561 78) 126),(R u126 (R u78 Z1561 78) 126)⟩,(R u126 (R u118 Z2771 118) 126),Z4624⟩⟩,⟨⟨⟨(R u1 Z41 1),Z4883,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1028,Z5676,Z1028,Z1028⟩,⟨(R u118 Z1981 118),Z7438,(R u118 Z1981 118),(R u118 Z1981 118)⟩,Z3467⟩,⟨⟨Z259,(R Z5209 u90 90),Z259,Z259⟩,⟨Z1210,(R (R Z6258 u16 16) u80 80),Z1210,Z1210⟩,Z2178,Z3758⟩,⟨⟨(R Z404 u80 80),Z5359,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u95 Z1392 95),Z6933,(R u95 Z1392 95),(R u95 Z1392 95)⟩,(R u49 Z2505 49),(R Z4264 u90 90)⟩,⟨⟨(R (R (R u78 Z719 78) u80 80) u110 110),Z5495,(R (R (R u78 Z719 78) u80 80) u110 110),(R (R (R u78 Z719 78) u80 80) u110 110)⟩,⟨(R u95 Z1653 95),Z7255,(R u95 Z1653 95),(R u95 Z1653 95)⟩,(R (R Z2863 u54 54) u55 55),Z4739⟩⟩,⟨⟨⟨(R u1 Z100 1),Z4947,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1065,Z5726,Z1065,Z1065⟩,⟨(R Z2044 u111 111),Z7512,(R Z2044 u111 111),(R Z2044 u111 111)⟩,Z3542⟩,⟨⟨Z308,(R Z5239 u90 90),Z308,Z308⟩,⟨Z1244,Z6582,Z1244,Z1244⟩,(R u107 Z2230 107),Z3848⟩,⟨⟨(R u78 Z496 78),(R Z5421 u87 87),(R u78 Z496 78),(R u78 Z496 78)⟩,⟨Z1456,Z7002,Z1456,Z1456⟩,(R u113 Z2551 113),(R Z4392 u87 87)⟩,⟨⟨Z883,(R Z5538 u87 87),Z883,Z883⟩,⟨Z1778,(R (R Z7309 u16 16) u80 80),Z1778,Z1778⟩,(R u126 Z2978 126),Z4784⟩⟩,⟨⟨⟨Z172,(R Z4974 u87 87),Z172,Z172⟩,⟨Z1109,Z5764,Z1109,Z1109⟩,⟨Z2064,Z7598,Z2064,Z2064⟩,Z3614⟩,⟨⟨(R Z350 u87 87),Z5286,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R Z1305 u81 81) u90 90),Z6794,(R (R Z1305 u81 81) u90 90),(R (R Z1305 u81 81) u90 90)⟩,(R u107 Z2273 107),Z4012⟩,⟨⟨Z565,Z5443,Z565,Z565⟩,⟨(R u95 Z1503 95),Z7109,(R u95 Z1503 95),(R u95 Z1503 95)⟩,Z2628,Z4524⟩,⟨⟨Z971,(R Z5598 u90 90),Z971,Z971⟩,⟨Z1850,(R (R Z7337 u16 16) u80 80),Z1850,Z1850⟩,(R u126 (R u118 Z3202 118) 126),(R Z4822 u87 87)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z4861,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1008,(R Z5638 u90 90),Z1008,Z1008⟩,⟨(R u109 Z1918 109),Z7411,(R u109 Z1918 109),(R u109 Z1918 109)⟩,Z3403⟩,⟨⟨(R u1 Z200 1),Z5032,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R Z1169 u31 31),Z5839,(R Z1169 u31 31),(R Z1169 u31 31)⟩,⟨Z2100,Z7703,Z2100,Z2100⟩,Z3686⟩,⟨⟨Z383,(R Z5330 u87 87),Z383,Z383⟩,⟨Z1326,Z6907,Z1326,Z1326⟩,(R u45 (R u43 Z2395 43) 45),Z4208⟩,⟨⟨(R u45 Z634 45),Z5474,(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u127 (R u95 Z1605 95) 127),Z7203,(R u127 (R u95 Z1605 95) 127),(R u127 (R u95 Z1605 95) 127)⟩,(R u126 (R u118 Z2777 118) 126),Z4656⟩⟩,⟨⟨⟨(R u1 Z45 1),Z4890,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1032,Z5688,Z1032,Z1032⟩,⟨Z1996,Z7454,Z1996,Z1996⟩,Z3493⟩,⟨⟨Z270,Z5213,Z270,Z270⟩,⟨Z1216,Z6354,Z1216,Z1216⟩,(R Z2203 u110 110),Z3762⟩,⟨⟨Z429,Z5367,Z429,Z429⟩,⟨Z1414,Z6944,Z1414,Z1414⟩,(R u113 Z2512 113),(R Z4320 u90 90)⟩,⟨⟨(R (R (R u78 Z723 78) u80 80) u110 110),(R (R Z5514 u87 87) u90 90),(R (R (R u78 Z723 78) u80 80) u110 110),(R (R (R u78 Z723 78) u80 80) u110 110)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z7263,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,(R u119 Z2876 119),Z4745⟩⟩,⟨⟨⟨(R u65 Z118 65),Z4954,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R (R (R Z1091 u81 81) u87 87) u117 117),Z5733,(R (R (R Z1091 u81 81) u87 87) u117 117),(R (R (R Z1091 u81 81) u87 87) u117 117)⟩,⟨Z2052,Z7533,Z2052,Z2052⟩,Z3563⟩,⟨⟨Z318,Z5247,Z318,Z318⟩,⟨(R Z1249 u87 87),Z6739,(R Z1249 u87 87),(R Z1249 u87 87)⟩,(R (R (R u107 Z2241 107) u111 111) u123 123),Z3868⟩,⟨⟨Z512,(R Z5425 u87 87),Z512,Z512⟩,⟨(R Z1460 u90 90),(R (R Z7053 u16 16) u80 80),(R Z1460 u90 90),(R Z1460 u90 90)⟩,(R u118 (R u113 Z2555 113) 118),(R Z4444 u90 90)⟩,⟨⟨Z907,(R Z5555 u87 87),Z907,Z907⟩,⟨Z1782,(R (R Z7320 u16 16) u80 80),Z1782,Z1782⟩,(R u126 Z2989 126),Z4791⟩⟩,⟨⟨⟨Z178,(R Z4987 u90 90),Z178,Z178⟩,⟨(R u118 Z1125 118),Z5774,(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z2068,Z7633,Z2068,Z2068⟩,Z3618⟩,⟨⟨Z354,Z5294,Z354,Z354⟩,⟨Z1310,Z6809,Z1310,Z1310⟩,(R u107 Z2277 107),Z4028⟩,⟨⟨(R Z587 u16 16),Z5447,(R Z587 u16 16),(R Z587 u16 16)⟩,⟨Z1520,Z7140,Z1520,Z1520⟩,(R u124 Z2659 124),Z4540⟩,⟨⟨(R Z986 u81 81),(R Z5604 u90 90),(R Z986 u81 81),(R Z986 u81 81)⟩,⟨Z1863,(R (R Z7344 u16 16) u80 80),Z1863,Z1863⟩,(R u64 (R (R (R Z3286 u60 60) u62 62) u63 63) 64),(R Z4829 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z4868,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1019,Z5656,Z1019,Z1019⟩,⟨Z1943,Z7423,Z1943,Z1943⟩,Z3433⟩,⟨⟨(R u65 Z226 65),Z5043,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1201,Z6134,Z1201,Z1201⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7754,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3708⟩,⟨⟨Z391,(R Z5341 u90 90),Z391,Z391⟩,⟨Z1362,(R (R Z6920 u16 16) u80 80),Z1362,Z1362⟩,(R Z2457 u16 16),Z4224⟩,⟨⟨(R u109 (R u78 Z654 78) 109),Z5481,(R u109 (R u78 Z654 78) 109),(R u109 (R u78 Z654 78) 109)⟩,⟨(R u127 (R u95 Z1617 95) 127),Z7227,(R u127 (R u95 Z1617 95) 127),(R u127 (R u95 Z1617 95) 127)⟩,(R u127 (R u119 Z2818 119) 127),Z4693⟩⟩,⟨⟨⟨(R u65 Z65 65),(R Z4923 u87 87),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1037,Z5698,Z1037,Z1037⟩,⟨(R Z2021 u55 55),Z7474,(R Z2021 u55 55),(R Z2021 u55 55)⟩,Z3500⟩,⟨⟨(R u78 Z284 78),Z5217,(R u78 Z284 78),(R u78 Z284 78)⟩,⟨Z1220,Z6450,Z1220,Z1220⟩,(R u43 Z2213 43),Z3773⟩,⟨⟨(R u65 Z449 65),Z5386,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1421,Z6962,Z1421,Z1421⟩,Z2522,Z4331⟩,⟨⟨(R (R Z748 u16 16) u31 31),(R Z5527 u87 87),(R (R Z748 u16 16) u31 31),(R (R Z748 u16 16) u31 31)⟩,⟨Z1742,(R (R Z7296 u16 16) u80 80),Z1742,Z1742⟩,(R u113 Z2928 113),Z4769⟩⟩,⟨⟨⟨(R u65 Z128 65),Z4958,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1096,Z5743,Z1096,Z1096⟩,⟨Z2056,Z7569,Z2056,Z2056⟩,Z3575⟩,⟨⟨Z331,Z5260,Z331,Z331⟩,⟨Z1253,(R (R Z6769 u16 16) u80 80),Z1253,Z1253⟩,(R u43 Z2246 43),Z3889⟩,⟨⟨(R u107 Z542 107),(R Z5432 u90 90),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1473,(R (R Z7057 u16 16) u80 80),Z1473,Z1473⟩,Z2575,Z4476⟩,⟨⟨(R Z932 u81 81),(R Z5567 u87 87),(R Z932 u81 81),(R Z932 u81 81)⟩,⟨(R u107 Z1815 107),(R (R Z7325 u16 16) u80 80),(R u107 Z1815 107),(R u107 Z1815 107)⟩,(R u124 Z3094 124),Z4803⟩⟩,⟨⟨⟨Z182,Z5004,Z182,Z182⟩,⟨(R u118 Z1131 118),Z5790,(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨Z2079,Z7650,Z2079,Z2079⟩,Z3633⟩,⟨⟨Z360,(R Z5314 u90 90),Z360,Z360⟩,⟨Z1314,Z6829,Z1314,Z1314⟩,(R u45 Z2309 45),Z4064⟩,⟨⟨(R Z591 u16 16),Z5454,(R Z591 u16 16),(R Z591 u16 16)⟩,⟨(R (R Z1543 u14 14) u62 62),(R (R Z7176 u16 16) u80 80),(R (R Z1543 u14 14) u62 62),(R (R Z1543 u14 14) u62 62)⟩,(R u124 Z2665 124),Z4568⟩,⟨⟨Z991,(R Z5611 u90 90),Z991,Z991⟩,⟨Z1873,(R (R Z7356 u16 16) u80 80),Z1873,Z1873⟩,Z3322,(R Z4833 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),Z4876,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1023,Z5665,Z1023,Z1023⟩,⟨(R Z1967 u54 54),Z7429,(R Z1967 u54 54),(R Z1967 u54 54)⟩,Z3462⟩,⟨⟨(R u65 Z233 65),Z5197,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1206,(R (R Z6234 u16 16) u80 80),Z1206,Z1206⟩,Z2155,Z3715⟩,⟨⟨(R Z400 u80 80),(R Z5346 u90 90),(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R Z1382 u31 31),(R (R Z6925 u16 16) u80 80),(R Z1382 u31 31),(R Z1382 u31 31)⟩,(R u49 Z2490 49),Z4240⟩,⟨⟨(R u78 Z702 78),Z5488,(R u78 Z702 78),(R u78 Z702 78)⟩,⟨(R u64 Z1640 64),Z7238,(R u64 Z1640 64),(R u64 Z1640 64)⟩,Z2840,Z4735⟩⟩,⟨⟨⟨(R u65 Z69 65),Z4937,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1041,Z5713,Z1041,Z1041⟩,⟨(R u119 Z2028 119),Z7503,(R u119 Z2028 119),(R u119 Z2028 119)⟩,Z3531⟩,⟨⟨(R u78 Z291 78),(R Z5230 u87 87),(R u78 Z291 78),(R u78 Z291 78)⟩,⟨Z1238,Z6474,Z1238,Z1238⟩,(R u43 Z2224 43),Z3823⟩,⟨⟨Z475,Z5404,Z475,Z475⟩,⟨Z1430,Z6980,Z1430,Z1430⟩,(R u49 Z2531 49),Z4352⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5534 u87 87),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1768,(R (R Z7301 u16 16) u80 80),Z1768,Z1768⟩,Z2966,Z4774⟩⟩,⟨⟨⟨Z159,Z4962,Z159,Z159⟩,⟨Z1101,Z5756,Z1101,Z1101⟩,⟨Z2060,Z7579,Z2060,Z2060⟩,Z3594⟩,⟨⟨Z344,Z5277,Z344,Z344⟩,⟨Z1299,Z6781,Z1299,Z1299⟩,(R u107 Z2269 107),(R Z3996 u87 87)⟩,⟨⟨(R u107 Z551 107),(R Z5436 u90 90),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u95 Z1493 95),(R (R Z7066 u16 16) u80 80),(R u95 Z1493 95),(R u95 Z1493 95)⟩,(R u113 Z2605 113),Z4496⟩,⟨⟨Z941,(R Z5577 u87 87),Z941,Z941⟩,⟨Z1833,(R (R Z7332 u16 16) u80 80),Z1833,Z1833⟩,(R (R u124 (R Z3101 u123 123) 124) u128 128),(R Z4814 u87 87)⟩⟩,⟨⟨⟨Z187,Z5012,Z187,Z187⟩,⟨(R u118 Z1137 118),Z5798,(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨Z2085,Z7667,Z2085,Z2085⟩,Z3660⟩,⟨⟨Z369,Z5318,Z369,Z369⟩,⟨Z1318,Z6850,Z1318,Z1318⟩,(R u109 Z2324 109),Z4096⟩,⟨⟨Z607,Z5460,Z607,Z607⟩,⟨(R u126 Z1554 126),(R (R Z7182 u16 16) u80 80),(R u126 Z1554 126),(R u126 Z1554 126)⟩,(R u124 Z2672 124),Z4596⟩,⟨⟨Z996,(R Z5619 u90 90),Z996,Z996⟩,⟨Z1885,(R (R Z7365 u16 16) u80 80),Z1885,Z1885⟩,Z3339,Z4844⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z4855,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1005,(R Z5632 u90 90),Z1005,Z1005⟩,⟨Z1890,Z7402,Z1890,Z1890⟩,Z3392⟩,⟨⟨Z192,Z5029,Z192,Z192⟩,⟨Z1151,Z5823,Z1151,Z1151⟩,⟨Z2096,Z7695,Z2096,Z2096⟩,Z3682⟩,⟨⟨(R Z378 u16 16),(R (R Z5327 u87 87) u90 90),(R Z378 u16 16),(R Z378 u16 16)⟩,⟨Z1323,(R (R Z6901 u16 16) u80 80),Z1323,Z1323⟩,(R u45 Z2334 45),Z4196⟩,⟨⟨(R Z616 u80 80),Z5468,(R Z616 u80 80),(R Z616 u80 80)⟩,⟨(R u126 (R u78 Z1565 78) 126),Z7192,(R u126 (R u78 Z1565 78) 126),(R u126 (R u78 Z1565 78) 126)⟩,(R u118 Z2773 118),Z4628⟩⟩,⟨⟨⟨(R u1 Z42 1),Z4884,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1029,Z5681,Z1029,Z1029⟩,⟨(R u118 Z1985 118),Z7442,(R u118 Z1985 118),(R u118 Z1985 118)⟩,Z3488⟩,⟨⟨Z263,Z5210,Z263,Z263⟩,⟨Z1211,Z6302,Z1211,Z1211⟩,Z2179,Z3759⟩,⟨⟨(R Z405 u80 80),Z5364,(R Z405 u80 80),(R Z405 u80 80)⟩,⟨(R u95 Z1397 95),Z6934,(R u95 Z1397 95),(R u95 Z1397 95)⟩,(R u113 Z2506 113),Z4296⟩,⟨⟨(R (R (R u78 Z720 78) u80 80) u110 110),Z5499,(R (R (R u78 Z720 78) u80 80) u110 110),(R (R (R u78 Z720 78) u80 80) u110 110)⟩,⟨(R u95 Z1656 95),Z7258,(R u95 Z1656 95),(R u95 Z1656 95)⟩,(R u119 (R u118 Z2867 118) 119),Z4740⟩⟩,⟨⟨⟨(R u65 Z115 65),Z4948,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1076,Z5727,Z1076,Z1076⟩,⟨Z2049,Z7522,Z2049,Z2049⟩,Z3543⟩,⟨⟨Z309,(R Z5240 u90 90),Z309,Z309⟩,⟨Z1245,(R (R Z6715 u16 16) u80 80),Z1245,Z1245⟩,(R u107 Z2232 107),Z3854⟩,⟨⟨(R u78 Z498 78),(R Z5422 u87 87),(R u78 Z498 78),(R u78 Z498 78)⟩,⟨(R u124 Z1457 124),Z7003,(R u124 Z1457 124),(R u124 Z1457 124)⟩,(R u113 Z2552 113),(R Z4404 u87 87)⟩,⟨⟨Z894,(R Z5545 u87 87),Z894,Z894⟩,⟨Z1779,(R (R Z7310 u16 16) u80 80),Z1779,Z1779⟩,(R u126 (R u124 Z2983 124) 126),(R Z4785 u87 87)⟩⟩,⟨⟨⟨Z173,(R Z4975 u87 87),Z173,Z173⟩,⟨Z1112,Z5768,Z1112,Z1112⟩,⟨Z2065,Z7599,Z2065,Z2065⟩,Z3615⟩,⟨⟨(R Z351 u87 87),Z5287,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R Z1306 u81 81),Z6797,(R Z1306 u81 81),(R Z1306 u81 81)⟩,(R u124 (R u107 Z2274 107) 124),Z4016⟩,⟨⟨Z573,Z5444,Z573,Z573⟩,⟨(R u95 Z1506 95),Z7128,(R u95 Z1506 95),(R u95 Z1506 95)⟩,Z2647,Z4528⟩,⟨⟨(R (R Z983 u81 81) u87 87),(R Z5601 u90 90),(R (R Z983 u81 81) u87 87),(R (R Z983 u81 81) u87 87)⟩,⟨Z1853,(R (R Z7338 u16 16) u80 80),Z1853,Z1853⟩,(R (R u126 (R (R Z3207 u110 110) u125 125) 126) u128 128),(R Z4826 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z4862,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1009,(R Z5639 u90 90),Z1009,Z1009⟩,⟨(R u109 Z1925 109),Z7412,(R u109 Z1925 109),(R u109 Z1925 109)⟩,Z3413⟩,⟨⟨(R u1 Z206 1),Z5037,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R (R Z1170 u31 31) u55 55),Z5843,(R (R Z1170 u31 31) u55 55),(R (R Z1170 u31 31) u55 55)⟩,⟨Z2101,Z7735,Z2101,Z2101⟩,Z3688⟩,⟨⟨Z385,(R Z5335 u87 87),Z385,Z385⟩,⟨Z1327,Z6915,Z1327,Z1327⟩,Z2435,Z4212⟩,⟨⟨(R u109 (R u78 Z648 78) 109),Z5475,(R u109 (R u78 Z648 78) 109),(R u109 (R u78 Z648 78) 109)⟩,⟨(R u127 (R u95 Z1608 95) 127),Z7216,(R u127 (R u95 Z1608 95) 127),(R u127 (R u95 Z1608 95) 127)⟩,(R u126 (R u118 Z2778 118) 126),Z4660⟩⟩,⟨⟨⟨(R u65 Z62 65),Z4894,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1033,Z5689,Z1033,Z1033⟩,⟨(R Z2017 u55 55),Z7455,(R Z2017 u55 55),(R Z2017 u55 55)⟩,Z3495⟩,⟨⟨(R u78 Z275 78),Z5214,(R u78 Z275 78),(R u78 Z275 78)⟩,⟨Z1217,Z6366,Z1217,Z1217⟩,(R Z2204 u110 110),Z3763⟩,⟨⟨(R u65 Z437 65),Z5368,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨Z1415,Z6950,Z1415,Z1415⟩,(R u113 Z2513 113),Z4324⟩,⟨⟨Z724,(R (R Z5515 u87 87) u90 90),Z724,Z724⟩,⟨(R u113 (R u65 Z1720 65) 113),(R (R Z7293 u16 16) u80 80),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,(R u118 Z2879 118),Z4746⟩⟩,⟨⟨⟨(R u65 Z125 65),Z4955,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨(R (R Z1093 u81 81) u117 117),Z5734,(R (R Z1093 u81 81) u117 117),(R (R Z1093 u81 81) u117 117)⟩,⟨Z2053,Z7534,Z2053,Z2053⟩,Z3566⟩,⟨⟨Z320,Z5252,Z320,Z320⟩,⟨(R Z1250 u87 87),(R (R Z6764 u16 16) u80 80),(R Z1250 u87 87),(R Z1250 u87 87)⟩,Z2242,Z3875⟩,⟨⟨(R u43 Z519 43),(R Z5426 u87 87),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨Z1466,(R (R Z7054 u16 16) u80 80),Z1466,Z1466⟩,(R u113 Z2556 113),(R Z4448 u90 90)⟩,⟨⟨Z921,(R Z5560 u87 87),Z921,Z921⟩,⟨Z1784,(R (R Z7321 u16 16) u80 80),Z1784,Z1784⟩,(R u43 Z3019 43),Z4795⟩⟩,⟨⟨⟨Z179,Z4997,Z179,Z179⟩,⟨(R u118 Z1128 118),Z5775,(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨Z2069,Z7637,Z2069,Z2069⟩,Z3619⟩,⟨⟨Z356,Z5299,Z356,Z356⟩,⟨Z1311,Z6820,Z1311,Z1311⟩,(R u124 (R u107 Z2278 107) 124),Z4032⟩,⟨⟨(R Z588 u16 16),Z5448,(R Z588 u16 16),(R Z588 u16 16)⟩,⟨Z1521,Z7152,Z1521,Z1521⟩,(R u124 Z2662 124),Z4556⟩,⟨⟨(R (R Z988 u81 81) u87 87),(R Z5608 u90 90),(R (R Z988 u81 81) u87 87),(R (R Z988 u81 81) u87 87)⟩,⟨Z1866,(R (R Z7347 u16 16) u80 80),Z1866,Z1866⟩,(R u64 (R (R (R Z3287 u60 60) u62 62) u63 63) 64),(R Z4830 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z4869,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1020,Z5658,Z1020,Z1020⟩,⟨Z1956,Z7424,Z1956,Z1956⟩,Z3434⟩,⟨⟨(R u65 Z227 65),Z5047,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1203,Z6174,Z1203,Z1203⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7776,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3710⟩,⟨⟨Z392,(R Z5343 u90 90),Z392,Z392⟩,⟨Z1374,(R (R Z6921 u16 16) u80 80),Z1374,Z1374⟩,(R (R (R Z2482 u110 110) u111 111) u128 128),Z4228⟩,⟨⟨(R u109 Z657 109),Z5482,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨(R u95 (R Z1619 u87 87) 95),Z7228,(R u95 (R Z1619 u87 87) 95),(R u95 (R Z1619 u87 87) 95)⟩,(R u127 (R u119 Z2821 119) 127),Z4695⟩⟩,⟨⟨⟨(R u65 Z66 65),Z4925,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1038,Z5709,Z1038,Z1038⟩,⟨(R Z2022 u55 55),Z7489,(R Z2022 u55 55),(R Z2022 u55 55)⟩,Z3505⟩,⟨⟨(R u78 Z287 78),Z5218,(R u78 Z287 78),(R u78 Z287 78)⟩,⟨Z1221,Z6458,Z1221,Z1221⟩,(R u43 Z2214 43),Z3794⟩,⟨⟨Z455,Z5392,Z455,Z455⟩,⟨Z1424,Z6969,Z1424,Z1424⟩,(R u49 Z2525 49),Z4332⟩,⟨⟨(R (R Z749 u16 16) u31 31),(R Z5528 u87 87),(R (R Z749 u16 16) u31 31),(R (R Z749 u16 16) u31 31)⟩,⟨Z1745,(R (R Z7297 u16 16) u80 80),Z1745,Z1745⟩,(R (R Z2942 u123 123) u125 125),(R Z4770 u87 87)⟩⟩,⟨⟨⟨(R u65 Z130 65),Z4959,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1097,Z5753,Z1097,Z1097⟩,⟨Z2057,Z7572,Z2057,Z2057⟩,Z3589⟩,⟨⟨Z333,Z5263,Z333,Z333⟩,⟨Z1254,(R (R Z6770 u16 16) u80 80),Z1254,Z1254⟩,(R u43 Z2247 43),Z3890⟩,⟨⟨(R u107 Z545 107),(R Z5433 u90 90),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R Z1487 u31 31),(R (R Z7058 u16 16) u80 80),(R Z1487 u31 31),(R Z1487 u31 31)⟩,(R u49 Z2579 49),Z4480⟩,⟨⟨(R (R Z933 u81 81) u90 90),(R Z5568 u87 87),(R (R Z933 u81 81) u90 90),(R (R Z933 u81 81) u90 90)⟩,⟨(R u107 Z1818 107),(R (R Z7326 u16 16) u80 80),(R u107 Z1818 107),(R u107 Z1818 107)⟩,(R u124 Z3098 124),Z4807⟩⟩,⟨⟨⟨Z184,Z5005,Z184,Z184⟩,⟨Z1132,Z5791,Z1132,Z1132⟩,⟨Z2080,Z7653,Z2080,Z2080⟩,Z3635⟩,⟨⟨Z363,Z5315,Z363,Z363⟩,⟨Z1315,Z6839,Z1315,Z1315⟩,(R u45 Z2310 45),(R Z4068 u87 87)⟩,⟨⟨Z593,Z5457,Z593,Z593⟩,⟨Z1547,(R (R Z7177 u16 16) u80 80),Z1547,Z1547⟩,(R u124 Z2669 124),Z4572⟩,⟨⟨Z992,(R Z5612 u90 90),Z992,Z992⟩,⟨Z1875,(R (R Z7360 u16 16) u80 80),Z1875,Z1875⟩,Z3325,(R Z4834 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z37 1),Z4877,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1025,Z5666,Z1025,Z1025⟩,⟨(R u118 Z1972 118),Z7432,(R u118 Z1972 118),(R u118 Z1972 118)⟩,Z3463⟩,⟨⟨(R u65 Z237 65),Z5202,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1207,(R (R Z6242 u16 16) u80 80),Z1207,Z1207⟩,Z2175,Z3719⟩,⟨⟨(R Z401 u80 80),(R Z5347 u90 90),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R Z1383 u31 31),(R (R Z6926 u16 16) u80 80),(R Z1383 u31 31),(R Z1383 u31 31)⟩,(R u49 Z2491 49),Z4256⟩,⟨⟨(R u78 Z703 78),Z5489,(R u78 Z703 78),(R u78 Z703 78)⟩,⟨(R u64 Z1643 64),Z7239,(R u64 Z1643 64),(R u64 Z1643 64)⟩,(R u64 Z2857 64),Z4736⟩⟩,⟨⟨⟨(R u65 Z70 65),(R Z4938 u87 87),(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z1044,Z5718,Z1044,Z1044⟩,⟨(R u119 Z2032 119),Z7506,(R u119 Z2032 119),(R u119 Z2032 119)⟩,Z3536⟩,⟨⟨(R u78 Z293 78),(R Z5235 u90 90),(R u78 Z293 78),(R u78 Z293 78)⟩,⟨Z1239,Z6486,Z1239,Z1239⟩,(R u43 Z2225 43),Z3829⟩,⟨⟨(R Z484 u14 14),Z5408,(R Z484 u14 14),(R Z484 u14 14)⟩,⟨(R u124 Z1446 124),Z6982,(R u124 Z1446 124),(R u124 Z1446 124)⟩,(R u49 Z2532 49),Z4356⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5535 u87 87),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1770,(R (R Z7302 u16 16) u80 80),Z1770,Z1770⟩,(R (R Z2968 u60 60) u62 62),Z4778⟩⟩,⟨⟨⟨Z160,(R (R Z4966 u87 87) u90 90),Z160,Z160⟩,⟨Z1103,Z5757,Z1103,Z1103⟩,⟨Z2061,Z7586,Z2061,Z2061⟩,Z3596⟩,⟨⟨(R Z347 u87 87),Z5278,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R (R Z1301 u81 81) u90 90),Z6783,(R (R Z1301 u81 81) u90 90),(R (R Z1301 u81 81) u90 90)⟩,(R u107 Z2270 107),(R Z4000 u90 90)⟩,⟨⟨(R u107 Z556 107),(R Z5437 u90 90),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1497,Z7073,Z1497,Z1497⟩,(R u119 (R u113 Z2613 113) 119),Z4500⟩,⟨⟨Z953,(R Z5588 u90 90),Z953,Z953⟩,⟨Z1837,(R (R Z7333 u16 16) u80 80),Z1837,Z1837⟩,(R u124 (R Z3102 u123 123) 124),(R Z4816 u87 87)⟩⟩,⟨⟨⟨Z188,Z5013,Z188,Z188⟩,⟨Z1138,Z5807,Z1138,Z1138⟩,⟨Z2086,Z7676,Z2086,Z2086⟩,Z3671⟩,⟨⟨Z372,Z5320,Z372,Z372⟩,⟨Z1319,Z6851,Z1319,Z1319⟩,(R u109 Z2326 109),Z4100⟩,⟨⟨(R Z612 u80 80),Z5464,(R Z612 u80 80),(R Z612 u80 80)⟩,⟨(R u126 (R u78 Z1555 78) 126),(R (R Z7186 u16 16) u80 80),(R u126 (R u78 Z1555 78) 126),(R u126 (R u78 Z1555 78) 126)⟩,(R u124 Z2674 124),Z4600⟩,⟨⟨Z998,(R Z5620 u90 90),Z998,Z998⟩,⟨Z1886,(R (R Z7368 u16 16) u80 80),Z1886,Z1886⟩,Z3351,Z4845⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),Z4859,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1006,(R Z5633 u90 90),Z1006,Z1006⟩,⟨(R u45 Z1892 45),Z7405,(R u45 Z1892 45),(R u45 Z1892 45)⟩,Z3395⟩,⟨⟨Z193,Z5030,Z193,Z193⟩,⟨Z1154,Z5824,Z1154,Z1154⟩,⟨Z2097,Z7699,Z2097,Z2097⟩,Z3683⟩,⟨⟨Z380,(R Z5328 u87 87),Z380,Z380⟩,⟨Z1324,Z6902,Z1324,Z1324⟩,(R u45 (R u43 Z2383 43) 45),(R Z4200 u87 87)⟩,⟨⟨(R Z617 u80 80),Z5469,(R Z617 u80 80),(R Z617 u80 80)⟩,⟨(R u95 Z1599 95),Z7193,(R u95 Z1599 95),(R u95 Z1599 95)⟩,(R u126 (R u118 Z2774 118) 126),Z4636⟩⟩,⟨⟨⟨(R u1 Z43 1),Z4885,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1030,Z5682,Z1030,Z1030⟩,⟨(R u118 Z1988 118),Z7444,(R u118 Z1988 118),(R u118 Z1988 118)⟩,Z3489⟩,⟨⟨(R Z268 u14 14),Z5211,(R Z268 u14 14),(R Z268 u14 14)⟩,⟨Z1212,Z6306,Z1212,Z1212⟩,Z2201,Z3760⟩,⟨⟨Z406,Z5365,Z406,Z406⟩,⟨(R Z1410 u123 123),Z6935,(R Z1410 u123 123),(R Z1410 u123 123)⟩,(R u113 Z2508 113),Z4300⟩,⟨⟨(R (R (R u78 Z721 78) u80 80) u110 110),(R (R Z5510 u87 87) u90 90),(R (R (R u78 Z721 78) u80 80) u110 110),(R (R (R u78 Z721 78) u80 80) u110 110)⟩,⟨(R (R Z1677 u80 80) u128 128),Z7259,(R (R Z1677 u80 80) u128 128),(R (R Z1677 u80 80) u128 128)⟩,(R u119 (R u118 Z2869 118) 119),Z4741⟩⟩,⟨⟨⟨(R u65 Z116 65),(R Z4952 u87 87),(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R (R Z1089 u81 81) u87 87),Z5728,(R (R Z1089 u81 81) u87 87),(R (R Z1089 u81 81) u87 87)⟩,⟨Z2050,Z7525,Z2050,Z2050⟩,Z3545⟩,⟨⟨Z310,(R Z5242 u90 90),Z310,Z310⟩,⟨Z1246,Z6722,Z1246,Z1246⟩,(R u107 Z2234 107),Z3861⟩,⟨⟨(R u78 Z503 78),(R Z5423 u87 87),(R u78 Z503 78),(R u78 Z503 78)⟩,⟨(R u124 Z1458 124),Z7004,(R u124 Z1458 124),(R u124 Z1458 124)⟩,(R u118 (R u113 Z2553 113) 118),(R Z4408 u87 87)⟩,⟨⟨Z905,(R Z5547 u87 87),Z905,Z905⟩,⟨Z1780,(R (R Z7311 u16 16) u80 80),Z1780,Z1780⟩,(R u126 (R u124 Z2984 124) 126),(R Z4786 u90 90)⟩⟩,⟨⟨⟨Z175,(R Z4981 u90 90),Z175,Z175⟩,⟨(R Z1117 u54 54),Z5769,(R Z1117 u54 54),(R Z1117 u54 54)⟩,⟨Z2066,Z7600,Z2066,Z2066⟩,Z3616⟩,⟨⟨(R Z352 u87 87),Z5288,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1308,Z6800,Z1308,Z1308⟩,(R u107 Z2275 107),Z4020⟩,⟨⟨Z579,Z5445,Z579,Z579⟩,⟨(R Z1517 u125 125),Z7138,(R Z1517 u125 125),(R Z1517 u125 125)⟩,(R Z2650 u60 60),Z4532⟩,⟨⟨(R (R Z984 u81 81) u87 87),(R Z5602 u90 90),(R (R Z984 u81 81) u87 87),(R (R Z984 u81 81) u87 87)⟩,⟨Z1859,(R (R Z7341 u16 16) u80 80),Z1859,Z1859⟩,(R u64 Z3284 64),(R Z4827 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4863,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1017,(R Z5643 u90 90),Z1017,Z1017⟩,⟨(R u109 Z1931 109),Z7414,(R u109 Z1931 109),(R u109 Z1931 109)⟩,Z3418⟩,⟨⟨(R u65 Z221 65),Z5038,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R (R Z1172 u31 31) u55 55),Z5853,(R (R Z1172 u31 31) u55 55),(R (R Z1172 u31 31) u55 55)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7736,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3690⟩,⟨⟨Z386,(R Z5336 u87 87),Z386,Z386⟩,⟨Z1330,(R (R Z6917 u16 16) u80 80),Z1330,Z1330⟩,(R u64 Z2449 64),Z4216⟩,⟨⟨(R u109 (R u78 Z651 78) 109),Z5476,(R u109 (R u78 Z651 78) 109),(R u109 (R u78 Z651 78) 109)⟩,⟨(R u127 (R u95 Z1611 95) 127),Z7217,(R u127 (R u95 Z1611 95) 127),(R u127 (R u95 Z1611 95) 127)⟩,(R u126 (R u118 Z2780 118) 126),Z4676⟩⟩,⟨⟨⟨(R u65 Z63 65),Z4921,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1034,Z5693,Z1034,Z1034⟩,⟨Z2018,Z7456,Z2018,Z2018⟩,Z3496⟩,⟨⟨(R u78 Z281 78),Z5215,(R u78 Z281 78),(R u78 Z281 78)⟩,⟨Z1218,Z6378,Z1218,Z1218⟩,(R Z2206 u110 110),Z3764⟩,⟨⟨(R u65 Z440 65),Z5369,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨Z1416,Z6959,Z1416,Z1416⟩,(R u113 Z2518 113),Z4328⟩,⟨⟨(R Z746 u16 16),(R (R Z5516 u87 87) u90 90),(R Z746 u16 16),(R Z746 u16 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),(R (R Z7294 u16 16) u80 80),(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,Z2893,Z4747⟩⟩,⟨⟨⟨(R u65 Z126 65),Z4956,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R (R (R Z1094 u81 81) u87 87) u117 117),Z5738,(R (R (R Z1094 u81 81) u87 87) u117 117),(R (R (R Z1094 u81 81) u87 87) u117 117)⟩,⟨Z2054,Z7552,Z2054,Z2054⟩,Z3569⟩,⟨⟨Z328,Z5253,Z328,Z328⟩,⟨(R Z1251 u87 87),(R (R Z6766 u16 16) u80 80),(R Z1251 u87 87),(R Z1251 u87 87)⟩,(R u43 Z2243 43),Z3881⟩,⟨⟨(R u43 Z522 43),(R Z5427 u87 87),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1471,(R (R Z7055 u16 16) u80 80),Z1471,Z1471⟩,(R u113 Z2557 113),(R Z4452 u90 90)⟩,⟨⟨(R (R Z930 u81 81) u90 90),(R Z5561 u87 87),(R (R Z930 u81 81) u90 90),(R (R Z930 u81 81) u90 90)⟩,⟨(R u43 Z1789 43),(R (R Z7322 u16 16) u80 80),(R u43 Z1789 43),(R u43 Z1789 43)⟩,(R u124 Z3092 124),(R Z4800 u90 90)⟩⟩,⟨⟨⟨Z180,Z4998,Z180,Z180⟩,⟨Z1129,Z5779,Z1129,Z1129⟩,⟨Z2070,Z7641,Z2070,Z2070⟩,Z3620⟩,⟨⟨Z357,Z5303,Z357,Z357⟩,⟨Z1312,Z6823,Z1312,Z1312⟩,(R u45 Z2299 45),Z4036⟩,⟨⟨Z589,Z5449,Z589,Z589⟩,⟨Z1524,(R (R Z7173 u16 16) u80 80),Z1524,Z1524⟩,(R u124 Z2663 124),Z4560⟩,⟨⟨Z989,(R Z5609 u90 90),Z989,Z989⟩,⟨Z1867,(R (R Z7351 u16 16) u80 80),Z1867,Z1867⟩,Z3317,(R Z4831 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4870,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1021,Z5659,Z1021,Z1021⟩,⟨(R Z1964 u54 54),Z7425,(R Z1964 u54 54),(R Z1964 u54 54)⟩,Z3439⟩,⟨⟨(R u65 Z231 65),Z5193,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨Z1204,Z6190,Z1204,Z1204⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7777,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3712⟩,⟨⟨Z395,(R Z5344 u90 90),Z395,Z395⟩,⟨Z1375,(R (R Z6922 u16 16) u80 80),Z1375,Z1375⟩,(R (R (R (R Z2484 u80 80) u110 110) u111 111) u128 128),Z4232⟩,⟨⟨(R u109 Z659 109),Z5483,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1625,Z7232,Z1625,Z1625⟩,(R u127 (R u119 Z2830 119) 127),Z4696⟩⟩,⟨⟨⟨(R u65 Z67 65),Z4926,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1039,Z5710,Z1039,Z1039⟩,⟨(R u119 Z2025 119),Z7492,(R u119 Z2025 119),(R u119 Z2025 119)⟩,Z3517⟩,⟨⟨(R u78 Z288 78),(R (R Z5222 u87 87) u90 90),(R u78 Z288 78),(R u78 Z288 78)⟩,⟨Z1224,Z6466,Z1224,Z1224⟩,(R u43 Z2222 43),Z3800⟩,⟨⟨Z459,Z5393,Z459,Z459⟩,⟨Z1425,Z6971,Z1425,Z1425⟩,(R u49 Z2526 49),Z4344⟩,⟨⟨(R u95 Z764 95),(R Z5532 u87 87),(R u95 Z764 95),(R u95 Z764 95)⟩,⟨Z1746,(R (R Z7298 u16 16) u80 80),Z1746,Z1746⟩,Z2946,Z4772⟩⟩,⟨⟨⟨Z141,Z4960,Z141,Z141⟩,⟨Z1098,Z5754,Z1098,Z1098⟩,⟨Z2058,Z7576,Z2058,Z2058⟩,Z3591⟩,⟨⟨Z335,Z5264,Z335,Z335⟩,⟨Z1255,(R (R Z6773 u16 16) u80 80),Z1255,Z1255⟩,(R u43 Z2249 43),Z3976⟩,⟨⟨(R u107 Z547 107),(R Z5434 u90 90),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R Z1488 u31 31),(R (R Z7059 u16 16) u80 80),(R Z1488 u31 31),(R Z1488 u31 31)⟩,(R u119 (R u113 Z2602 113) 119),Z4488⟩,⟨⟨(R (R Z934 u81 81) u90 90),(R Z5572 u87 87),(R (R Z934 u81 81) u90 90),(R (R Z934 u81 81) u90 90)⟩,⟨(R u107 Z1819 107),(R (R Z7327 u16 16) u80 80),(R u107 Z1819 107),(R u107 Z1819 107)⟩,(R (R u124 (R Z3099 u123 123) 124) u128 128),Z4809⟩⟩,⟨⟨⟨Z185,Z5007,Z185,Z185⟩,⟨(R u118 Z1134 118),Z5792,(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨Z2081,Z7654,Z2081,Z2081⟩,Z3637⟩,⟨⟨Z365,Z5316,Z365,Z365⟩,⟨Z1316,Z6842,Z1316,Z1316⟩,(R u45 Z2311 45),Z4076⟩,⟨⟨Z599,Z5458,Z599,Z599⟩,⟨(R u78 Z1548 78),(R (R Z7178 u16 16) u80 80),(R u78 Z1548 78),(R u78 Z1548 78)⟩,Z2670,Z4576⟩,⟨⟨Z993,(R Z5613 u90 90),Z993,Z993⟩,⟨Z1877,(R (R Z7363 u16 16) u80 80),Z1877,Z1877⟩,Z3326,Z4839⟩⟩⟩,⟨⟨⟨⟨(R u1 Z38 1),Z4878,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1026,Z5667,Z1026,Z1026⟩,⟨(R u118 Z1975 118),Z7434,(R u118 Z1975 118),(R u118 Z1975 118)⟩,Z3464⟩,⟨⟨(R u65 Z239 65),Z5203,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1208,(R (R Z6246 u16 16) u80 80),Z1208,Z1208⟩,Z2176,Z3733⟩,⟨⟨Z402,(R Z5348 u90 90),Z402,Z402⟩,⟨(R u95 Z1387 95),(R (R Z6927 u16 16) u80 80),(R u95 Z1387 95),(R u95 Z1387 95)⟩,(R u49 Z2495 49),(R Z4261 u90 90)⟩,⟨⟨(R u78 Z705 78),Z5490,(R u78 Z705 78),(R u78 Z705 78)⟩,⟨(R (R Z1646 u16 16) u31 31),Z7242,(R (R Z1646 u16 16) u31 31),(R (R Z1646 u16 16) u31 31)⟩,(R u64 Z2858 64),(R Z4737 u87 87)⟩⟩,⟨⟨⟨(R u65 Z71 65),(R Z4939 u90 90),(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1056,Z5720,Z1056,Z1056⟩,⟨(R u119 Z2038 119),Z7507,(R u119 Z2038 119),(R u119 Z2038 119)⟩,Z3538⟩,⟨⟨Z296,(R Z5237 u90 90),Z296,Z296⟩,⟨Z1241,Z6498,Z1241,Z1241⟩,(R u107 Z2226 107),Z3830⟩,⟨⟨(R u78 Z486 78),(R (R Z5418 u87 87) u90 90),(R u78 Z486 78),(R u78 Z486 78)⟩,⟨(R u124 Z1448 124),Z6990,(R u124 Z1448 124),(R u124 Z1448 124)⟩,(R u118 (R u113 Z2549 113) 118),(R Z4384 u87 87)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R Z5536 u87 87),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1771,(R (R Z7305 u16 16) u80 80),Z1771,Z1771⟩,(R Z2971 u62 62),Z4779⟩⟩,⟨⟨⟨Z161,(R Z4968 u87 87),Z161,Z161⟩,⟨Z1106,Z5762,Z1106,Z1106⟩,⟨Z2062,Z7588,Z2062,Z2062⟩,Z3599⟩,⟨⟨Z348,Z5280,Z348,Z348⟩,⟨(R (R Z1302 u81 81) u90 90),Z6784,(R (R Z1302 u81 81) u90 90),(R (R Z1302 u81 81) u90 90)⟩,(R u124 (R u107 Z2271 107) 124),Z4004⟩,⟨⟨(R u107 Z557 107),(R Z5438 u90 90),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1498,Z7086,Z1498,Z1498⟩,(R u119 (R u113 Z2614 113) 119),Z4516⟩,⟨⟨Z954,(R Z5593 u90 90),Z954,Z954⟩,⟨Z1841,(R (R Z7334 u16 16) u80 80),Z1841,Z1841⟩,(R (R u124 (R Z3103 u123 123) 124) u128 128),(R Z4820 u87 87)⟩⟩,⟨⟨⟨Z189,Z5017,Z189,Z189⟩,⟨(R u118 Z1140 118),Z5817,(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨Z2087,Z7688,Z2087,Z2087⟩,Z3672⟩,⟨⟨(R Z374 u16 16),Z5321,(R Z374 u16 16),(R Z374 u16 16)⟩,⟨Z1320,Z6869,Z1320,Z1320⟩,(R (R (R (R u109 Z2328 109) u110 110) u111 111) u125 125),Z4104⟩,⟨⟨(R Z613 u80 80),Z5465,(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R u78 Z1559 78),Z7189,(R u78 Z1559 78),(R u78 Z1559 78)⟩,Z2677,Z4604⟩,⟨⟨Z999,(R Z5621 u90 90),Z999,Z999⟩,⟨Z1887,(R (R Z7377 u16 16) u80 80),Z1887,Z1887⟩,Z3352,Z4849⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4860,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1007,(R Z5634 u90 90),Z1007,Z1007⟩,⟨(R u45 Z1905 45),Z7406,(R u45 Z1905 45),(R u45 Z1905 45)⟩,Z3399⟩,⟨⟨(R u1 Z195 1),Z5031,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1160,Z5828,Z1160,Z1160⟩,⟨Z2099,Z7700,Z2099,Z2099⟩,Z3684⟩,⟨⟨Z382,(R Z5329 u87 87),Z382,Z382⟩,⟨Z1325,Z6906,Z1325,Z1325⟩,(R u45 (R u43 Z2393 43) 45),(R Z4204 u90 90)⟩,⟨⟨Z618,Z5473,Z618,Z618⟩,⟨(R u127 (R u95 Z1602 95) 127),Z7196,(R u127 (R u95 Z1602 95) 127),(R u127 (R u95 Z1602 95) 127)⟩,(R u126 (R u118 Z2775 118) 126),Z4652⟩⟩,⟨⟨⟨(R u1 Z44 1),Z4889,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1031,Z5683,Z1031,Z1031⟩,⟨(R Z1991 u110 110),Z7451,(R Z1991 u110 110),(R Z1991 u110 110)⟩,Z3491⟩,⟨⟨(R Z269 u14 14),Z5212,(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1215,Z6314,Z1215,Z1215⟩,(R Z2202 u110 110),Z3761⟩,⟨⟨(R u1 Z414 1),Z5366,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1413,Z6937,Z1413,Z1413⟩,(R u113 Z2509 113),(R Z4316 u87 87)⟩,⟨⟨(R (R u78 Z722 78) u110 110),(R (R Z5511 u87 87) u90 90),(R (R u78 Z722 78) u110 110),(R (R u78 Z722 78) u110 110)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z7260,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,(R u119 (R u118 Z2870 118) 119),Z4743⟩⟩,⟨⟨⟨(R u65 Z117 65),(R Z4953 u90 90),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R (R (R Z1090 u81 81) u87 87) u117 117),Z5732,(R (R (R Z1090 u81 81) u87 87) u117 117),(R (R (R Z1090 u81 81) u87 87) u117 117)⟩,⟨Z2051,Z7532,Z2051,Z2051⟩,Z3546⟩,⟨⟨Z315,(R Z5243 u90 90),Z315,Z315⟩,⟨Z1247,(R (R Z6732 u16 16) u80 80),Z1247,Z1247⟩,(R u107 Z2239 107),Z3866⟩,⟨⟨(R Z509 u90 90),(R Z5424 u87 87),(R Z509 u90 90),(R Z509 u90 90)⟩,⟨(R u124 Z1459 124),(R (R Z7037 u16 16) u80 80),(R u124 Z1459 124),(R u124 Z1459 124)⟩,(R u118 (R u113 Z2554 113) 118),(R Z4432 u90 90)⟩,⟨⟨Z906,(R Z5554 u87 87),Z906,Z906⟩,⟨Z1781,(R (R Z7318 u16 16) u80 80),Z1781,Z1781⟩,(R u124 Z2986 124),Z4788⟩⟩,⟨⟨⟨Z176,(R Z4986 u90 90),Z176,Z176⟩,⟨Z1124,Z5770,Z1124,Z1124⟩,⟨Z2067,Z7613,Z2067,Z2067⟩,Z3617⟩,⟨⟨Z353,Z5293,Z353,Z353⟩,⟨Z1309,Z6801,Z1309,Z1309⟩,(R u124 (R u107 Z2276 107) 124),Z4024⟩,⟨⟨(R Z586 u16 16),Z5446,(R Z586 u16 16),(R Z586 u16 16)⟩,⟨Z1519,Z7139,Z1519,Z1519⟩,Z2651,Z4536⟩,⟨⟨(R (R Z985 u81 81) u87 87),(R Z5603 u90 90),(R (R Z985 u81 81) u87 87),(R (R Z985 u81 81) u87 87)⟩,⟨Z1862,(R (R Z7343 u16 16) u80 80),Z1862,Z1862⟩,(R u64 (R (R (R Z3285 u60 60) u62 62) u63 63) 64),(R Z4828 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4864,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1018,Z5653,Z1018,Z1018⟩,⟨(R Z1939 u117 117),Z7421,(R Z1939 u117 117),(R Z1939 u117 117)⟩,Z3432⟩,⟨⟨(R u65 Z225 65),Z5042,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨(R (R Z1173 u31 31) u55 55),Z6066,(R (R Z1173 u31 31) u55 55),(R (R Z1173 u31 31) u55 55)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7739,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3707⟩,⟨⟨Z389,(R Z5340 u90 90),Z389,Z389⟩,⟨Z1360,(R (R Z6919 u16 16) u80 80),Z1360,Z1360⟩,(R u64 Z2452 64),Z4220⟩,⟨⟨(R u109 (R u78 Z653 78) 109),Z5477,(R u109 (R u78 Z653 78) 109),(R u109 (R u78 Z653 78) 109)⟩,⟨(R u127 (R u95 Z1614 95) 127),Z7225,(R u127 (R u95 Z1614 95) 127),(R u127 (R u95 Z1614 95) 127)⟩,(R u118 (R Z2783 u117 117) 118),Z4680⟩⟩,⟨⟨⟨(R u65 Z64 65),Z4922,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1036,Z5694,Z1036,Z1036⟩,⟨(R Z2020 u55 55),Z7459,(R Z2020 u55 55),(R Z2020 u55 55)⟩,Z3498⟩,⟨⟨(R u78 Z282 78),Z5216,(R u78 Z282 78),(R u78 Z282 78)⟩,⟨Z1219,Z6402,Z1219,Z1219⟩,(R u43 Z2212 43),Z3769⟩,⟨⟨(R u65 Z446 65),Z5378,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1419,Z6960,Z1419,Z1419⟩,(R (R u113 (R Z2521 u81 81) 113) u117 117),Z4329⟩,⟨⟨(R (R Z747 u16 16) u31 31),(R (R Z5517 u87 87) u90 90),(R (R Z747 u16 16) u31 31),(R (R Z747 u16 16) u31 31)⟩,⟨Z1731,(R (R Z7295 u16 16) u80 80),Z1731,Z1731⟩,(R u49 Z2902 49),Z4768⟩⟩,⟨⟨⟨(R u65 Z127 65),Z4957,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1095,Z5739,Z1095,Z1095⟩,⟨Z2055,Z7567,Z2055,Z2055⟩,Z3572⟩,⟨⟨Z330,Z5254,Z330,Z330⟩,⟨(R Z1252 u87 87),(R (R Z6767 u16 16) u80 80),(R Z1252 u87 87),(R Z1252 u87 87)⟩,(R u43 Z2244 43),Z3888⟩,⟨⟨(R u43 Z531 43),(R Z5431 u90 90),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1472,(R (R Z7056 u16 16) u80 80),Z1472,Z1472⟩,(R u113 Z2558 113),(R Z4456 u90 90)⟩,⟨⟨(R (R Z931 u81 81) u90 90),(R Z5562 u87 87),(R (R Z931 u81 81) u90 90),(R (R Z931 u81 81) u90 90)⟩,⟨(R u43 Z1802 43),(R (R Z7323 u16 16) u80 80),(R u43 Z1802 43),(R u43 Z1802 43)⟩,(R u124 Z3093 124),Z4801⟩⟩,⟨⟨⟨Z181,Z5003,Z181,Z181⟩,⟨(R u118 Z1130 118),Z5789,(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z2076,Z7643,Z2076,Z2076⟩,Z3632⟩,⟨⟨Z359,(R Z5313 u87 87),Z359,Z359⟩,⟨Z1313,Z6824,Z1313,Z1313⟩,(R u45 Z2301 45),Z4056⟩,⟨⟨(R Z590 u16 16),Z5450,(R Z590 u16 16),(R Z590 u16 16)⟩,⟨Z1530,(R (R Z7175 u16 16) u80 80),Z1530,Z1530⟩,Z2664,Z4564⟩,⟨⟨Z990,(R Z5610 u90 90),Z990,Z990⟩,⟨Z1870,(R (R Z7353 u16 16) u80 80),Z1870,Z1870⟩,Z3319,(R Z4832 u90 90)⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u81 81),Z4872,(R (R u65 Z34 65) u81 81),(R (R u65 Z34 65) u81 81)⟩,⟨Z1022,Z5664,Z1022,Z1022⟩,⟨Z1965,Z7428,Z1965,Z1965⟩,Z3460⟩,⟨⟨(R u65 Z232 65),(R Z5195 u90 90),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1205,Z6198,Z1205,Z1205⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7782,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3713⟩,⟨⟨Z398,(R Z5345 u90 90),Z398,Z398⟩,⟨(R Z1381 u31 31),(R (R Z6923 u16 16) u80 80),(R Z1381 u31 31),(R Z1381 u31 31)⟩,(R (R (R (R Z2485 u80 80) u110 110) u111 111) u128 128),Z4236⟩,⟨⟨(R u109 Z664 109),Z5484,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R u64 Z1638 64),Z7236,(R u64 Z1638 64),(R u64 Z1638 64)⟩,(R u119 (R (R Z2836 u87 87) u117 117) 119),Z4734⟩⟩,⟨⟨⟨(R u65 Z68 65),Z4933,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1040,Z5711,Z1040,Z1040⟩,⟨Z2026,Z7501,Z2026,Z2026⟩,Z3519⟩,⟨⟨Z289,(R Z5227 u87 87),Z289,Z289⟩,⟨Z1227,Z6470,Z1227,Z1227⟩,(R u43 Z2223 43),Z3809⟩,⟨⟨Z463,Z5403,Z463,Z463⟩,⟨Z1427,Z6973,Z1427,Z1427⟩,(R u49 Z2530 49),Z4348⟩,⟨⟨(R u95 Z767 95),(R Z5533 u87 87),(R u95 Z767 95),(R u95 Z767 95)⟩,⟨Z1754,(R (R Z7300 u16 16) u80 80),Z1754,Z1754⟩,Z2956,Z4773⟩⟩,⟨⟨⟨Z158,Z4961,Z158,Z158⟩,⟨Z1100,Z5755,Z1100,Z1100⟩,⟨Z2059,Z7578,Z2059,Z2059⟩,Z3593⟩,⟨⟨Z341,Z5273,Z341,Z341⟩,⟨Z1296,Z6779,Z1296,Z1296⟩,(R u43 Z2251 43),Z3984⟩,⟨⟨(R u107 Z548 107),(R Z5435 u90 90),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R Z1490 u31 31),(R (R Z7062 u16 16) u80 80),(R Z1490 u31 31),(R Z1490 u31 31)⟩,(R u113 Z2604 113),Z4492⟩,⟨⟨Z936,(R Z5573 u87 87),Z936,Z936⟩,⟨(R u107 Z1828 107),(R (R Z7330 u16 16) u80 80),(R u107 Z1828 107),(R u107 Z1828 107)⟩,(R (R u124 (R Z3100 u123 123) 124) u128 128),(R (R Z4813 u87 87) u90 90)⟩⟩,⟨⟨⟨Z186,Z5008,Z186,Z186⟩,⟨(R u118 Z1136 118),Z5797,(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨Z2082,Z7655,Z2082,Z2082⟩,Z3654⟩,⟨⟨Z366,Z5317,Z366,Z366⟩,⟨Z1317,Z6846,Z1317,Z1317⟩,(R u45 Z2312 45),Z4084⟩,⟨⟨Z605,Z5459,Z605,Z605⟩,⟨(R u78 Z1553 78),(R (R Z7179 u16 16) u80 80),(R u78 Z1553 78),(R u78 Z1553 78)⟩,(R u124 Z2671 124),Z4592⟩,⟨⟨Z995,(R Z5618 u90 90),Z995,Z995⟩,⟨Z1884,(R (R Z7364 u16 16) u80 80),Z1884,Z1884⟩,Z3337,Z4843⟩⟩⟩,⟨⟨⟨⟨(R u1 Z39 1),Z4879,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1027,Z5668,Z1027,Z1027⟩,⟨(R u118 Z1979 118),Z7435,(R u118 Z1979 118),(R u118 Z1979 118)⟩,Z3465⟩,⟨⟨Z247,Z5204,Z247,Z247⟩,⟨Z1209,(R (R Z6254 u16 16) u80 80),Z1209,Z1209⟩,Z2177,Z3756⟩,⟨⟨(R Z403 u80 80),Z5352,(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u95 Z1391 95),(R (R Z6930 u16 16) u80 80),(R u95 Z1391 95),(R u95 Z1391 95)⟩,(R u49 Z2503 49),(R Z4263 u90 90)⟩,⟨⟨(R u78 Z714 78),Z5494,(R u78 Z714 78),(R u78 Z714 78)⟩,⟨(R u95 Z1652 95),Z7248,(R u95 Z1652 95),(R u95 Z1652 95)⟩,(R u64 Z2860 64),(R Z4738 u90 90)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z4946,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1057,Z5721,Z1057,Z1057⟩,⟨(R u119 Z2041 119),Z7510,(R u119 Z2041 119),(R u119 Z2041 119)⟩,Z3540⟩,⟨⟨Z300,(R Z5238 u90 90),Z300,Z300⟩,⟨Z1242,Z6510,Z1242,Z1242⟩,(R u107 Z2228 107),Z3847⟩,⟨⟨(R u78 Z492 78),(R Z5420 u87 87),(R u78 Z492 78),(R u78 Z492 78)⟩,⟨(R u124 Z1449 124),Z6999,(R u124 Z1449 124),(R u124 Z1449 124)⟩,(R u113 Z2550 113),(R Z4388 u87 87)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5537 u87 87),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1772,(R (R Z7308 u16 16) u80 80),Z1772,Z1772⟩,(R u126 (R u124 Z2973 124) 126),Z4780⟩⟩,⟨⟨⟨Z164,(R Z4973 u87 87),Z164,Z164⟩,⟨Z1107,Z5763,Z1107,Z1107⟩,⟨Z2063,Z7595,Z2063,Z2063⟩,Z3613⟩,⟨⟨(R Z349 u87 87),Z5281,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R Z1304 u81 81) u90 90),Z6788,(R (R Z1304 u81 81) u90 90),(R (R Z1304 u81 81) u90 90)⟩,(R u107 Z2272 107),Z4008⟩,⟨⟨Z559,(R Z5439 u90 90),Z559,Z559⟩,⟨Z1500,Z7098,Z1500,Z1500⟩,(R u113 Z2617 113),Z4520⟩,⟨⟨Z959,(R Z5594 u90 90),Z959,Z959⟩,⟨Z1849,(R (R Z7336 u16 16) u80 80),Z1849,Z1849⟩,(R u45 Z3125 45),(R Z4821 u87 87)⟩⟩,⟨⟨⟨Z190,Z5024,Z190,Z190⟩,⟨Z1142,Z5818,Z1142,Z1142⟩,⟨Z2088,Z7691,Z2088,Z2088⟩,Z3675⟩,⟨⟨(R Z375 u16 16),Z5322,(R Z375 u16 16),(R Z375 u16 16)⟩,⟨Z1321,(R (R Z6885 u16 16) u80 80),Z1321,Z1321⟩,(R u45 Z2330 45),Z4108⟩,⟨⟨(R Z614 u80 80),Z5466,(R Z614 u80 80),(R Z614 u80 80)⟩,⟨(R u126 Z1560 126),Z7190,(R u126 Z1560 126),(R u126 Z1560 126)⟩,(R (R Z2705 u54 54) u55 55),Z4608⟩,⟨⟨Z1001,(R Z5627 u90 90),Z1001,Z1001⟩,⟨Z1888,(R (R Z7386 u16 16) u80 80),Z1888,Z1888⟩,Z3375,Z4853⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p19455 ok19455)
