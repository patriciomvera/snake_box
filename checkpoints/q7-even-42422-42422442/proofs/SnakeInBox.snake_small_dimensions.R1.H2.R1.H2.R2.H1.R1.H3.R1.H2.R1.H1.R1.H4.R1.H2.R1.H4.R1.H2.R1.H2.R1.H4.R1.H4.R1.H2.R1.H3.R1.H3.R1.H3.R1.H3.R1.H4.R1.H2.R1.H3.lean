import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1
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
private def s15607 : Store4 := (node (node (node (node (node (node (lf 77978150488493595035746308) (lf 837756397747126302) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 97318390292645) (lf 6494019617145101828134) (lf 97318390292645) (lf 97318390292645)) (lf 843877) (lf 107215269986344)) (node (node (lf 1155085) (lf 1144026467618357300) (lf 1155085) (lf 1155085)) (node (lf 864788446912544936) (lf 1062977068562481220) (lf 864788446912544936) (lf 864788446912544936)) (lf 1957999) (lf 1144006673992843280)) (node (node (lf 83417800140907063963435012) (lf 1044931879700398088) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 138001260109995) (lf 3178761) (lf 810743593928343576)) (node (node (lf 88859811120682653817520134) (lf 6493920524759159963662) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (lf 112163408068740) (lf 3490125) (lf 918829986595848220))) (node (node (node (lf 1409359877) (lf 6641611585233067819048) (lf 1409359877) (lf 1409359877)) (node (lf 1433647) (lf 1044932981493743658) (lf 1433647) (lf 1433647)) (lf 8929278100447367282850) (lf 13087801428)) (node (node (lf 1171471) (lf 927847088837476410) (lf 1171471) (lf 1171471)) (lf 64325524299827) (lf 1990771) (lf 864793392700669968)) (node (node (lf 3959676955) (lf 1044913188270882828) (lf 3959676955) (lf 3959676955)) (lf 139100906021045) (lf 3375389) (lf 138550679355416)) (node (node (lf 128104984289447) (lf 8707601874500905631764) (lf 128104984289447) (lf 128104984289447)) (lf 59928551661581) (lf 3318163) (lf 100061195714588))) (node (node (node (lf 13221798021) (lf 7527109346167288709164) (lf 13221798021) (lf 13221798021)) (node (lf 97318524510351) (lf 6936777509209513541680) (lf 97318524510351) (lf 97318524510351)) (lf 7449927719) (lf 837748699420622864)) (node (node (lf 7600842271574581174406) (lf 139654889832524) (lf 7600842271574581174406) (lf 7600842271574581174406)) (lf 12148056213) (lf 25233899636) (lf 98959536390168)) (node (node (lf 10671571086) (lf 8781388846397831544844) (lf 10671571086) (lf 10671571086)) (lf 106115691405495) (lf 3244331) (lf 113255335444504)) (node (node (lf 90068884532267569981440010) (lf 7231970434992514236436) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (lf 12322920488879339913230) (lf 3219847) (lf 139651667558428))) (node (node (node (lf 92918464454791) (lf 927847088032170030) (lf 92918464454791) (lf 92918464454791)) (node (lf 3288719405) (lf 8707709977384637136946) (lf 3288719405) (lf 3288719405)) (lf 16040943819) (lf 138548129005584)) (node (node (lf 11879456911) (lf 6272559592575707807752) (lf 11879456911) (lf 11879456911)) (lf 12215287976) (lf 139104597409980) (lf 139648580173848)) (node (node (lf 1400995) (lf 6936777489418304241676) (lf 1400995) (lf 1400995)) (lf 140200551833775) (lf 3359035) (lf 918826688060915740)) (node (node (lf 24741897609229) (lf 6936768495413189017636) (lf 24741897609229) (lf 24741897609229)) (lf 12618104422855913029654) (lf 12886237208) (lf 1144009973467299870)))) (node (node (node (node (lf 1335429) (lf 105563720155166) (lf 1335429) (lf 1335429)) (node (lf 130303739125925) (lf 1044931881713664038) (lf 130303739125925) (lf 130303739125925)) (lf 1990885) (lf 837765192699297838)) (node (node (lf 42334217805837) (lf 139650057011252) (lf 42334217805837) (lf 42334217805837)) (lf 864788446778294416) (lf 140203773452495) (lf 7527046280379342618640)) (node (node (lf 98966046916740) (lf 7231970428395444469768) (lf 98966046916740) (lf 98966046916740)) (lf 9224227824150619963546) (lf 3326221) (lf 139649654046744)) (node (node (lf 8486285992611741450374) (lf 6936741461720796839950) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 647239) (lf 3457359) (lf 819754091852234780))) (node (node (node (lf 4630618117) (lf 927847087629516840) (lf 4630618117) (lf 4630618117)) (node (lf 61026184060971) (lf 7231970447087142141994) (lf 61026184060971) (lf 61026184060971)) (lf 6778560549) (lf 139651668533324)) (node (node (lf 43433863667727) (lf 139650459664442) (lf 43433863667727) (lf 43433863667727)) (lf 33538661720085) (lf 2007157) (lf 927847086018904080)) (node (node (lf 12550627475) (lf 6936642381429482881036) (lf 12550627475) (lf 12550627475)) (lf 139101174472877) (lf 3490079) (lf 927843783054671896)) (node (node (lf 97318121808009) (lf 6494019607249497178132) (lf 97318121808009) (lf 97318121808009)) (lf 12249124504285601153036) (lf 3441009) (lf 918836583665713180))) (node (node (node (lf 2617319431) (lf 7600977387255553949740) (lf 2617319431) (lf 2617319431)) (node (lf 131403519221927) (lf 8707709976285125509168) (lf 131403519221927) (lf 131403519221927)) (lf 130857454854310) (lf 79170474541072)) (node (node (lf 26939175854093) (lf 127552476307464) (lf 26939175854093) (lf 26939175854093)) (lf 1499191) (lf 16980599019) (lf 112155286536216)) (node (node (lf 104464276209806) (lf 6936741460621285212172) (lf 104464276209806) (lf 104464276209806)) (lf 106115691372719) (lf 3506477) (lf 17046339608)) (node (node (lf 129205167055019) (lf 1044942875622146068) (lf 129205167055019) (lf 129205167055019)) (lf 1695889) (lf 79169333690384) (lf 16912121884))) (node (node (node (lf 756683911430455428) (lf 1144026467215704110) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288703017) (lf 1044939579771568188) (lf 3288703017) (lf 3288703017)) (lf 1941613) (lf 6862900443329807499280)) (node (node (lf 11879456905) (lf 6493992579054663139336) (lf 11879456905) (lf 11879456905)) (lf 34638710399027) (lf 17114710206) (lf 837761893560287256)) (node (node (lf 88255274378863047984037892) (lf 8707709956493916209164) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 9371806279240076607646) (lf 3350935) (lf 810742494416699420)) (node (node (lf 59926403964941) (lf 9002803831672416895012) (lf 59926403964941) (lf 59926403964941)) (lf 1007691) (lf 17047248920) (lf 7527082316872943042590)))) (node (node (node (node (lf 1597575) (lf 1135019266887221278) (lf 1597575) (lf 1597575)) (node (lf 130304812916909) (lf 1071984265803972646) (lf 130304812916909) (lf 130304812916909)) (lf 1990887) (lf 138550546030644)) (node (node (lf 95117487743109) (lf 927847088569040950) (lf 95117487743109) (lf 95117487743109)) (lf 102816485367955) (lf 1144045712696983726) (lf 6641611572038928285712)) (node (node (lf 12080816260) (lf 9002857859474782650376) (lf 12080816260) (lf 12080816260)) (lf 33539064504349) (lf 3178773) (lf 927840484519739416)) (node (node (lf 26940786663461) (lf 1044938477172916238) (lf 26940786663461) (lf 26940786663461)) (lf 22012280840) (lf 3473749) (lf 927840484519739420))) (node (node (node (lf 9463472261) (lf 1144026466813050920) (lf 9463472261) (lf 9463472261)) (node (lf 25841409253391) (lf 9002857878166480322602) (lf 25841409253391) (lf 25841409253391)) (lf 15638241445) (lf 17047716035)) (node (node (lf 87420906365063) (lf 139651668508748) (lf 87420906365063) (lf 87420906365063)) (lf 11363464594523139899412) (lf 139104664461493) (lf 1135019265947697168)) (node (node (lf 1946329101) (lf 9002677717688710758412) (lf 1946329101) (lf 1946329101)) (lf 1135011022429913260) (lf 3227941) (lf 112163071557656)) (node (node (lf 128104447385737) (lf 8707628896098669903892) (lf 128104447385737) (lf 128104447385737)) (lf 15906480325) (lf 3375481) (lf 139650459451420))) (node (node (node (lf 11208351879) (lf 139649520140332) (lf 11208351879) (lf 11208351879)) (node (lf 96218744414351) (lf 1044942877501194288) (lf 96218744414351) (lf 96218744414351)) (lf 128108541542568) (lf 756683904920027152)) (node (node (lf 1140957193) (lf 130857453862995) (lf 1140957193) (lf 1140957193)) (lf 12282388647) (lf 17114816699) (lf 17045880856)) (node (node (lf 1946361873) (lf 8707628891700623392780) (lf 1946361873) (lf 1946361873)) (lf 140200686117039) (lf 3375413) (lf 819741997224149020)) (node (node (lf 8633913990596238000266) (lf 6936723459416915230756) (lf 8633913990596238000266) (lf 8633913990596238000266)) (lf 64327135043605) (lf 711647910458277904) (lf 7527028273677414498334))) (node (node (node (lf 1006739467) (lf 819754093865517108) (lf 1006739467) (lf 1006739467)) (node (lf 106114751783085) (lf 8707746011679214305340) (lf 106114751783085) (lf 106114751783085)) (lf 139104127590605) (lf 1134993977179881488)) (node (node (lf 10403094675) (lf 8781388844198808289288) (lf 10403094675) (lf 10403094675)) (lf 94902964506261946789871642) (lf 3252619) (lf 138549739716632)) (node (node (lf 6641602578041397330052) (lf 1044939576550342668) (lf 6641602578041397330052) (lf 6641602578041397330052)) (lf 12953559217) (lf 3375433) (lf 918828887084204060)) (node (node (lf 33538393350157) (lf 1044938478649311268) (lf 33538393350157) (lf 33538393350157)) (lf 1663131) (lf 113262784528412) (lf 1144013272002232350)))) (node (node (node (node (lf 1597587) (lf 139648580616222) (lf 1597587) (lf 1597587)) (node (lf 8707709976289488486564) (lf 8707655929791062081578) (lf 8707709976289488486564) (lf 8707709976289488486564)) (lf 1925315) (lf 139650460311610)) (node (node (lf 7527046280383705464964) (lf 1144026467752575030) (lf 7527046280383705464964) (lf 7527046280383705464964)) (lf 8929061901273685835922) (lf 909421) (lf 1135006071807967248)) (node (node (lf 1677893641) (lf 6051171644292049518604) (lf 1677893641) (lf 1677893641)) (lf 106115557187765) (lf 3408153) (lf 837769590141796376)) (node (node (lf 1333091880732508168) (lf 6272631656766815633428) (lf 1333091880732508168) (lf 1333091880732508168)) (lf 13758980235) (lf 3408215) (lf 837769590141796380))) (node (node (node (lf 10000375941) (lf 1135006073687015468) (lf 10000375941) (lf 10000375941)) (node (lf 61026049777679) (lf 9002866885365735079978) (lf 61026049777679) (lf 61026049777679)) (lf 16443547845) (lf 774698303697911824)) (node (node (lf 113811198828687) (lf 16913006676) (lf 113811198828687) (lf 113811198828687)) (lf 16443154611) (lf 134706416615604) (lf 139654889340944)) (node (node (lf 1302559) (lf 6936714439023520940044) (lf 1302559) (lf 1302559)) (lf 34638576148511) (lf 3211559) (lf 17047224344)) (node (node (lf 15637749897) (lf 8707655917696434176020) (lf 15637749897) (lf 15637749897)) (lf 1695823) (lf 3473785) (lf 16913006620))) (node (node (node (lf 1677860873) (lf 810743596075876398) (lf 1677860873) (lf 1677860873)) (node (lf 8781442908838841073806) (lf 1099005864239333424) (lf 8781442908838841073806) (lf 8781442908838841073806)) (lf 16040960235) (lf 837748699420655632)) (node (node (lf 79724190736521) (lf 7231754255613330292744) (lf 79724190736521) (lf 79724190736521)) (lf 12953510057) (lf 139105000128748) (lf 105563719712792)) (node (node (lf 352291) (lf 7231916387398939181068) (lf 352291) (lf 352291)) (lf 105015911243935) (lf 3408183) (lf 86867055984668)) (node (node (lf 33538393350187) (lf 6936741473815424745508) (lf 33538393350187) (lf 33538393350187)) (lf 12544308434414017740820) (lf 138551552507920) (lf 1135001674700914718))) (node (node (node (lf 11476770955) (lf 927847088434823220) (lf 11476770955) (lf 11476770955)) (node (lf 106114751766697) (lf 8781713131959281877052) (lf 106114751766697) (lf 106114751766697)) (lf 1135037413930598572) (lf 6862945479326081286160)) (node (node (lf 29139004497941) (lf 1044928581165465608) (lf 29139004497941) (lf 29139004497941)) (lf 105015911276715) (lf 3350935) (lf 918828887084204056)) (node (node (lf 8412526040113556504708) (lf 1062977064804384780) (lf 8412526040113556504708) (lf 8412526040113556504708)) (lf 1663171) (lf 3375437) (lf 139649519812636)) (node (node (lf 59927477723173) (lf 8707718976887310499876) (lf 59927477723173) (lf 59927477723173)) (lf 6241820701) (lf 107215269904414) (lf 1135007172259135518))))) (node (node (node (node (node (lf 1106053) (lf 1135009371282423838) (lf 1106053) (lf 1106053)) (node (lf 97318390292621) (lf 6936741474914936373286) (lf 97318390292621) (lf 97318390292621)) (lf 106994141370981130044981282) (lf 927848736896958504)) (node (node (lf 24740957921293) (lf 927840484922605620) (lf 24740957921293) (lf 24740957921293)) (node (lf 797232803100295312) (lf 1099008067020685420) (lf 797232803100295312) (lf 797232803100295312)) (lf 7449731119) (lf 6715389541134645952528)) (node (node (lf 83418980732527781374738436) (lf 8707655911099364409352) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 7010609527555859234970) (lf 3178765) (lf 105564793585688)) (node (node (lf 88859811120685952352403462) (lf 6936714440123032567822) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (lf 1026932878448541828) (lf 3359055) (lf 95663149137948))) (node (node (node (lf 2483101701) (lf 864786797241417768) (lf 2483101701) (lf 2483101701)) (node (lf 26941189349415) (lf 8707664936990316838954) (lf 26941189349415) (lf 26941189349415)) (lf 7315693605) (lf 16913031360)) (node (node (lf 25840603766799) (lf 138551351525434) (lf 25840603766799) (lf 25840603766799)) (lf 29140480991253) (lf 7852679219) (lf 7527109330774125920272)) (node (node (lf 10671579283) (lf 8707502790911056789516) (lf 10671579283) (lf 10671579283)) (lf 139100906021037) (lf 3440925) (lf 139650190983192)) (node (node (lf 11342766217) (lf 9002749779680795328532) (lf 11342766217) (lf 11342766217)) (lf 12249124504285601153092) (lf 3514795) (lf 138550679355420))) (node (node (node (lf 7231862348606289805445) (lf 918839888643194924) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 131403519221931) (lf 7010609521500759752752) (lf 131403519221931) (lf 131403519221931)) (lf 16040927463) (lf 105562780139536)) (node (node (lf 1187857) (lf 139651801841742) (lf 1187857) (lf 1187857)) (lf 16443154597) (lf 2056315) (lf 100059182235672)) (node (node (lf 12751986842) (lf 6936723446222775697420) (lf 12751986842) (lf 12751986842)) (lf 106115691405487) (lf 3260715) (lf 138552290164760)) (node (node (lf 102816082665643) (lf 1044938477575569428) (lf 102816082665643) (lf 102816082665643)) (lf 16040714383) (lf 3416479) (lf 113255335444508))) (node (node (node (lf 92918464454789) (lf 105564793897006) (lf 92918464454789) (lf 92918464454789)) (node (lf 3288719401) (lf 9002857882564526833714) (lf 3288719401) (lf 3288719401)) (lf 16040943787) (lf 139647640633360)) (node (node (lf 97316510998665) (lf 6936642379230459625480) (lf 97316510998665) (lf 97316510998665)) (lf 12886393000) (lf 17114808558) (lf 774711497837576216)) (node (node (lf 1466531) (lf 7010609501709550452748) (lf 1466531) (lf 1466531)) (lf 140200551833759) (lf 3391803) (lf 927833887449874460)) (node (node (lf 59926403964965) (lf 7010555471708161441828) (lf 59926403964965) (lf 59926403964965)) (lf 778333) (lf 13087801368) (lf 6715425577628246376478)))) (node (node (node (node (lf 1597573) (lf 138551351296030) (lf 1597573) (lf 1597573)) (node (lf 130303739125901) (lf 1044938478783528998) (lf 130303739125901) (lf 130303739125901)) (lf 1876163) (lf 107215270035502)) (node (node (lf 80999653353768227677749252) (lf 139654889635892) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (lf 32439284441139) (lf 140203773452463) (lf 7600833256674315042832)) (node (node (lf 10000416900) (lf 1044938476770263048) (lf 10000416900) (lf 10000416900)) (lf 9224227823600260169882) (lf 3162383) (lf 819754091852234776)) (node (node (lf 8486322021408760414342) (lf 1044928581568118798) (lf 8486322021408760414342) (lf 8486322021408760414342)) (lf 4765294601) (lf 3375445) (lf 837768490630152220))) (node (node (node (lf 2483200005) (lf 105564391243816) (lf 2483200005) (lf 2483200005)) (node (lf 26941189316623) (lf 1044938479051964458) (lf 26941189316623) (lf 26941189316623)) (lf 15906709733) (lf 113262784577614)) (node (node (lf 81604190059559036492267526) (lf 139654889685050) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (lf 64325524299813) (lf 7852433461) (lf 105562780631056)) (node (node (lf 12550627467) (lf 7231790286609372577804) (lf 12550627467) (lf 12550627467)) (lf 139100905971885) (lf 3293473) (lf 102260219002904)) (node (node (lf 128104984289445) (lf 6567806583544469602324) (lf 128104984289445) (lf 128104984289445)) (lf 12249124504285601103884) (lf 3482023) (lf 927843783054671900))) (node (node (node (lf 2617368583) (lf 1135019267826745388) (lf 2617368583) (lf 2617368583)) (node (lf 105015240155279) (lf 8781496952580097933360) (lf 105015240155279) (lf 105015240155279)) (lf 15638249700) (lf 138548128972816)) (node (node (lf 1140973577) (lf 127552878960654) (lf 1140973577) (lf 1140973577)) (lf 34638307680295) (lf 16980598971) (lf 113254932381720)) (node (node (lf 2080612377) (lf 7010528436916257636364) (lf 2080612377) (lf 2080612377)) (lf 106115691372703) (lf 3244337) (lf 17047715864)) (node (node (lf 6862972516324592599178) (lf 9002893894868871446548) (lf 6862972516324592599178) (lf 6862972516324592599178)) (lf 1679505) (lf 107212047581200) (lf 17046339612))) (node (node (node (lf 92368171745412) (lf 1144027566727348270) (lf 92368171745412) (lf 92368171745412)) (node (lf 3288702993) (lf 8707718990081450033212) (lf 3288702993) (lf 3288702993)) (lf 7315497005) (lf 864777999537651728)) (node (node (lf 792713258540826760) (lf 6936714436824497684488) (lf 792713258540826760) (lf 792713258540826760)) (lf 34638710399019) (lf 140204511707326) (lf 918826688060915736)) (node (node (lf 88255274414891845003001860) (lf 8781496932788888633356) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (lf 12953575613) (lf 3547567) (lf 819749693805658140)) (node (node (lf 33538393350181) (lf 6936777502612443775012) (lf 33538393350181) (lf 33538393350181)) (lf 614427) (lf 98966985670684) (lf 7600869293167915466782)))) (node (node (node (node (lf 1204363) (lf 1144026466141962270) (lf 1204363) (lf 1204363)) (node (lf 130304007577741) (lf 6936768498711723900970) (lf 130304007577741) (lf 130304007577741)) (lf 1892547) (lf 139650057658420)) (node (node (lf 112711552868493) (lf 105565330767926) (lf 112711552868493) (lf 112711552868493)) (lf 133603213631667) (lf 1076488969238724782) (lf 864786795630805008)) (node (node (lf 2080579607) (lf 1044939576281907208) (lf 2080579607) (lf 2080579607)) (lf 33539064438813) (lf 3277077) (lf 98961684070424)) (node (node (lf 22542605918217) (lf 8707709957593427836942) (lf 22542605918217) (lf 22542605918217)) (lf 22012264456) (lf 3490133) (lf 98961684070428))) (node (node (node (lf 10000343173) (lf 1144027566324695080) (lf 10000343173) (lf 10000343173)) (node (lf 61026049810471) (lf 7231979454286396899370) (lf 61026049810471) (lf 61026049810471)) (lf 16443613413) (lf 79166716444688)) (node (node (lf 96217938927759) (lf 113262583251022) (lf 96217938927759) (lf 96217938927759)) (lf 11363716799950764785684) (lf 138554908754148) (lf 1144026465202438160)) (node (node (lf 4093878293) (lf 6272631652368769122316) (lf 4093878293) (lf 4093878293)) (lf 1135012671898681516) (lf 3260709) (lf 113262583201816)) (node (node (lf 11879653513) (lf 9002776801278559600660) (lf 11879653513) (lf 11879653513)) (lf 13758931085) (lf 3408249) (lf 112163071557660))) (node (node (node (lf 91268995678343) (lf 139654889570348) (lf 91268995678343) (lf 91268995678343)) (node (lf 131403384971431) (lf 8707746005082144538672) (lf 131403384971431) (lf 131403384971431)) (lf 15638249640) (lf 783705503086903312)) (node (node (lf 3288473613) (lf 5239505895649074839560) (lf 3288473613) (lf 3288473613)) (lf 12819292327) (lf 16846315707) (lf 756691601501437976)) (node (node (lf 158331553644560) (lf 8781415867995595816972) (lf 158331553644560) (lf 158331553644560)) (lf 140200686117023) (lf 3506485) (lf 105563719712796)) (node (node (lf 8633913991695749628042) (lf 1044926384021225508) (lf 8633913991695749628042) (lf 8633913991695749628042)) (lf 12544308438262509879364) (lf 105564056190992) (lf 7600815249972386922526))) (node (node (node (lf 2885787659) (lf 1144014372990271540) (lf 2885787659) (lf 2885787659)) (node (lf 106114751783081) (lf 1062977068025610300) (lf 106114751783081) (lf 106114751783081)) (lf 139104127590573) (lf 1144001176434622480)) (node (node (lf 12013707411) (lf 6936723444023752441864) (lf 12013707411) (lf 12013707411)) (lf 94905178124558541550665754) (lf 3285391) (lf 139649251344408)) (node (node (lf 8412526040113757855906) (lf 8707718963693170966540) (lf 8412526040113757855906) (lf 8412526040113757855906)) (lf 106115624304816) (lf 3408201) (lf 927836086473162780)) (node (node (lf 59927477755949) (lf 8707709969688055742500) (lf 59927477755949) (lf 59927477755949)) (lf 2056347) (lf 16913031196) (lf 6863008537417445982238)))) (node (node (node (node (lf 7158066364012550996100) (lf 139654889455646) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 8707709976289488486540) (lf 9002803834970951778346) (lf 8707709976289488486540) (lf 8707709976289488486540)) (lf 1925283) (lf 139651064479802)) (node (node (lf 918828891648401546) (lf 139650191228982) (lf 918828891648401546) (lf 918828891648401546)) (lf 1482805) (lf 909361) (lf 1144013271062708240)) (node (node (lf 1261021641035644936) (lf 6272532573176966791180) (lf 1261021641035644936) (lf 1261021641035644936)) (lf 106115557187757) (lf 3473689) (lf 105565330522136)) (node (node (lf 97318121824421) (lf 6493992585651732906004) (lf 97318121824421) (lf 97318121824421)) (lf 13893197963) (lf 3424599) (lf 105565330522140))) (node (node (node (lf 11074117765) (lf 1144013272941756460) (lf 11074117765) (lf 11074117765)) (node (lf 61027123585039) (lf 1062977066817650730) (lf 61027123585039) (lf 61027123585039)) (lf 16443547813) (lf 783705503086870544)) (node (node (lf 7600770206283894702214) (lf 17047224404) (lf 7600770206283894702214) (lf 7600770206283894702214)) (lf 99517816152213) (lf 1135041812513980596) (lf 86863432089624)) (node (node (lf 4228112399) (lf 7010501415318493364236) (lf 4228112399) (lf 4228112399)) (lf 34638576082975) (lf 3227943) (lf 112155823800344)) (node (node (lf 8560081976655523119240) (lf 6936777493816350752788) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 12322920488879339946054) (lf 3506553) (lf 17047224348))) (node (node (node (lf 2751602697) (lf 864793394713935918) (lf 2751602697) (lf 2751602697)) (node (lf 1450033) (lf 9003074054247129382960) (lf 1450033) (lf 1450033)) (lf 16846266603) (lf 105562780172304)) (node (node (lf 97316511015053) (lf 9002641686692668473352) (lf 97316511015053) (lf 97316511015053)) (lf 12953493673) (lf 139105000128700) (lf 918821190502694936)) (node (node (lf 417827) (lf 1044931879968833548) (lf 417827) (lf 417827)) (lf 140200551866543) (lf 3424567) (lf 138549068546076)) (node (node (lf 26941055131661) (lf 1044928583044513828) (lf 26941055131661) (lf 26941055131661)) (lf 974919) (lf 139647640952848) (lf 6641611579735509680158))) (node (node (node (lf 11476787339) (lf 105565196550196) (lf 11476787339) (lf 11476787339)) (node (lf 97318390276241) (lf 9003074060844199149628) (lf 97318390276241) (lf 97318390276241)) (lf 1067481769849749676) (lf 864783497095872528)) (node (node (lf 46731190542357) (lf 8707628889501600137224) (lf 46731190542357) (lf 46731190542357)) (lf 105015911211163) (lf 3482023) (lf 94563637493784)) (node (node (lf 1368103) (lf 1071984264059142156) (lf 1368103) (lf 1368103)) (lf 5704884293) (lf 3391821) (lf 810743593928343580)) (node (node (lf 59926403915789) (lf 1062977066414997540) (lf 59926403915789) (lf 59926403915789)) (lf 6241755165) (lf 138551552622622) (lf 1144014371513876510))))) (node (node (node (node (node (lf 1138821) (lf 918839887703670814) (lf 1138821) (lf 1138821)) (node (lf 130304007577771) (lf 1044928583178731558) (lf 130304007577771) (lf 130304007577771)) (lf 1892581) (lf 138551552737324)) (node (node (lf 42333143965709) (lf 1135020367875260468) (lf 42333143965709) (lf 42333143965709)) (node (lf 864788446912544912) (lf 1099009166532313198) (lf 864788446912544912) (lf 864788446912544912)) (lf 140203773485263) (lf 6862963493724590800912)) (node (node (lf 83418980840616371454885892) (lf 6936777487219280986120) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (lf 9224227824150620029098) (lf 3244301) (lf 95663149137944)) (node (node (lf 6715398561535624495238) (lf 8707601871202370748430) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 125357547602052) (lf 3408207) (lf 138550142418972))) (node (node (node (lf 4630585349) (lf 1144013272673321000) (lf 4630585349) (lf 4630585349)) (node (lf 34637904994347) (lf 9002812842170206535722) (lf 34637904994347) (lf 34637904994347)) (lf 7852564549) (lf 17047249088)) (node (node (lf 43432789811215) (lf 1135019268766269498) (lf 43432789811215) (lf 43432789811215)) (lf 64324987412517) (lf 16443662515) (lf 1144016569597640720)) (node (node (lf 10671579275) (lf 6272559594774731063308) (lf 10671579275) (lf 10671579275)) (lf 106115557138605) (lf 3522845) (lf 105565598990360)) (node (node (lf 15637749927) (lf 6494001592850987663380) (lf 15637749927) (lf 15637749927)) (lf 12249052438445024641036) (lf 3342691) (lf 139650190983196))) (node (node (node (lf 1105927) (lf 927847087897952300) (lf 1105927) (lf 1105927)) (node (lf 105015240155303) (lf 7231970450385677025328) (lf 105015240155303) (lf 105015240155303)) (lf 15638257831) (lf 918813493921251344)) (node (node (lf 9346855575561) (lf 139654889848910) (lf 9346855575561) (lf 9346855575561)) (lf 16443154581) (lf 17114833147) (lf 102258473926680)) (node (node (lf 104464276209806) (lf 6494019602851450667020) (lf 104464276209806) (lf 104464276209806)) (lf 106115691405471) (lf 3309867) (lf 139651801792536)) (node (node (lf 129204361732267) (lf 8707709960891962720276) (lf 129204361732267) (lf 129204361732267)) (lf 130855776895118) (lf 3383707) (lf 138552290164764))) (node (node (node (lf 756683911430455428) (lf 138551351427118) (lf 756683911430455428) (lf 756683911430455428)) (node (lf 3288719377) (lf 8707718984583891894322) (lf 3288719377) (lf 3288719377)) (lf 16846250155) (lf 6198817656675055681552)) (node (node (lf 9731940489) (lf 1044916486537379848) (lf 9731940489) (lf 9731940489)) (lf 12886376616) (lf 17114808510) (lf 783718697226534936)) (node (node (lf 1351717) (lf 7231970430594467725324) (lf 1351717) (lf 1351717)) (lf 140200551768223) (lf 3309885) (lf 138549739716636)) (node (node (lf 33538124898317) (lf 1044931881579446308) (lf 33538124898317) (lf 33538124898317)) (lf 761931) (lf 113262784528408) (lf 6862999530218191224862)))) (node (node (node (node (lf 1138823) (lf 7600977379558972555294) (lf 1138823) (lf 1138823)) (node (lf 97318390243469) (lf 8707709970787567370278) (lf 97318390243469) (lf 97318390243469)) (lf 1876131) (lf 837768497676632116)) (node (node (lf 81000833945388945089052676) (lf 864793395250806838) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (lf 92487031319405306755432466) (lf 140203773255855) (lf 1135001673761390608)) (node (node (lf 12080816274) (lf 8707709954294892953608) (lf 12080816274) (lf 12080816274)) (lf 1548349) (lf 3293455) (lf 837768490630152216)) (node (node (lf 8486322024707295297670) (lf 6936768483318561112078) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 22012280900) (lf 3391829) (lf 105565196288028))) (node (node (node (lf 4630683653) (lf 138551351377960) (lf 4630683653) (lf 4630683653)) (node (lf 61026184060967) (lf 8707709972986590625834) (lf 61026184060967) (lf 61026184060967)) (lf 16443580645) (lf 16913031252)) (node (node (lf 81605370723237347941498886) (lf 112163071623244) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (lf 64325524299797) (lf 13724904574675183108148) (lf 138551351181328)) (node (node (lf 837756402512576650) (lf 1044916486805815308) (lf 837756402512576650) (lf 837756402512576650)) (lf 864795044787683500) (lf 3178789) (lf 138550947823640)) (node (node (lf 11342749833) (lf 6936741465019331723284) (lf 11342749833) (lf 11342749833)) (lf 15906480331) (lf 3309941) (lf 102260219002908))) (node (node (node (lf 9597689991) (lf 1144027566593130540) (lf 9597689991) (lf 9597689991)) (node (lf 131403519221903) (lf 9002857881465015205936) (lf 131403519221903) (lf 131403519221903)) (lf 128108541542568) (lf 139647640600592)) (node (node (lf 26939175854089) (lf 792714903848091668) (lf 26939175854089) (lf 26939175854089)) (lf 11437512784544503578646) (lf 17114816755) (lf 5637373976)) (node (node (lf 2080612369) (lf 7231889365801174908940) (lf 2080612369) (lf 2080612369)) (lf 140200686117047) (lf 3162419) (lf 756691601501437980)) (node (node (lf 8633913991695816810658) (lf 1071984264596013076) (lf 8633913991695816810658) (lf 8633913991695816810658)) (lf 13826097296) (lf 79169333723152) (lf 17047715868))) (node (node (node (lf 92368641532038) (lf 139649654358062) (lf 92368641532038) (lf 92368641532038)) (node (lf 3288670225) (lf 9002866895261339729980) (lf 3288670225) (lf 3288670225)) (lf 139104127639757) (lf 7526983229984559317008)) (node (node (lf 1204243) (lf 1044925282630533128) (lf 1204243) (lf 1204243)) (lf 33539064487979) (lf 3162371) (lf 927833887449874456)) (node (node (lf 125906229469349) (lf 9002857861673805905932) (lf 125906229469349) (lf 125906229469349)) (lf 106115691421873) (lf 3293509) (lf 837764092583575580)) (node (node (lf 26941055082509) (lf 9002812838871671652388) (lf 26941055082509) (lf 26941055082509)) (lf 104576584825608356753915930) (lf 12886237212) (lf 810734799982854174)))) (node (node (node (node (lf 1597579) (lf 927828390294700062) (lf 1597579) (lf 1597579)) (node (lf 130303739076749) (lf 7231916403891613597738) (lf 130303739076749) (lf 130303739076749)) (lf 1892515) (lf 107215270101046)) (node (node (lf 774698310208405636) (lf 139650863120438) (lf 774698310208405636) (lf 774698310208405636)) (lf 8929043885775664726162) (lf 1144045712696787118) (lf 1144009972527775760)) (node (node (lf 3691192343) (lf 1044942874816839688) (lf 3691192343) (lf 3691192343)) (lf 33538661785629) (lf 3293461) (lf 138550545121304)) (node (node (lf 26940786663433) (lf 8781496933888400261134) (lf 26940786663433) (lf 26940786663433)) (lf 5302231115) (lf 3539285) (lf 138550545121308))) (node (node (node (lf 11074084997) (lf 139649251704872) (lf 11074084997) (lf 11074084997)) (node (lf 61026049810447) (lf 1044939578563608618) (lf 61026049810447) (lf 61026049810447)) (lf 15906676933) (lf 711647907975200784)) (node (node (lf 96217938911371) (lf 138552291098702) (lf 96217938911371) (lf 96217938911371)) (lf 11363716799950764670996) (lf 1135041812513980596) (lf 1144027564714082320)) (node (node (lf 4093878285) (lf 6493992581253686394892) (lf 4093878285) (lf 4093878285)) (lf 1564735) (lf 3309861) (lf 12885590040)) (node (node (lf 15637815465) (lf 6936768486617095995412) (lf 15637815465) (lf 15637815465)) (lf 15906480269) (lf 3424633) (lf 113262583201820))) (node (node (node (lf 1122313) (lf 864790096179003438) (lf 1122313) (lf 1122313)) (node (lf 131404458746027) (lf 1062977067220303920) (lf 131404458746027) (lf 131404458746027)) (lf 15638233256) (lf 810727101253779472)) (node (node (lf 3288473609) (lf 6493884492663606050824) (lf 3288473609) (lf 3288473609)) (lf 104465887019174) (lf 139105067245805) (lf 810734797835190296)) (node (node (lf 303139) (lf 9002776796880513089548) (lf 303139) (lf 303139)) (lf 105015911309471) (lf 3522869) (lf 918821190502694940)) (node (node (lf 1417261) (lf 6494019616045590200356) (lf 1417261) (lf 1417261)) (lf 12544200348022960848916) (lf 105562780491792) (lf 1134999475677626398))) (node (node (node (lf 2885804043) (lf 1144016572013559860) (lf 2885804043) (lf 2885804043)) (node (lf 97318524493969) (lf 1071984267280367676) (lf 97318524493969) (lf 97318524493969)) (lf 139104127393965) (lf 6420223621556246741008)) (node (node (lf 12013756563) (lf 1044926382142177288) (lf 12013756563) (lf 12013756563)) (lf 94905178124558541550600218) (lf 3293443) (lf 819749693805658136)) (node (node (lf 8412490009117514285188) (lf 9002866868873060663308) (lf 8412490009117514285188) (lf 8412490009117514285188)) (lf 565315) (lf 3424585) (lf 94563637493788)) (node (node (lf 59926672416781) (lf 8781496945983028166692) (lf 59926672416781) (lf 59926672416781)) (lf 16778870938) (lf 17047248924) (lf 864791194616905758)))) (node (node (node (node (lf 1089541) (lf 864785697729773608) (lf 1089541) (lf 1089541)) (node (lf 8707709974640019669132) (lf 6936777505910978658346) (lf 8707709974640019669132) (lf 8707709974640019669132)) (lf 1990851) (lf 112163273834572)) (node (node (lf 918828891447050372) (lf 139654889652278) (lf 918828891447050372) (lf 918828891447050372)) (lf 33538661834789) (lf 892977) (lf 864791193677381648)) (node (node (lf 2080612379) (lf 6493893502061884063756) (lf 2080612379) (lf 2080612379)) (lf 139101174472891) (lf 3490073) (lf 918834384642424856)) (node (node (lf 11342766245) (lf 6567779561946705330196) (lf 11342766245) (lf 11342766245)) (lf 8634004080183119200394) (lf 3473751) (lf 918834384642424860))) (node (node (node (lf 13221601413) (lf 7527091331768779194412) (lf 13221601413) (lf 13221601413)) (node (lf 97318524510375) (lf 1071984266072408106) (lf 97318524510375) (lf 97318524510375)) (lf 15369543845) (lf 810727101253746704)) (node (node (lf 7600842263877932630150) (lf 17047716032) (lf 7600842263877932630150) (lf 7600842263877932630150)) (lf 12685058213) (lf 138554908639412) (lf 92361661317144)) (node (node (lf 86441664369572064459407374) (lf 1044925282898968588) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (lf 34638307647519) (lf 3309863) (lf 138552155930648)) (node (node (lf 32438747504683) (lf 9002812830075578630164) (lf 32438747504683) (lf 32438747504683)) (lf 12322848423038629232654) (lf 3539321) (lf 112155823800348))) (node (node (node (lf 2751668233) (lf 1144016571610906670) (lf 2751668233) (lf 2751668233)) (node (lf 26941189365801) (lf 7231970451485188653106) (lf 26941189365801) (lf 26941189365801)) (lf 15906726091) (lf 918813493921284112)) (node (node (lf 9731956877) (lf 6493893499862860808200) (lf 9731956877) (lf 9731956877)) (lf 105565331554472) (lf 139105000063164) (lf 86867055984664)) (node (node (lf 1351843) (lf 8707655913298387664908) (lf 1351843) (lf 1351843)) (lf 140200551866527) (lf 3473719) (lf 774711497837576220)) (node (node (lf 59926672416811) (lf 8707628904894762926116) (lf 59926672416811) (lf 59926672416811)) (lf 581655) (lf 139651064135696) (lf 864786796570329118))) (node (node (node (lf 11476885643) (lf 138551351476276) (lf 11476885643) (lf 11476885643)) (node (lf 106114751766673) (lf 1062977068159828030) (lf 106114751766673) (lf 106114751766673)) (lf 1135037413930401964) (lf 756683907872915472)) (node (node (lf 46732801155093) (lf 9002776794681489833992) (lf 46732801155093) (lf 46732801155093)) (lf 138001528610987) (lf 3514795) (lf 138550008184856)) (node (node (lf 30239724216359) (lf 8781713105571002810380) (lf 30239724216359) (lf 30239724216359)) (lf 97926681115943859833552900) (lf 3440973) (lf 819750793317302300)) (node (node (lf 59927477723149) (lf 8781713118765142343716) (lf 59927477723149) (lf 59927477723149)) (lf 778319) (lf 139651064250398) (lf 864793393640194078))))) (node (node (node (node (node (lf 1204357) (lf 927847086958428190) (lf 1204357) (lf 1204357)) (node (lf 95119232770189) (lf 6936768496512700645414) (lf 95119232770189) (lf 95119232770189)) (lf 1925349) (lf 810743601377476654)) (node (node (lf 42334217707533) (lf 1144027567130001460) (lf 42334217707533) (lf 42334217707533)) (lf 864788446912512144) (lf 140203773485231) (lf 864785696119160848)) (node (node (lf 83418980840616371656237060) (lf 7010609499510527197192) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (lf 9224227824150620029082) (lf 3293453) (lf 138550142418968)) (node (node (lf 8486322024707362447522) (lf 6936723447322287325198) (lf 8486322024707362447522) (lf 8486322024707362447522)) (lf 1026932878448541828) (lf 3440975) (lf 139649654046748))) (node (node (node (lf 1409392645) (lf 918839888374759464) (lf 1409392645) (lf 1409392645)) (node (lf 26941189349391) (lf 7010609518202224869418) (lf 26941189349391) (lf 26941189349391)) (lf 7852564517) (lf 138552156905548)) (node (node (lf 43433863553039) (lf 1144026468021010490) (lf 43433863553039) (lf 43433863553039)) (lf 64324987412501) (lf 137455330025650) (lf 918839886764146704)) (node (node (lf 12550660251) (lf 6493920523659648335884) (lf 12550660251) (lf 12550660251)) (lf 139101174472885) (lf 3473695) (lf 918836583665713176)) (node (node (lf 11879653541) (lf 1044926382947483668) (lf 11879653541) (lf 11879653541)) (lf 12249124496039062568972) (lf 3285391) (lf 105565598990364))) (node (node (node (lf 1006706695) (lf 105564659679276) (lf 1006706695) (lf 1006706695)) (node (lf 97318524477583) (lf 1044938479454617648) (lf 97318524477583) (lf 97318524477583)) (lf 16040911015) (lf 927820693310210064)) (node (node (lf 1140973581) (lf 17047715924) (lf 1140973581) (lf 1140973581)) (lf 9002857884217955877012) (lf 16980599027) (lf 12885131288)) (node (node (lf 12751986830) (lf 6567806579146423091212) (lf 12751986830) (lf 12751986830)) (lf 140200686117051) (lf 3375405) (lf 16912121880)) (node (node (lf 102816082649227) (lf 9002857866071852417044) (lf 102816082649227) (lf 102816082649227)) (lf 1695949) (lf 89619861536784) (lf 139651801792540))) (node (node (node (lf 79174032212100) (lf 139650863054894) (lf 79174032212100) (lf 79174032212100)) (node (lf 26941055115281) (lf 7231979464182001549372) (lf 26941055115281) (lf 26941055115281)) (lf 15772246187) (lf 6715326490739862650896)) (node (node (lf 11879456909) (lf 6272631650169745866760) (lf 11879456909) (lf 11879456909)) (lf 1531963) (lf 140204511707326) (lf 810740295393411096)) (node (node (lf 29140078370853) (lf 1044938477038698508) (lf 29140078370853) (lf 29140078370853)) (lf 9371810785588751548590) (lf 3162431) (lf 139649251344412)) (node (node (lf 59927477723179) (lf 8707655926492527198244) (lf 59927477723179) (lf 59927477723179)) (lf 1007709) (lf 16913031192) (lf 864790095105261598)))) (node (node (node (node (lf 1204359) (lf 918821191039942686) (lf 1204359) (lf 1204359)) (node (lf 130304007577765) (lf 1062977066549215270) (lf 130304007577765) (lf 130304007577765)) (lf 1925351) (lf 105565197197364)) (node (node (lf 81000834017446539126980612) (lf 918839889314283574) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (lf 102816619602099) (lf 1144045712696983758) (lf 1144008873016131600)) (node (node (lf 98966046916740) (lf 8781496930589865377800) (lf 98966046916740) (lf 98966046916740)) (lf 33539064504365) (lf 3440913) (lf 105565196288024)) (node (node (lf 1384489) (lf 1044931880103051278) (lf 1384489) (lf 1384489)) (lf 180324605132808) (lf 3424597) (lf 918833285130780700))) (node (node (node (lf 4630814725) (lf 139650863005736) (lf 4630814725) (lf 4630814725)) (node (lf 61026184060943) (lf 8781496949281563050026) (lf 61026184060943) (lf 61026184060943)) (lf 15638241477) (lf 17047248980)) (node (node (lf 87420906365067) (lf 138552156880972) (lf 87420906365067) (lf 87420906365067)) (lf 64324987297813) (lf 139104664576181) (lf 139650862809104)) (node (node (lf 15944730714125) (lf 8707529812508821061644) (lf 15944730714125) (lf 15944730714125)) (lf 1135012671898730676) (lf 3195173) (lf 139650459451416)) (node (node (lf 15637749925) (lf 7010528441314304147476) (lf 15637749925) (lf 15637749925)) (lf 13758980237) (lf 3252619) (lf 138550947823644))) (node (node (node (lf 11208302727) (lf 138550008512556) (lf 11208302727) (lf 11208302727)) (node (lf 105015105904807) (lf 8707718983484380266544) (lf 105015105904807) (lf 105015105904807)) (lf 128108541542568) (lf 711647907975233552)) (node (node (lf 3288473615) (lf 127554758008874) (lf 3288473615) (lf 3288473615)) (lf 11437512784544503480342) (lf 17114816747) (lf 16911663128)) (node (node (lf 2080579601) (lf 1044928581433901068) (lf 2080579601) (lf 2080579601)) (lf 106115691307167) (lf 3277107) (lf 810734797835190300)) (node (node (lf 8633859947400709554314) (lf 1099005862360285204) (lf 8633859947400709554314) (lf 8633859947400709554314)) (lf 696403) (lf 107212047613968) (lf 6346436652957855711262))) (node (node (node (lf 92368641532036) (lf 139654889586734) (lf 92368641532036) (lf 92368641532036)) (node (lf 11215841098488869093392) (lf 1044942878306500668) (lf 11215841098488869093392) (lf 11215841098488869093392)) (lf 139104127639725) (lf 711647911599128592)) (node (node (lf 3422724115) (lf 8707601867903835865096) (lf 3422724115) (lf 3422724115)) (lf 34638576115755) (lf 3227907) (lf 92364614205464)) (node (node (lf 99517413499013) (lf 7231979437793722482700) (lf 99517413499013) (lf 99517413499013)) (lf 12953575601) (lf 3342661) (lf 105564659351580)) (node (node (lf 59926672416805) (lf 7010609514903689986084) (lf 59926672416805) (lf 59926672416805)) (lf 2056395) (lf 13087801372) (lf 1135006072747491358)))) (node (node (node (node (lf 1335443) (lf 138549068988446) (lf 1335443) (lf 1335443)) (node (lf 6936768500368374268044) (lf 1044931881982099498) (lf 6936768500368374268044) (lf 6936768500368374268044)) (lf 1990891) (lf 107215270133818)) (node (node (lf 918813498284261508) (lf 1135019268497834038) (lf 918813498284261508) (lf 918813498284261508)) (lf 8929061900174174208146) (lf 1144045712428351662) (lf 864790094165737488)) (node (node (lf 3691241495) (lf 1062977064535949320) (lf 3691241495) (lf 3691241495)) (lf 1423171021246464044) (lf 3326229) (lf 139650056749080)) (node (node (lf 26940786647049) (lf 1062977064938602510) (lf 26940786647049) (lf 26940786647049)) (lf 15772262603) (lf 3359063) (lf 139650056749084))) (node (node (node (lf 13221568645) (lf 139654889537576) (lf 13221568645) (lf 13221568645)) (node (lf 61027123585063) (lf 8707718980185845383210) (lf 61027123585063) (lf 61027123585063)) (lf 15906676901) (lf 756683904919994384)) (node (node (lf 96217938911367) (lf 139651802726478) (lf 96217938911367) (lf 96217938911367)) (lf 12148170917) (lf 138554908754100) (lf 139647641092112)) (node (node (lf 85837127663780156267462668) (lf 6567779557548658819084) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (lf 34638576148527) (lf 3162407) (lf 16913006616)) (node (node (lf 128104984289417) (lf 1044931880505704468) (lf 128104984289417) (lf 128104984289417)) (lf 1062962225558880396) (lf 3449251) (lf 12885590044))) (node (node (node (lf 22541666230281) (lf 7527082325669036064814) (lf 22541666230281) (lf 22541666230281)) (node (lf 131403384971407) (lf 1071984266475061296) (lf 131403384971407) (lf 131403384971407)) (lf 7449960491) (lf 819734300642738192)) (node (node (lf 10035244958226898321416) (lf 6936606350433440595976) (lf 10035244958226898321416) (lf 10035244958226898321416)) (lf 12953510069) (lf 139104664527037) (lf 837756396002066456)) (node (node (lf 319523) (lf 6936768482219049484300) (lf 319523) (lf 319523)) (lf 140200551866551) (lf 3359031) (lf 927828389891653660)) (node (node (lf 26941055131685) (lf 6567806592340562624548) (lf 26941055131685) (lf 26941055131685)) (lf 12544308438262509879316) (lf 107215269789712) (lf 7600833264370896437278))) (node (node (node (lf 9597722763) (lf 918839889180065844) (lf 9597722763) (lf 9597722763)) (node (lf 106114751783057) (lf 1099005865044639804) (lf 106114751783057) (lf 106114751783057)) (lf 1135037413930598604) (lf 6641584550441164013584)) (node (node (lf 1220629) (lf 6936741458422261956616) (lf 1220629) (lf 1220629)) (lf 103916399583387) (lf 3318163) (lf 105564659351576)) (node (node (lf 8412526037914533249156) (lf 8707745985290935238668) (lf 8412526037914533249156) (lf 8412526037914533249156)) (lf 1614019) (lf 3457353) (lf 138550008184860)) (node (node (lf 33538124849165) (lf 9002857874867945439268) (lf 33538124849165) (lf 33538124849165)) (lf 6241820749) (lf 878304192522305566) (lf 819741999237611550)))) (node (node (node (node (lf 872488965) (lf 1144008874626744360) (lf 872488965) (lf 872488965)) (node (lf 8707709976289488437388) (lf 7231925411090868355114) (lf 8707709976289488437388) (lf 8707709976289488437388)) (lf 1990819) (lf 113262785462350)) (node (node (lf 918828891648401540) (lf 918839889582719034) (lf 918828891648401540) (lf 918828891648401540)) (lf 33538661834773) (lf 202317522370608) (lf 1144014370574352400)) (node (node (lf 3959660571) (lf 6936615359831718608908) (lf 3959660571) (lf 3959660571)) (lf 103916399665325) (lf 3522841) (lf 100061195714584)) (node (node (lf 97318121824393) (lf 6936714443421567451156) (lf 97318121824393) (lf 97318121824393)) (lf 1679437) (lf 3391835) (lf 927841584031383580))) (node (node (node (lf 11074183301) (lf 1135007173198659628) (lf 11074183301) (lf 11074183301)) (node (lf 105015240155307) (lf 1099005863836680234) (lf 105015240155307) (lf 105015240155307)) (lf 9003074085041038983332) (lf 819734300642705424)) (node (node (lf 7600842271574581174410) (lf 139651667624012) (lf 7600842271574581174410) (lf 7600842271574581174410)) (lf 16443220149) (lf 974903) (lf 94560953008152)) (node (node (lf 105014032031887) (lf 8707601870102859120652) (lf 105014032031887) (lf 105014032031887)) (lf 1432179320012783646) (lf 3457321) (lf 139651667558424)) (node (node (lf 90068884478223274941366282) (lf 7010609506107596963860) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (lf 12322920488879339945998) (lf 3187075) (lf 138552155930652))) (node (node (node (lf 79790579942186610048679940) (lf 918839888777412654) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 26941189365777) (lf 1044938479588835378) (lf 26941189365777) (lf 26941189365777)) (lf 15906726059) (lf 79170474573840)) (node (node (lf 9731956873) (lf 6936615357632695353352) (lf 9731956873) (lf 9731956873)) (lf 12886393012) (lf 1139548161054703804) (lf 138549068546072)) (node (node (lf 1368227) (lf 9002803818478277361676) (lf 1368227) (lf 1368227)) (lf 105015642808479) (lf 3506487) (lf 105564390883356)) (node (node (lf 33538124898341) (lf 8781415881189735350308) (lf 33538124898341) (lf 33538124898341)) (lf 974871) (lf 13086457880) (lf 1135002774212558878))) (node (node (node (lf 13624500363) (lf 1135019268363616308) (lf 13624500363) (lf 13624500363)) (node (lf 106114751733905) (lf 1071984267414585406) (lf 106114751733905) (lf 106114751733905)) (lf 1135037413527748780) (lf 1134999474738102288)) (node (node (lf 46732801187861) (lf 6936768480020026228744) (lf 46732801187861) (lf 46732801187861)) (lf 102816351084699) (lf 3547567) (lf 139649519812632)) (node (node (lf 88859811084653856798556166) (lf 9003074034455920082956) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 125358017388738) (lf 3457357) (lf 105564793585692)) (node (node (lf 90673421238059478307651596) (lf 9003074047650059616292) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (lf 778271) (lf 105564391890984) (lf 7527109338470707314718))))))
set_option maxRecDepth 524288 in
private def p15607 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x13721c5c3cf07c60f641c5811b09ee16f4260438b8716165c2d884c08b7f0c3c55f43a987ee0ea42df83d695df10b45774af991360a2c4544af7886e08540bc4af5897e1a7a579c37b07a91c8e25f87228b270b6c086420b84162b022a9c5930aa529762558746822326ec1e88a5c821b0444003810c95e30d1c3ae4aef88561382576c52707812bae25284b895d301e40e74ae786f20fd255ec03b02f112261a884e4890b12242428420957712fc2604ab981fe16323b7c3d30b7e0eaa25ac42d151e104425a46f788720dfa2d3c07701290fa61f483a882930e242d340b7829202d605a80b70035129e14984a68d0f116423d436386c6050a2dcc76f0dee16e43434aab86f60fdc55e83d4954f01dc04c4aa587de0eda033c04d00cd149e2c4852691db00e404a484787c211541c8430186020fd2422c39310872aec1e945c5801a019a2e1c0370701170621984788b731bdc1e583c9108621141c485b90b1a211a2dfc57f0b2116361fb837b0b1a0f522dcc76f01f6211a25ec38d15720e8a25bc4bd081212da2dbc395077916d626284e68a2310bc1c344ed89da14422d7c041087a05e22d5c4c509c5169e1ca83ba8b430e8c1dd85830af1167e0a78aa685f3058c17c4169885205a204fc203013d16760b085b88b37055c552456b832a23b224bc345092d0a360ad828c82ff055c0bf418382ae060a0dfc159037d07060ac81c087b30f3c1ec43bd87fa0ef21ebc3cf07ad0f4e1e783d2827b0ffc09e43c187fa0f021ddc3fd07750efe1fe83be82d705540b545558ad61552000c5af000114be2e0852e8aff16ac2bf453f8b5614fa2ccc5b70b3115ee2db85b487db170c1f6456f8b8615ea2b0c5c50ac115a62b4856e8a571684295450d8b421432289c5a70a2513b62df84ec8acf16fc2b3450b8b7e142a1f6c59f07d90f862ce83e08b33166c1f044ef8b320f82000c4ef000106060ab818086fb00b41be4aa182b22aaa542c1611541057e0af8a8489f7058427d45bb82c616ea129c44704a512560b0849482f305740bc417782ba05da1bfc37706fd0e161bb838485ef058417b417382ba05ca0bac15d02e905c60ae81708317057c0c5418d82be06320e5c161039506260af8188830f057c0c3418582be06121cec37907390e061bb838083a705840e941cd82c207320e8c16103a1073e0b081ce852f058c14b429982c60a6214ac16305292b961a6875c955f05845574aa982be2aa223fc16108fd153e100854e95c7045416745a3898a2b6a2c0c5a30b012b861c48a91071e2ae655c857a95bf10c4227458d95760e3228cc58d07be170c28c811a8f9f1f3c2604add88a629ca1afc35f028d132626484c7084115d62db857495b32b641c645258ad61492343c1510d0d2b6e1b184e495b3160c2b843d5879e0f52287c5750b6e143a27ac0010b4213d228dc4550a35164e2d185928b0717142c14ad780620252560c16115812b561e780ff09560fe41eb4ad380b62b461c48390903b05f4167435786ae2aca3e7c58f0b650bce17985590ac7170c2b145578b8a155a28fc51f0aad165e2e2859707c116262d585888ebb131427246e38eba207437187ce903f12fc16646e382961b8a40ec81d158e207a567c35d15112b2618e8ac8959b0d145444acb87e6136a2adc5b70ab52b2626584da958f0d4c562c4e507e6050a561c0130139122e11a8a4a80df10ac23c406d80da000c0374487890e122c21040af824a02bc0a04ac188be073a55fc28b05652af61c98abb8b1a2ae62e1857286ab0d545444ab78b1a170c28c4ab58886138a294c5a30a5105a601781688a6f14dc2df85009567134427240f5882e106c07a8296956310ac23d40db81b60252557c45f00f2082c0e84aad80fa0fd22dcc23f08be073204fc0790b71026e04d8005013d1136215844503421132555c457046a01d40df4aa9848e11140d08a84954f05343634aa580ea08c40df4aa180f62a82551c1630572129414a456d8b4215b2550c241039d2a7e29d852c953b103c2264a9b86de092c1434a9986de0a1a045c0710192022a2d6c42b0899153622c84788a3f17142d840c18a8213c406044ed89da0002094c129060d0df61ba842507a20df227fc5bf0a9913de27f851e895b12b408284f70b592a5e222844c870f0ddc1c34a8580a206222d2c43b02ba0b0c0b9453b8b7e14da27cc443089913c6278853a8807100c27c85a488b7116c22e83f48a9f066c0ae823d0a9e05d420284071509153e00180050312103c0e744f389e6153a1c1c377008210f41c1451586ee010421e838489ef13dc28a4a85831200340e745078b42141a2ddc4a5052d16e611f81ca8aef0574020843d02e914c601d80948a3b16bc298447f88ce01fc0e8447d88fa101c23f40c182b2012c118817e817f02fc00680c089fb2a1424c8a8289f701ec22f81d287bb16e42dd84fb09fa15dc28e839107ba046a22ac5ab0aed114e22a840508a523b60c888ec952b01e4101809484a7094c549c46309250be617c8299082e074a2c7c5c30b19148e2c785b70a452a461ca83a487370e6c1e247e189a2139a24bc343068e1f8224ac46303a50c1624b840f09290bde17b807d03a10c0e18283f306052a3e216844a951b11b42388420951711bc23984209513049c0a142cd85160b321f1c3cf07c60f5a543c15502d1) (q (ReplayFast.packedGroup 6 0x11de23b848906ee104c20583cb089618b4313837b150212742358a5104fa18122e5c5d9029a17ca23bc40b0832122423b83cb0b9512262e583c911ea104c262848909c5172e2e585df029e173a2e5c14b029a172a47ac5f5029617a22b5caf70ad6274c0cb88f4960f05943a781f90fc5149617d83f4826f149409b4b0588a201ac581c05d11c92bfe26584dc95f3132c1fa4af7920227940c98a08957706ac52e4ab9840a11ea310c61d06f618822c6c38901f61632559c35b1565082e03c820b06862aba54fc6a506721a7a3bec03b0ef92a1603c81ca94bb10c401d8174949f0b4c22281869487128c14641b1886206c4513c03502e9278e207847a93af0b0c26d49c1829617ea4b0c14b0bc5062e222818a92970dec4044947888e061a028c051030924de0278184919b2a7c44348a9827602aa442c0491109226e2238188910f012c11c8885888205fa440c6430cd6052c32d469988be0814542448988321a64244848e90ff255c4f081fb149100de01b851090e7117c21b820908f510e621a843909c1211e21d82c3097121064208a2b13e2075c5234841908207640f589da908327940ef8a16903f118c57447fb8ff627c44b381ed148d1fee3fd895b03d624f23fdc1f703e22792019c03300d51fce3f987fb143a07dc4a347fb83be07844b047f393ae27ac0f289368e9f1fcc3a7894903c624e23a7c1e90e9d1fce4b489f303c228b23f1c7e303ca07dc4ee47e392a2077c49f4791886e13823b6c0050026042a007c003001e042a342c6850eda0214420478f8f1e1e4451b81e512e51e460f381fd12951e3e5358a2703d2258a3c4c7890f1e27e40f989ee8f1f07ac0f78a6a8f13278c52781f914851df621b81748ea310ec0b946a38ea2022404186a28e2712ac38947518cb2021c3d4474f83f62762391c03b02e11c7615882e08e272b5407f85950aaa0ad236ac2430ac50bde23f846305ee0fd22b1c46303990bc60908b0306720bc22acc43702e50bc62ac856305e11b061fd8089026d1a662098419092516fe221844b0b67101c249459390fe11ac41c4063881e112a030c06300c2006a2c7c03b15ed15ce03b80bc8abf0e242c6838d0ae615bc0988a90868b0d1409383068aa7001c14a4529882e12e2290c1230285115619c8117160604842af852902790f5e1eb85530b7d0efe23a84dc856712ac56a80ff06220a2c159438b872a0efa0e1c1c306050ac62c982db05b21154158838b0d821a6425580ff15aa163c2d986d50e261314583875d09c60dac1a884dd08d210cc22c84b90822124c1e3837f1576148438e471385b20ac4390845505b20ac41c586c10d321b545638ad50b16155c582872c8dab03fc1fc84ab0e251a66395811f0e8e1d24262875d158e138c1a886dd09021b541e4869885e70a2c19c82f316051b0615886c10e922bc43a346c18716115407f83f905621b0416c8b090e271c8c3e746d58e3e1d04382811707120cf458046c189522b2452e4699829a1922322c14d0c8914861bd876f026a27021c5c2b105b21b0c1c581170d762b1c368438b85620b6436184550da21b342558ac70d7612fc26085b10aae2bfc58486c485630ac41c5852109521f2458387ca8a430ac416c838b0f42045425f8455098216c42ab87c90f961d745788335103e1eb21edcac70f950e2e16c82db0b26115415884ab01fa14841c583db097e1e8c262875d06d60dbc1a884db157e1df44db82650b1a195c1e5879c87170b641588455095603f42908ac70716045408987508aa312ac3e745218f4a0eee25f83ba89f712fc3d243bb822a0e2a1c8c34f0166051a158c6c10d320b64563889b022a12fc360869908aa03e42c982d9158e2b344638af91152047c18881510d6e09fc1e583c9117e230c1fd8389072a0eec2a885710a420ac41c8813702ca0154040808901d621440598329043e13ec10b43bb87fa160c2cb83bb09362332360c69908aa03e42c982db0296205c40c8af1098a1d74400836b06221b0426d469988aa164c16d82d909562b542c785b30d32052c55d80f90ff21fec57887f30eba0c441b589c70d832afc4e1469988aa0b641fc84ab01f22b1c3e783db097e054434f8ab90796226232ac35309c9115638982db08aa1e5438a82db01f622140a8869888ab1c4c16d82d90daa1e2436084bf022a115432a814f0e9e2b1c3cb470b87fa0e244234455879e0f2c1e4878f0f220dec1fe8389071a11541f046d58e260b6c16c870b0fc61c5c26284e30eba2b1c1b583510daa136c26e84590866053425c863d08220f2424947e3897e0b6c3f1815101f60fe443983d50b22115434d838d07920e2444348738d360dec1e588808fc703ec1fc84c50eba0dac26d84a90f9f1f3c1eb470b8e1621cc563814b0fc51fc60a587f096130d1c5594b07898a136c3c9c36b0eb91c4e16d87130f262224563814b0fd92c1636f8b03822e2bfa580c0a915db2bb409e476f87ee0dec3b74aff8672207a442c3cb079221fc1f188848567154c1594aef95de2c0457f8a1303ee2512580c1d703da07ac4a44aff83be07844ab4aef95de278449a81e513a92bbe577893303e2276257ec1d703de07ac5164afb83be078c5244aef83b6076449c4abf95de112c50dc411097116f6526895f03ca286a27bc43b02f10e2e3e7838a87c70e242c643d9898e) (ReplayFast.packedGroup 6 0xf8601f817486a70d3c1a983e10d2a1c240a887868237046c2e5477391fe1b9606788de8ca71e041bd87828b130224043865289df016c02c86e4871f0ff41c743e18ee60d3c1a983c910d60f2c43688690b1a1e1a1c7c389079e0fdc1bd84ef0b2e0f842b785710b120e3a3b9c34f06a61c223b8c2c30f2205d2201c1570882100a37fc8eb032a274237ec135026624b21aec35d0eb91bee042876e8df3131454742cd822a0b3237ac0391586042a1c7c38f00aa02021e9c5970b160f4a35fc459162e1a1a2efc37b0712177a345ca07131a08c4509465f86f62b8231cc9470b5504b600a8019025a2b9a28cc99d0a3216e434582e10d7e18e437a865f10a11bd637d868987961a0e0a882aa8c731a2c4ce85190b720b8435f86e30c721bd43b5883d079605443414639864e26743718639073e197c3b586fe8c731a2431c468f89522cd231cc99d08a61b8c37c83cb0dfe01b431c875d146e09b41b783b50fc51a264ce84bf07f20f3c371811500ba03ec38587cf09522cd434483cb07922122344c6e30d1e0f1c0a886888aa303fc2a8468b933a16e428c883f0d16213c35f86e310961bf43b5c05d01f62aaa345c84f079e1b8c1e583c70d151afe35f85b88d171a3c56386fd097e045402e870b0d161c2c3eb468f897e1a3c37f884d00ae045438546bf8a3226743bb86e30eea0f3c3b584bf05c21afc08a832700ba1c2c3b983c9078e01b4229877108720dec48a468d8ab21d4427045198b721a3457287790b720b5c3468ae5133a1b8c37f883b01f201744288ad50a3215461fc85508d1b214c2dc86fd158e1f64346468b829e1a2a08dcab702351f662dc82d7079626743718839109e212c07e805d15551a36346814f0fb10afe26e82bf09b1267615885b88a230ecc288489b81ce0ecc04d42498492226a499c0e70511036e0778a4280ef01dc06d44ad8586069c2ac402d87a200b407784a3054e12b2180c3010b950d7e059835e81030e241ca808115210fae23a84f487ab03ec1ea43018b16160c0a442ff85fe0c021d4c3eb0751025e0068096923b0fec0428a9088c31234273439d88c20e7246ec365017213ac1f783c491ab11fc22f8aad03a10c2e0b18161061523362558816908b032c06388d48fc7256c06889008d6f101457645c194da1702355c8dd01a224720b4c6ab15fa05a450946ab93c227cc0ee89d88cfb0dec422466f87122c0232fc327098a2cd42d584dd09621a1a324c2b108a50aae32482ab0d562b1c35b42f5823e0c4c17a459b95b60fcc1b1428b861e0a2a27ac4cb06461372156c4f50a890aae337814b0cbd0aa60e7834303a10306060859a82bf0944222815e854b2c4402e867c8543075423d41c38686070a14fc8cd02d50a7614f82a9054a0aac14e89bc853f0a8414f89f7054e27aa14fc29f055a27b2150c99d133e0a844d142a5855226ec15289c685530abc15482a314c51d3e006800500c9109e3a787e303fa079c499402b884e0abc015816a815b01d455080ad0a1a151259cc3530eb92cde0778100965700540058098826f04dc2ca4a3f886205da49ac07b039507b60f68934927f11940e8487f858628fa047c071011d05fe025822b02fd07b649f887f03d607b44b4487f927e25740fb887e927f07e40fd81ef12ad24d649f8b2b126a07f443f4b2b83e62caa49fc9e7127e07c44f94b35898a136a276c4650399040e276810295072a0c39f40f181e20422599c4d109c508261048a5895b305241c48ad888cf119c0e74b318e3a0b7a55fc12302812a762338a9c896b2afc25a4b2f83420a1a596c44709252cae0fa89388cfb016433e4b29847a0c0a593c06d08a615aa1dec05b12010d361a684e880670c54360400f801e00ca040c08107792c96011842302d52a3e55a8527151e1362591c03f02e12c3e5878726877b03ac05083bc96430d6c3ae4b198f2e03f43e5438f87120e3a40ec39516310cf608b833d1039146e08d851b15a10cee1c480a906752bb6207847886770cec2418aec963f044c08b8720863f1f241bd87be83870c7c0e143c18b0e0f0258ec1b508a50f4e1bd83f707a52c6e233839c96330e2425e4b17880a124a293c42b08950e2e25884af090d04f6054813d0a4e0e2a58ac40b0826112a589c05b15552c46377805b0c912c3e1bd872a887310e41bf4b0d858200fc0bb4b0b8866168257dc03f14b12bde206841b08f52bce53d8a5b03d627fa55cc46b04d6021c4ae4a9d80fe074a1f2c45f03a10eae0ae8161042d0e9e1d383e5075503ce079830695070dec3a44a81869a1392536c407082e12ca533c47f00f20fd426781d094cb117c0e64a59886e05e2522c079013128fe21d8176851b03bc1464a37898a13723f0c3470fc114a6203852887d30d443ae42f5837a0bd21c5c48307150f9e1f383e894470d843ae49d393ce05a450c492790fa12ac45c42ed924e28dc53282ed14d5249e4938a2d05d2288a493c2ef05d6298247aca591506077451f484392be0f4449346a3880e2a72342c55902e610ec26c462d948a29341e889b48c0b26fc53383d114d90fb61e783f707d9177e421838c8b9f13141b284e48b970fdc57942f18d461a12145c28b05e10bce09082f28b43117c55c416983ae2bea0aac15502d1027e0b0809e8b3b08142ce449d872a1682244c12715f111de23b84890b95))) (q (q (ReplayFast.packedGroup 6 0x1da425f82cd0caa1304193868e88371d041e4877c827b2b943ae83e90e3e0cd409e8704882b105420d84928e571cac3c043f1829620521f7c11d023e2002183c3ef07e20c1a3b4c14b0fed1d1e1f784da8e770f2c155873b0d121da239dc7490e8e2ce439d47698f921f2c59c87688e572b1c46346558e5619523c0c81702961d1a39dc73b0db91df639d82aa8ef30b5c2fc47698d9a053c3ac473b829e0534366472b90e2220c42c811702411c5615888348e230d3c1b94655825e195217ac33705e9195632a87ec8e1b0f1400846ef9002052c39546e78e922bc439546e382962022369c8bf115a1cec563880f02961ef233fc14b103119de33b867f13e207f449e467f83f207ec4b3467792f227ec0fb8a728ce301fc17e466580ba2b4231bc8c5090621ba2c2c03b147d0bce2c282f30d8d18c6028893701d518be52c84f709c1163e10a82db0b1d0276001800d013918ae517822f1311189650b895b03ca291a310c1db03e228aa0b4c1690c4218940ec81f313b918964f381e713a918860b48afd03f2274a148c1af14b904a6148812883a301e40e8461b8f3a1e7c25387a08c2b0c9c05087688b7b0c7457f450f80f20aa2281ca6509da1372269c5bd09a625b40ed8a3089a707c40ec8954874f134c1d3850f03b6140a287c3a7145a07c44a843a783e607d40ee894886d718544cd41378456280a019c0ff15aa148c01940a18f260c9c3cb80a10e2d03e607f83f9026e2b5206bc0ff01f21caa05ac0b5028d02e61bd83a681431e4c05083270fe102861b58b39064e1e5c15883270c36051c05c80b30142035c158806d064e04340a88677055603ec02e845311c9035e31e87110dce020c133805b15a6143c06b461b86e2186c18e8329064e2ce438b8147021a24d41588621037a1e5c444882501f609744d446219042188442c805d1556215c1e5877b02a21a42310c8590ef603ec380461b863a0c9c30d87e5167221d230dc327063a1e2c0a5870c8c2f03ec38646158bfa07744d0460b8026001c04a4603806a05c2300c1e3137117f64d889a903de266213cc2790dc513ae38387df02961e12266c4cd09d504f608b813c8bf70fcc1df45f9825e2a022fbc1510d0117d62fa85f70da517d62fa85f70c6d17d60a785f48bef17dc0a7814b0ca117de33281510e9917d60a686bc84f309e413e836f0bea1bcc34081510ecd17d63ae86f10cfe053c56387d48be71bac1bd86ee8be30ac4036436d86da1d72095c1cf0802073409583f48bd30fa457881cc817b095c02683c301be01ec05e453780be14dc44245e7880a278a2f2c14b0ef5177e12880ea8b97241c47b82ef1209121e266848709d115ce2d380030ae5161607f80f90e690d8e4408151069b053436c42f381fa1eda097c12f098a2cc43dc82d90b0a1b3c08684b70f9203f42558453139d04be179812f069a2cc2179c36305e61314261c14b10150d8e56383f306c60b7a179c12f0b0a131439b82f3158e1b7a179c4c509a21cb418884c3069a0bcc390412f8b96131439b84c3098a12042e58ac70dbe053432583cb07921d1c39e812f0e85172e26284d10b96228c56385dd8296200a2e5c10d0b0a0c4407c84c509a212dc2e58ac716620b640a58453119a273a2ebc151029619c22e5c4b7065e249c4e34585898a21f42c28ac70fdd1616262879502961c522b7c10d053902de1ac80b6836f06dc229456d88e614622a5c18f08a514d60d78a3e8a4b14d42b6837c8a171164249417f845605fa281c1d912d1134e2698503128a079c4ab450383fa07a450944d392ba28640f28a4889231014203849085fb0bf4292423590862562108c211050902b611a80ac825b2bc4096402d884a00b2253c3f70bbd036e15380da837306e40364477834a293a233c0350b9511461068aba842b08543be407f80fe2c6a200c07f08cd0fb61e3801084bf097c2dc43d38062169a1b3c71701f61e5a1afc4d3094d09be01f82c102e105161b3835306d1049649a81cb024a05120bfc191019e09bc2a5851d09e22a1c200817e815702ac28585028677123446e401180220d7c19d896087830f3c1fe838907a50d7e2f7833b88ee0046008835f0676186c563861686770d7c093833b159a188a1d2c4bf022a165a1afc5f90bf600442fb8af10bf904be0a485850ade0fec1ca83fd06f60c041f6812f07490cee1bc8af884f70f444e2401180221794173827b0be604b42fa427b85ce09ec09685e90be218a41e581510bb909ee2f38631158e2702096cb39025908960de817d04ba28020c6c1af1619004600886030bad00460c6860106ee002c209840b00220f2c2f1845100d6188402e8914831b178c173818d0c461894096c4c50259063617386030bae106400a818d04f6074a0c6c6030bae089430a8115031a182c13dc0b3028e0d94312418d8c2a12fc2f2841908260044110818d0926120c1fe8b15147a28444688389046216641e042258c06175c17385e5083200542098b1506760d7c30581d30926120c51e81bd0b7209ec52b8225044629fc1698a10867717e408981210c16189451186228243048419d461f91921c2a301c5e302a217ba213cb07084d17c62fa858d0c5d179630f85e50032002c209840b002217c4315810b05622c14301462b81f618aa3bbc8b70906219a3bac08901061aca2e5c1ad10fd) (ReplayFast.packedGroup 6 0x2a422a863e821303e4108864a81f3029c07c810906d704bc5408b308213029c07c8ac702120844193836a81f3029c09e821102120e9407c831d06d50e9656680f98e960c3419485190142020c07c811f0e5d08460538211158e042409e83f901f605441d2831d06522b9428c80a1029612ac33483d70ccd0e96053810904222b1c2eb42118212029c186821106521464050813d0e26059c0a882f585621a02108c10902a21ae2084c0a7021218cc36586d1158e1aec0528211063a0f4c57286c508aa1b0a108c6cf0213029c08483d3027a1e4c3e3866301fa12ac02c851b07ba0f7c2604109814e1f343308ac7029e1d6a053c3c705ea029c08482f50cca029e17a87d904221ce42d186f905be131439986430bc20044195848b0b720de413580830e060a144ad80a70ae6263a108c2f50fb20e9435786f90fae168c34e84bf022a131435485d300220f3c1fc80fb0aa21f3c385869709520154335848b09b20de4236821107b62cb42d543a582a20bd63ec87b50d8e196c36683fd07120bd42b887bb0b461e6c1d283cf0fad1fde1b186cc86470c8c28c47f182a21d2a1f3c5d707cd1fbe0a5881a87cf0f9c367438d871a0e2439946ab8fde211435547ef81aa033c06988d280c7101c031411b80ba046a3f6c0e70509130e26187368fbf1f7c357452182a21c9205ac52101691f9604480e712f91f8e25f8ae28cbf0fdc32f47d98fb21ab23f0c7bb0fbf054439c47d98e6e05443dc47d7829215821f0c43707c11f564c481e113051f263e488d68f9728a44d683d11461003600680ea8f9323dc0f088ea8f8728ac0f089f08f6f270c1e88a7682ef00d40bb471f88be1c7c532477386820d240e6471f899604aa315c92912ca0f444b644f993e2259c0f08a2a84270ed410944d189f2134450343f1928e18ac1f846ff8dfe291a298c079040e14c2372c7730dca032c4c643bf898a0efa345c44307862a4a09bc1370d1513e626884f913c11c3e3db891f0196235a273caa509b90bce179870e870323dc48681e911ad027e3b487e1013e1f84273418987020dfc0018405031113be277871f0c751e763ce8a728f7b23ac48681e311ed1ede06380d111bd061e0c38185080a000c0ba47ad9326247c0fd89828f4307ec4b1479f89c62ccc276479d93e2078c515479193e2242c0c98a0a89cf24fc27346e38eca1e140be87a289f3064c47f425f81de0002035c0590da10036006800500d501fe03f86710dc5089e21884f88447097c1338822826f04dc4c48223130d04de11381368f170d842744653845a194a3c0c1af0efb10c454b46e581aa1b92315c62b0452089c4ca477183de29ca027c04f0ca91bfe4f881971215134637f8197032223ca23bc24f08ed124622c82050486299409584cb09a2124423c4279836a09e414347698486118c3aac20315d11cee026873a8e9306bc229421381ce084c04d4741834e05d232ac0310ca91cee06f80688e2b1dfc38a87a68e5702cc1b281468513075414442658efe099432d467980ba19e238fc05d0ce902a631d80a90c8d1c560de85b88e1b1d541bd87588a93152440047058f0e120c3e346ef86f61f02374c81306f62062373c45f153a1b8e55681d281eb03d41fa46dd86f6205a335c66b0c851b363a9859f8b3e196a358c5190cbb11ac3df46018cc21d6c0a786ce8bfb1b243aa814f0cb9171639e814b10210e5e04180890d610dae0a686de83af0dac2fe81d70c010d364a5880482130d3432140f3821203c40794307872e11fc1548306812b00c42e2809486970d2c1b9466582961992347c1d501420cc215ac16705691a26235873c875311ac4574033811200cc23583a88d0727d44b581e1145d19fe0a686428cd7016402e867a8ccb0544335465581ca01a230ac085104d157e1bd855e8b6f0fe41fd86d28b33168c16f458780b2016c379458580b2160602d86e8857b0af40b8457b880a286a1e9c3290c29036606c83d2895b083c25643d587f20f522b0c13d0f6d144601e8510857b0af43b8455b938604c44b34487890629e21bcc365024d0c2e1bc870c824f121c27240b7824e0d6418580b68a930dec3ff436781fe0d9a2a3caab102512561c485830b6d122e258847109b1118626284db071616aa20dc1cf000a05d21f8c98d0916284a118c981135208c44d243ef8432161410d40b1882202c21f3c6df029a192a058c4170925014e058805287b706ec15e89d6829304f439a88bb02922b3c371414987de04f445d83e711261cd41ed86830da6131425f81150df21b8c1e4875d0b9e16ac459833510c612041fe8389015e052424a839d0b0e0fd42ad8599027e0b3c4658231119d0fbe09e86890e690f9e09e873507b622ec2d186e287b704f445c42f580b22b420ffc089062611ac0de826103fe151c2a485610b020f9c17a42cd86a2118209ec13d07b604f43ac877d059a04f4366875902260f243e183ef0f5a2bc43e543ef82421e0c1f487ca859b04f43e440978006025a09ec13d159a0b343c0813d05ce1b9a166c781027a2bc433f413d827a2b1c3a486830e761b4c56383c911860e4443684830292161c2ba86650e2904f609e82cd08361b72166c13d0d060f241f8413d8dde0fbc395873b0da60b3436e813d0e910b36395867f07721cec3698ae50eba0fa42d58335090205242c3857b0ab6)) (q (ReplayFast.packedGroup 6 0x4f4086818f00da01ac18b82c6862303fc188431786ce0c44581871686230c444e142c7862e1a92035c18f00da198c3cb86d100d603f44724127824e0b1c3f886b8862f054439742f180660d2a093c127058f1f345638600857304643e74293831e08162fc82e0838700cc1b9415384da198a04bc7a50f0e0cdc3d8407f812e09f418d831900fe0814178809709962bc4158831b05c20ae409e834507960f243b386f302961f442c687d280ff081425482f1012e09f406184cb15e20ac418d82e703aa0b8414d82c505720b0c0e183eb159a0f2427a837308a61bdc237833500fe085c072856b0dfe05ec18b85650a56054c09989c90dd2052c541415382a613ec30d84c10a3e1f8a102cac905e1025e17884cb0636081416b809706de04a41f58ac9154612c418185a115fd025e10282d705e22bc4158831b159a0fac56482c505720b0c0e184530be217d459386ff030a014404b86ab0dfa198a102c2f106361c741a082c7159213d4239820509720a4c18142c78e3a0d0416343218792123a178cacd05e10c7e589873e863b1fac2c687e8861b01742a342f185e20c3418d827d060e1fbc3e6431986820dca186c2f1063609f43a58307868e0dca180c151029a1b82178cb09059b206c3a5814f0d710b1e18d8372856b052c339429588120a52132c06d0e1d04a601981288137075404d4257869e02d2111c3f30d0904de1f8813684230fdc33e41a387320c1a027c1a3009d0206101808083af095c34541cd83aa088a0ccc0330e2104e601982c6817300cc59a40a995de0f940f640a788fe29940e681cb150a0edc20380050709003649a81cb150a0032052c05d0331028e4dc8a5307a2296a050c26104d2208a04fc0a904ca0042040c079013d00ce05c80a30066029c09c813d01021314193831d06520fa41b680a50b560f2435f810d0142158c26c80ff03ae14a421d8a1b0925020601980b906d6084405c83250632028c09c80a700660c3428c813d158e0b5c15a88030dbe1b7404042b5963e04741ff846b027a0f3c2db837b07ae0f243a1872101f312fc07c42118172028c0198ac7014e171209cc03301722b1c05180a702720c9c18e8329014a1a3c04d86f9027a043407f82f1011224b209cc0b9014600cc093cac707cd047e36c88090b1a201a05cc0a3006602e4053811f02920b3415a82f3025e138c24083010792201c0a58732823f028c1b180b9059a00ca05cc0a30292028c08f80a7042204e41958519024e0224235814b06f602e42be83c90aea0e3209cc0a3023e04e426142118146047c0a5867e823f028c0a480a70146047c1088805061a1b64405832106561ff428c834d01010846019872b0b360f2405180a7063e131419585ab0a321afc26c84a90646022410843238e6207fc447431f915e22d42c6873683ff03ec1dd411f8146047c33286d8823f028c186811f0fb20c84195851903fe190c1ef86a083ff1f6419585190066168c190811f01460c7c1d1815103fd0c7e05383cc83ff1c6c38181ff0e49047e05180a7023d0bc617886db02a219b2178c14b0c890b360978adb05bd0996246878a8147028c132836b0065028e05187b904ca00cc16687a705be1b1c2cd8a230ea61dfc089812107921ed2166c03304ca0d5c16f40a385e20c7c05280a30cc10296194851881470994019812f063e2a0456383230f460cb43d7875b08aa028c0528785059a1f12196c2650f290c8e18f82f10636146218fc03304ca0c7c19785990d990c7e17883230f710bc618f80a703aa0994019812f065a2b1c540833306621a3c1f4856109560d8417880870b12193c32b81bd05150d861088560866700cc584832d8cb607541328333014e00cc196831f0136021c3c6826b16420a1455c84d712be12ac2b0431f814e00cc3d98ac70bf90afe1bd8ad884cb0dc40198265057e0c9c19585ab0a3212042cf83c908d61ed43eb82f786f60fdc1b042bf86e21ee409e83f7014e0c9435882bf063e0f2440e87c4857f099409c860084cb0dc401980a707aa0cac2d58519090209941e482bf0eb21c343ab83f707490afe01983d504ca0f24262832b0b56029c2e786bf057d09961ea83210066131419585ab05ee0c9c1b880a70d9a026c28c85cf050a099432d8715010e25121eac75b00662b1c3dc43d386ca2b121e0c115097e0f021d1c365091a16d21b8c0a706e20c9c3d94371814e1efa042c37b010a197c48e80cb092a15e215ac805024f052c398411f8d4e054439840f9872a0e242cb85790745020608f83d28067049c053830d010203e41948519014204f407f84ab006604f407f84ab15aa16542aa82b5056220c207cc127029203e409380a711621ce42c683c9116d0bce07d82f281f303e43574081814e049c45e83dd0b6e04f4460874b06f603ec1ea858b0b22160c2bf83fd096e222c08684ab13960dc42e183c9010223121fec30d06320c94455851907bf047c1eb43dd81f21ae21ebc37b07a703ec1ea85230d810e96235836187121272093c7bb024e03e4053813d0cc60f243e086d10f8e2c641f141278f760c9c3e640f98fc203e409383290a3204f4050808709560846235876e824f1d2c084c1510f9903e607c80a702a21cfa07cc7c1014f0f2c05340a986c2049a053c3c70422029c07c864d158e18d4084831d064e0fa457286410c7a) (ReplayFast.packedGroup 6 0x3c13f80330032114c07380e101ae29d4229813512f5035e229805101ee1264539871f01ad03de22980510a320c4c1b781350dfa25c4490810d058a08ec564885c81af156c4b380f701ad00660288019079611f200cc3cb001e003413b83c9060a014400c851881af014428c89c307c21f0a00cc8c10c6e11ac3f2400f827a1b44006827f0ece09dc12d80510a3201741e587c10dde11ac1c985750b52127c1e48704801b003400782d70f4a13ec09e86d105621d9c1e783c90281003e00682b10ece1b4409e803300a2146408687971632059c255800f133e1d444e3400f801a1e5c598803300a2146418783190f6100361e583c9027a0fe400680fb0235003606b803306e60f2c09e80510a32003410c800f003209a40f140198686125c0a58708801f04f400783cb00660dcc06b800d04320f24158845300a21464110825d03c60d043388ac905c2006416182c50ad6037c11842198e7e052c409400d81ae00cc1b983cb056204f40288519159a0e441788353001a097400c81e3114e089444c41e38112078c189876b0e5d035e1e583c9056204f406b86f2801f0ac441b82b1027a014428c874b01f6114c02e8269136e003c48041e3936a1bd44ab4187830e27ec0ef8a3a830f07e40f389da830b06144f88771148d06160c281eb03f229520c2c9fb03e627920b4c0510a1d058e4fb89ff03e627a203fc05100fe1462096c9df03ee254a087c46b112d042e23588a4813311ac40840178066136a004c0990c1e00cc0ae80170012058c087812d0539027610c81690a310266019841f02ba005c004840d02c6026404e810f09760a7204ec09d06de042a096c41f081a12e2085c0510a3205840ae8aef025a05a204ec09d02c2058c181875d0c31027604c80510a3205840ae8163061e027408587f313d6078c176812d876a2bda085c09d0132014428c830f02ba005c00482ef13de0a8c08789be813b02640288519061e05840ae80170012058c50e89d90546043c4d64099813218443ae861281331844028851902c2184c1f483470c0e183413081bd06de284c18985ea80d710142d94019830a18c40c3809d076a05a200ac4cb09d900460fb89da801700441e480150bb2188c02885190066002c20c840b08f20fb43138b2b00d61d0455c4015802a004400c83c70c39006609683ed0c5100562058413089600542f783770016006408585e3029203ec1bd89c8802b0044019839f0016106420e8015081601441e4847b01321384423806b8a32106400a818903da01ac0e741d3874e086c28c4189843a109c28c417d80660c1a0a9ca0f0326245a0a2c145123207f44c2414583f207dc491411583b203f649283d1129903e60f881e513520f4450a40a584820a0a03fc1ed150a05a2035c24304820c2a02bc5870d010146158805100ae04f4035807f01f60f2c1e4814b014a2b1c06bc8310b1a20ca052c7d107c61f4a03fc13d006609f43b283cb08720f24229876101ae1d8a035c13d00661af437883cb08721bac2f983c908a61bb4537813307c5014602b813d00d6029416b83cf01f20f2c07e83c9028a052c3b583cb113201741e58453079200cc13e837300fe12fc08a80510e160664406414587f2046e39f855f0e8903e607c80fb05ae05141e5889d022a046c460414581f62b1c1e5814b0ff2204408a811a81f30b5c13e874b00660f2c1b9845306a21c8439e870706f605f41318a0903122942052c06b05ae015c09e83cf006609f405283cb079210e422980f901fa13ec3d28141822a017438587c680a30cd41b48145060a02bc0be82cf0aae16c426084a909c22b2c237814103a601445028a110452282207ec45305ae00cc13e807f07d2131405c8639146e0b0c373856b01ca085a07cc6c90d96035e1bd82bf09362942052c6cf04fa1f340198ac706e60d443d184eb0eb61b8c25f833d04c6029429f855c80d701ac02b827d01f2035c170810d027a00cc1e583c905e2114c0a58311063903e606b813d05c21de4086803308a60c4438b40d785c21de408686d1027a1de401980d706e60f2c1e4843906920b4c229830501f203f43cb40f9936e27244d386531399035e3bc87cc80d7015c09e827d00fe01ac16b80d705ae00cc13e807f04da0dcc1e583c90872114c07c872f01f6052c13882c502a626dc131835284e30f240088453006609f41e584e11596136c263830d03320504182805101ba11241d58a8a81f300cc21c83f905ae0f3c59c80b9146e0b14234815301f603e2136c07f115601fc563826c81f31b5c38c8727161e1ca41ff811701f109b62ee872c81af04f43628799097e04541e583c90f520e3c3d5406b80ae04f4019827d00fe01ac170810d0ef222ac1e582f10872114c0a980d70c2d054e4e48b0f02961522035c07f05c21de43d840578562054c03580570bee1bca0a9cac700ae17d2035c2b100ae194403586bd0ece2ce40a7874c80d71d9402bc12700d6015c0a98151024e01ac02b815305260ca40c7826d029a1b84229813d0be2016c485890102660dbc18f85fb0285054e14982d7031e193434f811515ea114c09e85f100ba187c3b586b5078e1aca02bc12700d60a4c16b818f00fe198c368815300ae114c2f8890106de09c404b891285270b5c0c7875d07d218e405c836f05862c9a035c293024e0ca40c7807f08a6)))) (q (q (ReplayFast.packedGroup 6 0x1440f280b9064a00cc58483b503b610dc14084e906e608d4008428180a20dbc1a881cb03b9079608a8051076a0a041588b0907960144019875d07d20bbc54c81e4863700cc51b41e7932e26440f3898a83b7076c19584cf09c50a665848051046a13a41a8831c81fb0a6407e411f823e201215ec46308b2027214cc5850cf10a2e2f081510bd906f6325864305321934578864107d218ec0de8b390c6a2b9431f8117098a171c14580330c7a02e426e8433095e138c07b81210c8d0a660288642841717542ed85c9158e17440a585cc83b3256c4a781d912cd021e04383970f7d045602881f100a2045422f82a1006621cc10582bd06e61a6401980510636117c14c800d079a12441e242bd886610ac15e84cb002d0af6028859d0ff5028e181836f014505e6028817905b605d208ac115057904b60968682822b01440f8820b006604540f2c1dd056200b2051c1dd00a2010401f80a3027904b609681e503be2502105c2b100a20bac2d683690426163c0288033041621021b4c213038507de4fc897303ee29aa092ca890249082648b890b03ce23e2029c26d0412014a1b3c34b14e50d8e47381e711dd0d8604d805086871f541a14353886e00fc0ba434b8696253c0fe8a3a8697079c0f28978857b0d2c15e8051069b039c04d434b857a0144019834b163a19da1a5c05105d6149c028834b067b00cc008c4f90022079419e434b80a207c415e869908be2c2c14c8ac9001a08d4161839b07990af6028803300fe078c0ee845f054210ac3fd407f80a2026c0288033001a05f41b9835100fe07c42d583c905790d1e219829c810f0e5c0438660868b25f453c81f713f90d0e48d891903be247a19ec1df12790c6e0f8845d0e8e10cc15041098e96042435c42fd80660c6a0e5c26d05fa072a0c3c1870f3909c602882b103a9072e1368271155a072a192c3250a4d0cde3ba8968866704f443d40118022253a0a2c1450f590a560b88173000e0a52198c3b501350826186800504110c6e00a84dc85d31c04174869110aa003456385e50fb50ba63bd81510e0101860578abf00c1068e0d18050816f058405b42e58636014215dc03309bd05f60be800c85330ba4028427d84fa01420eecaef03b9046e019811a83db035c26e41e383da078a147c2bb04c507ce172828f05c507ae0f581f3053223a20f9c1ef03e623aa0f5c90311de07ac486429983f223fa09cc299027102de22180b6860f06b4183405385060eda007c053001d0c660d68318865f069c10b41d583aa16920e8c1d503a100560ea8014865b07543f6432b83aa1532194c1d50e4502960ea80a481530754054405180a21462193c1d5154d029e0ea80a6812b075404a432583aa1ada191c1d515ad0c7e0ea871e863b07543cf431b83aa1dca18cc1d5144d0c5e1df8518834707540d1431383aa2c8a188c1d511d90c360ea8ac08617075420d430987de1462183c1d50c050bc60ea862e8523075414842ef83aa140a175c1d50bcd0ba60ea85e88257075409540d983aa0362169c1d50c1504960ea8124859f075446a406f83aa01ba163c1d50ae50b0e0ea83e484df075413742bd83aa1afa154c1d5156101de0ea8076853b0754343429383aa24ca142c1d511350a0e0ea85ae850307542e0427f83aa2af213ec1d5055109ee0ea893e84e30754276426d83aa1002134c1d509ed098e0ea8afa84c30754522425d83aa299a0d8c1d50361096e0ea8a5c84af075440f423583aa1b52118c1d50b4d08960ea8592844707542ac421f83aa15da10ec1d508fd08662378518841f083c28c416f82de14620bcc1d502f1081e1038518841b083428c420184021462101c2030a3107160e2851882e707540b9417583aa05d20b8c1d502e1085e0ea8280842b075414141cb83aa072a0fac1d5050907c60ea847c839f07540e741e3843e14620eec2170a31076e0ea84788123024428c414388ea1462049c0930a3104560d3802c822318b43e581dd04f629c207ec5810c8103e607c821914a903e60ec81f3147502ee09e809783c6025c0f881f312ee25fc1e8892e8147134c07c862d0c56076c4d683d1145100b602885a500a20af40168051159200cc00283e509c1025e05181fd046900b6016803300a2025c265830306120adc111409780a2025c00282bc812f00cc270805104de15dc01681f5086e156410a8175144e0adc001813d0eba00cc02883731596025c302800d08b6114c0a1847b078e02ec3878a9f0ab6193a04bc0510a32025c07e8955126225d408a88da81fb04d40f289b311fa28e4512811905d21b1204bc13d00a2146407e813503ca04441e889af11c226ac04b80d105d209dc32c41119466287c17487b081fb04f407e8111125625bc46c81158266046417586c4822304f41e88453125900b6028803304de15dc28c836f0d1a0af416182b7000a00ec270813d15920f94269802d01f303e408a8234805b134c316862b0222076c4d68a29026200b210dc2ed03ce086c1748a20843729f451a81e714d108660f38a1683eb0b5c01980510d19078e316862b03ea271453883d114f502de23180188017002c05b41678016095a05ac00b0169050600583788237002c23040618016018207dc00b071503de005848481af002c264401b80162a3200cc00b0841003e005801a801b003413b83c9060a) (q (ReplayFast.packedGroup 6 0x8f453580dd141903ae01981e301cb06dc06f40dd8326054c4424093886229ca02fc2b702c900de4438a0c804b05c4012402f836a29ca012c0331492009424d8a78804b00cc0128a0d005e1e0406f402f80660094506809d0792094a012c033149203744c980df004a017c4f981e3012605fc011802f121a00dc538405f81be06bc11340258066037c5248025032a064448681b113e5009601980df004a24340d880e503c5009601980df088603744c98a490456012c061805501d61444538802502ee017c08c89c5052227cc04e82bd033a10a412b82e704aa29ac09d817d0a5a05ac14d8321006603c20bec567067d05de01980df01ba01540758993149208ac28085670522027415e819d04ae0b9c12a8a6b02760cfa06fc03314e50376019817101ba074c0bb803301be243406e8969003e05c40f18a49018629e453984310f0228340be8119031a27120bec195009208b429b417783ae29ca0b8c033163a29ca0afc033032e29cc12d89f2810700cc0ca8a0d02be29ca02bc03300a201ac00680830cc6015c04d833680af01ac00680830cc606f40b8805704e6066415a4057806601b402b890c82e300cc34a83c7060a121c35a40838066021c14d806b001a01441358a490106026c04a890d0222063c1398a73035606844f98a0d00460f1c18282c714f2264c14f8429050a29c2041c03300d601441358a4912d2020c0b880d1121a06a401687cc82e300cc0c4805112d209ac52481710482031c4c94171810e01ac006805105b608520b3c0330796005c1a38a36821b0b14086411180d6015a085c74f064503e60d6817681eb0cbc10740e381c60a2205ac3b3007a0982052c2ab15721b4a043c08700d61e5c043806b001a1a6c0a88716810f01440528315061e01ac00682b10f620b841aa808715921802043c03306820dcc043806b001a014425c84a5042a2ca416a40a5810e014407c80f50216021c0288033014a12dc25c80b5098e044425283ad07ea12d400882cf063e0bec139823d05aa0b82052c0330ade00cc02880a5022a0ec407a810b00d60034004810d05620b84229821500da0b44021879102ce17d2052c2b10066138407a8189021601ac00680510066029413286b881eb021c028827f027a03d41588170816b021c00484b70972104405a4171806605c402840f5827a0144043810b001201e43b480bb096e03d40e88755056208f42298b3108920d7c00c40f588ca0144085806b001a0ac41b78215039208f407a82d51661042e043805100660dcc1588173021604f404e807904fa00cc0be8050827b0ed408a410b810e014401982b102e60dcc0f181dd08be0b9459840f9856205ca05dc03301f102d601981ec810f014405a808705620c4a043c06b006602d421d843709c210c4028800d0216026c05d82b106de085404384fd049a051c1664087827a13842558051013608940438978821701ac01980b5087610dc2708431080e10141e3848f09fa04f4255888a816b01ac0858115085611c4028810f001a00cc1588b31016a08543fd410b8c9201ac0068051021610fc0ec83b30135076602881b3806619da085c051006619dc2038051006612dc2de81d1030d02d616c834900d600340368051022a11c4004810d021602d4166412d80660c143bb812c83470f2c1c3419d83a208d40f140bb8a2a02ea0bec6a3030902ee05d805082f30764310862482c7058c57940f5843a03d40e8416382c607e40f78a4c81ff03fc0a44169847a177a097c1b3051104a60da828881e7185433d400b86b204a400540f1807203c4097825d07ea03cc1ad826c82cb0b440ce829482a714f428688a8826f1eec09b83c90fbd04de3dd813711620fec45b814907120e541bd82bf093212f209bc7e1079603f2088c52909720a841ec410f876a07c2085c1f1076a10d402140fd8d5e196c35682ab037a02e425481ff0d3a168c3fb40f989ba02fe265827a81471ef41b181f903be23ea02bc0570b0e01740de409983f22502040c1f9010208f40a9408182ca061a03fc1f700fe07f40fc893a80ff1e844f7402b93e229bc53b89c30a4a00aa035c051017e01fc158808106de13a4113834d00fe0144158877901020dbc2748271017e076c18d8ac7006603f41e4827701f201ac102846302f20adc3c780a301320d9a07ec051056202041b784e9017e085424683cc8133042c0878339013103e603f8051056202041b784e9017e076c18d8ac7006609dc1e4806b06160d9c344809902961972040c05100fe0ac413780bf070609c40ed80330176014403f82b104de02fc1c1827103b60a4409b840706c200cc028817d03a204f407c811111e901fe05f81db0066020403f81e28103076c01980810532062205fc1db01fa02fc09b816901fa02fc09b808183b601440198081056205c6229818682d3014401982b108a6061209bc03b02f103f60ed8051006603f40f181d30a2a0ac41db8aa503462a0415b829481fb076c028803306de13a4584823505620624272821f154902fe1e581db00a200cc1d980bf06de020458482b108a6061c158806d00a200cc138832904de082415b80fd054a086c3db8a6e817f0f1c1e5840703b62b1c028803302d200ec14882b102e201b416b8b0906e607441a88209017e13bc07c813682d3101c0ed8033013a05a41b941db822a) (ReplayFast.packedGroup 6 0x642009c12700a20874158808705ae01ac016819d0586004c03e876d07ea00f4084419d88a606ca0ccc1950562049c01681c3069e093c59385f4832b01ac0848051024e00541368195032f2ab4186419580a20bf4093c02d032a04540088126832b049c01680cd00a2004404d419191de12644784097843e09bc0ea8096805b01ac158802d021100ce01984e6810300cc040418d80660e020c5c0330685062601981e682c700cc0b14179806605e20c3c0330f2100ae019802a830b00cc1a24183806608220a2c033028901fe019807e82ff00cc3e4417d806607aa0bdc033030d05de01982f0812f00cc04b41738066172a0b8c033030902a601980a882cf00cc3e141658066156a0afc0330dc9056e019870e82af00cc18b4155806618b20a9c03303a5050e01981e2827300cc3fd412f80661e2208cc03303b903e6019894281e300cc4b340eb8066282a072c03313e1038e019890881bf00cc53740dd8066137206cc0331495035e019890e81a700cc53a40cf806624e2066c0330311032601988ea813b00cc04e40c78066297a060c033136902f601988e2815b00cc48240a38066290204ac033120d024e019890a811f00cc523408b806629da041c033122101d60198a0680db00cc4f040698066235a033c0331385019601988f280af00cc4ab4055806623fa027c033132101360198982808b00cc5154027806623da012c03311bd006e01980d7003612bc26d401b8066035c00d84dc802300cc0088007004a0f2c09e809501d6028a008c025000e009c01982db08a6004201ec4c709aa04e2003c033000e00941da81370df20042003c033000d009e0138087026d009e0358033004e02741da81dc804f0b7c0138025006f1314017c1670b55009e0128a2303e900960a1831b00a204da010c03309a1000601980570002001e51b81368003009402b86ad0066001c5248021006600040188025004e019c4c940278066001c0678a48800300cc0038a49000229e44b481d3019202f44c9402181aa243200cc1a705120832003c033000e039448640078066000453c80cb132609341e185bf14e500060198019121a001c52480d500420004012867b006600bc0d78a72804300cc00c890d000e2924000802501aa01ac17a401980ae00bc0d680330042013400380190caa074a010c033000e00640e9804f0066264c5248a2d0452115c000802f090200940bd844104b203040d68026803300cc0038a49005e00841038969035a00dc4c980c9003100de01a81ad0e75008601781ad0041009e0e68674804300cc0038a490032034c067896901b2264a00cc001004a19ea003c033000e243401781a70066015c000802f004a0a24106896901a219ea003c033000200bc01280350352015c01b89690e76264c063867a800300cc0c780250002006402b8007132600bc01b8969018e03f200cc033000200bc0108019040228b200cc033005e00040c7800713260064010890d12d2007c0628047004a2a8405685450772141c047839f079900860c7802500ae0a2200cc025041a046414440018066001c4c9818f005e009452480010032243402380cd02be082c5398207061210c40c68a2d056e27140ac80751542298401080688033063c012806c800300cc0178019121a00d40038993149225a4064818f004a00f402a80f9161a0adc4e28a61026203bc0ad80270192082c038808b0a0a0004022806480ab00cc049802e807b00cc233818f004a09bc10f8097055500660198007132629244b480c903a608bc0c7802f004a06545398a0d0862111423b801902ea05cc001818b05ae03f200cc02f02ba120401280510d26071400c8025099a1aba003c033031e00bc01e890d00aa001c524808303a5001e019802f007a243402a818f01be2b7c0198025005e015c144890d1552283402480dd12d2104400382210482092c5168a6b08ae01cc0df854109e2060c16482cb14c20adc2a98534800f00cc207802f086224345548a0d009225a400f80f1145a115c039823301c6001a078c30b0401038e0128a9a800f00cc2088431031a27145548a0d02ae038c15b8535010e001c0f9829681c700cc5168a6106060bb407781c10c120ab2034c25f0a810156019818f004a0154524820d01e20a2202ac033031e0654539877d141900f60c7802f004a013401a8068806f015c071820c805f00cc4f9802f006e063c01e890d009a01540f18153031101560c78654807b00cc0cb8193025d00de0198055006e00f402b802503e90376019844101b900f60198037004a09e45394037806627cc11080e5121a00bc1238a0d110a14e42978023004a09040c48037007a29c4214816b0536021c53981b5052500f61d9803d064d054e02b802504820a1a097ca4901bb29cc5548a0c805f00cc01780558936292201bc03302aa0594539402f806603744c9802f121a01541018a2d154215042788037025d013e0278a0c806f00cc0c7819f006d04be0198adc80ab00cc017890d004a015c097402f806603744c989f3004a015408c8153005e0a220a9c033040628b455085410a3a29cc0a9815502cb144453841538066152c539411980662434078c02501d70ac408840dd8066264c4f9896903c6062406f80eb121a015c01980c5004a03745978a0d04721a4a06ec033008e03140388221047e))) (q (q (ReplayFast.packedGroup 6 0x40138021006a0142015c001004e117c00f8021031e06c40d7823d0053061c1e582a8804f00840118003004a007c0c580c501fa07840008045085606d41e58054804b008c000801f00421a6407081b1036a059a011c02100b6008400f80cf0002000c078844d01f2064c02840018046000400f80cd004200941e5803f03760054031812a804b007c066805d0041008e0d9801f803e00a4078401f8042000c00f80270042008c070804e803f000c00f80c500e200a401080fd008200f40018047004a01140ac80df06ea069c13784ad01ea088c0b2806701160adc015810301de031a01ec025086e00841e585a0804b00a4012804101bd00960208029004a00040018021007a03c402583cb0da6016413a826f03aa022a02cc003004203c402583cb00020bf40dd404b81fa06b40628241009d00a60138020804b008401280278356114a012c001008a07a40784003804201a4012818d02fe009c21b8073005201940cd835302ea02f4001824901ae115c0258221048a017c01380ad02e607042a184f301b612b4041404b8042066c0d7402980960094013818d02fe01a403680ad00de00a405e82c104c500a604184a30082038c212843706ea00a407782a700b20f441cf8089020a0a7428b80d708ae100a037c02502fe0634256802080db00940bf818d004212b4012817f031a0a3c05e804b086e009c02080e300d2008404183d100b20e7c044829d01ae08cc3c18275056e088a02cc04101c6020c061807300520df42b4850902620232025c02502fe0084024c1a703610096010809302520094010809308be01bc18f803f84ea114a01ac275002f00841e581f11616005400b4025808201a40008035012600840fd80c90a9e019402080e3005206ac21881af036205d4110823f0482030c01f8095004a02f40258071026204ec055808c808301640108041036201240e280590042010402ec0fd035a09040ad405b836a03c202cc3b30136010601080e70092008402c8041087a068a02cc059085e06ca02cc0cd0366068c2298063000a09d40e74049886a0ec41bf402b80b2017407e827500a1008e06880fc8043008c010802b021e00e601b801280470084198802a8043034c07e815f0056008401d80d30461008606980fd02fa03540b880d302fa03f402d8021034a0142010c02b01a6027405a806d00f205f407e8001004201d402c808f06220304011803900922c9420b84a1094a14b40e880a309fe0b9c1464049813a10b405d84b280470304036816302aa0abc0a480c1009201b4011809d00022c9429685330a76144c0838b370202055405180ed085a129405b80d9088222140c08221046e0b2417c812e807310b4036829b05462bac051402b807200ac069c3cb000206ec02bc31b002500e601c817900721d2408c405585d6113a01cc03900560f2c4398138807300ac215845f07960a82015c0fd0056035402b80fc805709ac02a401d805e007411081c2803b00bc07382d3069a0ebc1cf821300020a140bd8769152a007401c8187012603ac06980e500ce00ac44284230a7214bc0b5829b0546031c17f85ba80af034402b41c5834e03320b4c16904a21aac07e408b80ce037c1e8808a82370c7c08c401982a2046a006c00d003103d600680f4825b00340964129801a04a207ec00d01f9047e006811e8387003419641bf801a202a0dec00d05e506ee00683a8836f003414941b1801a0a220d7c00d042d06b600681f4834300342f0419f801a22520cec00d10ed06660068804832b00344474191801a1ed20b7c00d10f10586006886082830034399413f801a201a09ec00d112104de0068734826700343984127801a1cda091c00d0e35046e0068738822b00343d34111801a227a086c00d0e49042e006879a821300343d940f7801a1b1a079c00d0f7102c600687ba815f003442d40a7801a217a050c00d10c502460068702810f00343a94081801a1fd203ec00d0ff901ae00687dc80c300343f34043801a1b62017c56b03760142007c00d000e1ee40068007001e03f40a88736801f00341e483cb0e5622d445788650292120c15f4007801a02e418d84330b46131400383c9005e1cac1e5875d0b56086437b84150162124c05784b9088e0e741fa8123027e003c03082e2801f02bc007809102de0b140214007801a02e418d84330b4601ac17380fd010e050404083cd02ae029c003807d108d021e006828a810302e418d84330b4601f407b85aa80fb12bc598406b801a01ac07e8acf11460f242d180b90796228444684a90e4a1f5c1e0889e80d701ac03e800d06ba1cda03ec151001a0d743dc406b801a14843d34051801a20bc0358051001a209c415882d017212a425383c910510146006805100d6209c41780f3105620b405c831b095211a43b7406b801a20bc2ff806b001a20b4511811b05b901ae006845300a220b400680b902ae028410b808f021a04cc4db4051801a1d7a01ec3a101e100d607183a100d100c60188035028500b600687f6802704dc006c01300d60032009c127032a0664121823d056205840168051010e01ac009819d022a114c224810908e2006a009c195024e004c0e3819906de09040a3806b00a204f405d82cc80270654158819906de049c12081470bea090c11e802d00a2004c55781d10216044435181870102) (ReplayFast.packedGroup 5 0x662008c4a907921bec07e4005800a01f2003c0070282002c003814b027d001e00f80070906004c18d846905ee0522003c013000e007c007c00102ad001e003801f00260d5c2d18111033204cc0898120801b052c09940078016001c009801f0002055c2d5875d09020cd400683c90059003608f811d022e052c33781408017003c0094007800e002c0404007803e001c0cf400b8296048a002c11502960432000c001000a00340118143001610f418c400b801a0004011815302860014018803900222a941db82bb043a09b4134800b005900460028001001a008c0a18319001a00040118143002205b401c800d0002008c0a18097014900460068001004600141838142801b0014010800d0002004409c400d800a00e40dc4005801a0014000801501ba027403c80be802b0034008c0390661003600080050286046422f8011054210ac006811a802300140008119007203f4008801501510046000800502860eb408d803901fa122455983010161001601c80250a620094002887300ad0016012801100a60a0c0bb8033000a0b0c5598012802300e407e80010036114c008401b878e05740b6801b004a00040138515006613540098ab507b6094c27140278172004a012c001004605e437c8012804700e4011833101b9008e2628012802b01ec355401180a2099c1de400d82d200ba000c001004a0044012803b00ee0054006800101ce008c07e818301960622012c015001a00040668023004d00560068001002a03340d58028802b1144008c0110699003600a83cb001900560008025001b003421b829d0b56004a006c001007a084c006812d006e06b2006c00105d600ac13a85ad04260cf2000c035035a039c00a800104da065a000c1ad01d206bc0d6803f0002069c07081cb028a049403f800d027608ec0438185026a026201fc23508c6090c265812a807b00f41e481ac807b0f241e3802b805600d611f875d002500ae04d81b1005606ac03182a9019900ae04d81b1034e0cf2014c0cd0046114c013c34b000100960248010804703a40d481b0804310dc18c401f802603cc00781bf0296049a00ec3cb01f9005e0a68060801b04ec03540038a16027c24740018042000400180e70019000e0008017003a008400080e7000608f40d640038006005e0108001036a06da001c17b0002084c0104001803e000419e80210046000c012801f004e013406280fd007e00840d781b5003e0cf4000c0230006009400f8027009a031407e8001002e008c0018025003e009c02680c501fa0084000845f04ea08f40148050804f009401180030042009c07e81b1018a06d402740278056)) (q (ReplayFast.packedGroup 4 0x4c3eb801f0636168c0038469000a053c17b80008017004c2d5801e8013004c00584bf000e1f5c00183f7003e02e425482b90421000600a80008007000c004400180020642005c001021500260008108800f000407b4005810e00060008003803e003c0094001803e004c0a48017000200845598a23000a0acc0ca40018016004c00b80ff003e02e42bd84a9063611a40a48001004600442d5800700360062000c00b00260c6c0068001001216ac28580031566001415983e30279005e00f800b00261d7400382e9003a0d9400b4023891a16aa00ec00b066606740de800b002a0f8c0b74011800e1bec053400b80220074021814d001500760a8800b80220054005813f029600540a0800b803e001c00e8013017202440d0800a803b00742c68148803b007409980110296066200cc06b02960242008c01100260c6c00f40118032008c00880128047006400a801d08d2001c053802307f60e541c484bd06f6028200cc01902a204cc09b800702a2024404281410676004a00cc01f001e0062011c00702c100860848007014d0016009800507a6045400380ae80370c6c2e780150a1500461b28011028d00561e480fc802302cc07e400180020862006c0010ad9002e07d85aa800f004c00f800b00020c6c23480b902ae001c0a48011001a) (ReplayFast.packedGroup 0 0xc00584810012)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok15607 : (runProg 6 (evenMask 217) (s15607,get4 s15607 0) p15607).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H4_R1_H2_R1.H3 := by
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
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z37 := (m.upC 1 0 [0, 3, 9] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z39 := (m.upC 1 0 [0, 3, 33] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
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
  have Z71 := (m.upC 1 1 [0, 17, 33] (by decide))
  have Z87 := (m.lowC 1 1 [3, 5, 9, 17, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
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
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
  have Z285 := (m.upC 5 1 [7, 1, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z299 := (m.lowC 5 1 [7, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z383 := (m.upC 7 1 [6, 5, 39] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z519 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z531 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z803 := (m.lowC 15 0 [13, 11, 7, 31, 47] (by decide))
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
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z924 := (m.upC 17 1 [19, 25, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z990 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z995 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z1001 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1021 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1023 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1038 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1082 := (m.upC 20 1 [22, 28, 4] (by decide))
  have Z1083 := (m.upC 20 1 [22, 28, 52] (by decide))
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
  have Z1119 := (m.lowC 21 0 [20, 23, 29, 5, 53] (by decide))
  have Z1122 := (m.upC 21 1 [20, 23, 17] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
  have Z1146 := (m.lowC 21 1 [20, 17, 29, 5, 53] (by decide))
  have Z1147 := (m.lowC 21 1 [23, 17, 29, 5, 53] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1149 := (m.upC 22 0 [23, 20, 18] (by decide))
  have Z1150 := (m.upC 22 0 [23, 20, 30] (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1152 := (m.upC 22 0 [23, 20, 54] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1182 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1233 := (m.upC 23 1 [22, 19, 7] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1239 := (m.upC 23 1 [21, 19, 7] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1312 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1313 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1314 := (m.upC 25 0 [24, 29, 57] (by decide))
  have Z1315 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1317 := (m.upC 25 0 [24, 9, 57] (by decide))
  have Z1324 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1325 := (m.upC 25 0 [29, 17, 57] (by decide))
  have Z1326 := (m.upC 25 0 [29, 9, 57] (by decide))
  have Z1327 := (m.upC 25 0 [17, 9, 57] (by decide))
  have Z1328 := (m.lowC 25 0 [24, 27, 29, 17, 9] (by decide))
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1506 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1507 := (m.upC 28 1 [30, 20, 60] (by decide))
  have Z1509 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1510 := (m.upC 28 1 [24, 20, 60] (by decide))
  have Z1513 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1515 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1516 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1518 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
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
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1596 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1652 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1653 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1662 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2179 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
  have Z2228 := (m.upC 42 1 [43, 34] (by decide))
  have Z2229 := (m.upC 42 1 [43, 58] (by decide))
  have Z2230 := (m.upC 42 1 [43, 10] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2297 := (m.upC 44 0 [45, 46] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2310 := (m.upC 44 0 [36, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2338 := (m.upC 45 0 [44, 37, 13] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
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
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2990 := (m.upC 57 1 [61, 49, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3141 := (m.upC 60 1 [61, 44, 28] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3147 := (m.upC 60 1 [62, 44, 28] (by decide))
  have Z3150 := (m.upC 60 1 [56, 44, 28] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3282 := (m.upC 63 0 [59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3394 := (m.bitC 7 2 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3451 := (m.bitC 13 0 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3527 := (m.bitC 21 0 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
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
  have Z3677 := (m.bitC 37 4 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3774 := (m.bitC 48 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3974 := (m.poolC true [7, 11] [16] 1 0 (by decide))
  have Z3975 := (m.poolC true [7, 11] [32] 0 0 (by decide))
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4047 := (m.poolC true [7, 62] [32] 0 0 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4138 := (m.poolC true [13, 25] [16] 1 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4164 := (m.poolC true [13, 38] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4288 := (m.poolC true [19, 38] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4370 := (m.poolC true [22, 25] [16] 1 0 (by decide))
  have Z4379 := (m.poolC true [22, 28] [32] 0 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4426 := (m.poolC true [25, 28] [16] 1 0 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4462 := (m.poolC true [25, 61] [16] 1 0 (by decide))
  have Z4466 := (m.poolC true [25, 62] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4648 := (m.poolC true [37, 62] [32] 0 1 (by decide))
  have Z4652 := (m.poolC true [38, 41] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4744 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4755 := (m.poolC true [7, 13, 25] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4762 := (m.poolC true [7, 13, 41] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4786 := (m.poolC true [7, 19, 25] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4888 := (m.poolC true [7, 38, 62] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4908 := (m.poolC true [11, 13, 25] [] 0 0 (by decide))
  have Z4909 := (m.poolC true [11, 13, 26] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4945 := (m.poolC true [11, 19, 38] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4991 := (m.poolC true [11, 26, 28] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4994 := (m.poolC true [11, 26, 37] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5004 := (m.poolC true [11, 28, 37] [] 0 0 (by decide))
  have Z5005 := (m.poolC true [11, 28, 38] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5030 := (m.poolC true [11, 37, 41] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5036 := (m.poolC true [11, 38, 41] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5060 := (m.poolC true [13, 14, 25] [] 0 0 (by decide))
  have Z5061 := (m.poolC true [13, 14, 26] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5073 := (m.poolC true [13, 19, 21] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5090 := (m.poolC true [13, 21, 26] [] 0 0 (by decide))
  have Z5091 := (m.poolC true [13, 21, 28] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5100 := (m.poolC true [13, 21, 61] [] 0 0 (by decide))
  have Z5101 := (m.poolC true [13, 21, 62] [] 0 0 (by decide))
  have Z5102 := (m.poolC true [13, 22, 25] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 37] [] 0 0 (by decide))
  have Z5109 := (m.poolC true [13, 22, 41] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5115 := (m.poolC true [13, 25, 26] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5120 := (m.poolC true [13, 25, 38] [] 0 0 (by decide))
  have Z5121 := (m.poolC true [13, 25, 41] [] 0 0 (by decide))
  have Z5125 := (m.poolC true [13, 25, 61] [] 0 0 (by decide))
  have Z5126 := (m.poolC true [13, 25, 62] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5130 := (m.poolC true [13, 26, 37] [] 0 0 (by decide))
  have Z5131 := (m.poolC true [13, 26, 38] [] 0 0 (by decide))
  have Z5132 := (m.poolC true [13, 26, 41] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5141 := (m.poolC true [13, 28, 38] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5172 := (m.poolC true [13, 38, 41] [] 0 0 (by decide))
  have Z5176 := (m.poolC true [13, 38, 61] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5182 := (m.poolC true [13, 41, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5193 := (m.poolC true [14, 19, 21] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5260 := (m.poolC true [14, 28, 37] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5285 := (m.poolC true [14, 37, 38] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5292 := (m.poolC true [14, 38, 41] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5396 := (m.poolC true [19, 37, 62] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5446 := (m.poolC true [21, 26, 37] [] 0 0 (by decide))
  have Z5452 := (m.poolC true [21, 26, 61] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5481 := (m.poolC true [21, 37, 38] [] 0 0 (by decide))
  have Z5486 := (m.poolC true [21, 37, 61] [] 0 0 (by decide))
  have Z5493 := (m.poolC true [21, 38, 62] [] 0 0 (by decide))
  have Z5497 := (m.poolC true [21, 41, 61] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5592 := (m.poolC true [25, 26, 41] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5631 := (m.poolC true [25, 37, 62] [] 0 0 (by decide))
  have Z5632 := (m.poolC true [25, 38, 41] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5637 := (m.poolC true [25, 38, 62] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5837 := (m.poolC true [37, 61, 62] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z6009 := (m.poolC false [3, 51] [40] 0 0 (by decide))
  have Z6149 := (m.poolC false [6, 51] [40] 0 0 (by decide))
  have Z6185 := (m.poolC false [9, 23] [40] 0 0 (by decide))
  have Z6429 := (m.poolC false [20, 51] [40] 0 0 (by decide))
  have Z6677 := (m.poolC false [51, 54] [40] 0 0 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6759 := (m.poolC false [3, 9, 51] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6864 := (m.poolC false [3, 33, 51] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7163 := (m.poolC false [6, 51, 53] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7273 := (m.poolC false [9, 33, 51] [] 0 0 (by decide))
  have Z7276 := (m.poolC false [9, 33, 57] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7792 := (m.poolC false [29, 53, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  intro h16 h36 h56 h60 h64 h78 h92 h110 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := posOk (f:=f) (i:=60) ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mpr h60)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u100 := (R u36 Z1837 36)
  have u43 := Z2208
  have u107 := Z2209
  have u44 := (R u60 (R u43 (R u36 Z2250 36) 43) 60)
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u48 := (R u112 Z2435 112)
  have u49 := Z2488
  have u113 := Z2489
  have u52 := (R u60 (R u56 (R u36 Z2645 36) 56) 60)
  have u128 := (R u64 Z3264 64)
  have u63 := (R u64 (R u60 (R u56 Z3269 56) 60) 64)
  have u62 := (R u64 (R u60 (R u56 Z3275 56) 60) 64)
  have u32 := (R u64 (R u60 (R u56 Z3282 56) 60) 64)
  have u108 := (R (R u112 (R (R (R Z2484 u80 80) u110 110) u111 111) 112) u128 128)
  have u104 := (R (R u112 (R (R (R Z2485 u80 80) u110 110) u111 111) 112) u128 128)
  have u40 := (R u104 Z2049 104)
  have u105 := (R u108 (R u107 Z2226 107) 108)
  have u99 := (R u108 (R u107 Z2228 107) 108)
  have u123 := (R u108 (R u107 Z2229 107) 108)
  have u75 := (R u108 (R u107 Z2230 107) 108)
  have u106 := (R u112 (R u108 (R u107 Z2269 107) 108) 112)
  have u76 := (R u112 (R u108 (R u107 Z2275 107) 108) 112)
  have good : Claims4 f s15607 := ⟨⟨⟨⟨⟨⟨(R u1 Z18 1),(R Z5262 u106 106),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z1122,Z7489,Z1122,Z1122⟩,(R u49 Z2490 49),(R Z4276 u32 32)⟩,⟨⟨Z247,(R Z5631 u63 63),Z247,Z247⟩,⟨(R Z1249 u120 120),(R Z7823 u52 52),(R Z1249 u120 120),(R Z1249 u120 120)⟩,Z2787,(R Z4798 u63 63)⟩,⟨⟨Z480,(R Z6824 u52 52),Z480,Z480⟩,Z1510,Z3351,(R Z4966 u76 76)⟩,⟨⟨Z960,Z7041,Z960,Z960⟩,(R (R Z1779 u100 100) u106 106),Z3677,(R Z5107 u78 78)⟩⟩,⟨⟨⟨(R u1 Z37 1),Z5327,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1148,(R Z7583 u52 52),Z1148,Z1148⟩,(R u113 Z2521 113),(R (R Z4568 u32 32) u106 106)⟩,⟨⟨Z300,(R Z5710 u32 32),Z300,Z300⟩,Z1314,Z2893,(R Z4849 u32 32)⟩,⟨⟨(R u45 Z634 45),(R Z6896 u52 52),(R u45 Z634 45),(R u45 Z634 45)⟩,Z1552,Z3451,(R (R Z5000 u62 62) u76 76)⟩,⟨⟨Z1022,Z7198,Z1022,Z1022⟩,Z1962,Z3756,(R (R Z5132 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z71 65),Z5456,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1177,Z7634,Z1177,Z1177⟩,(R u49 Z2588 49),(R Z4740 u76 76)⟩,⟨⟨Z351,(R (R Z5837 u62 62) u63 63),Z351,Z351⟩,(R u92 Z1347 92),(R u60 (R (R (R Z3076 u28 28) u44 44) u52 52) 60),(R (R Z4908 u76 76) u78 78)⟩,⟨⟨(R (R (R Z772 u75 75) u80 80) u111 111),Z6943,(R (R (R Z772 u75 75) u80 80) u111 111),(R (R (R Z772 u75 75) u80 80) u111 111)⟩,Z1599,Z3521,(R (R Z5036 u76 76) u106 106)⟩,⟨⟨Z1068,Z7258,Z1068,Z1068⟩,(R Z2021 u40 40),Z3868,(R (R Z5171 u63 63) u78 78)⟩⟩,⟨⟨⟨Z173,(R Z5544 u32 32),Z173,Z173⟩,⟨(R u56 Z1205 56),Z7701,(R u56 Z1205 56),(R u56 Z1205 56)⟩,(R u113 Z2719 113),(R (R Z4766 u62 62) u78 78)⟩,⟨⟨(R u104 Z389 104),Z6751,(R u104 Z389 104),(R u104 Z389 104)⟩,(R (R u92 (R Z1463 u76 76) 92) u124 124),(R (R Z3210 u110 110) u128 128),(R (R Z4936 u63 63) u76 76)⟩,⟨⟨(R u113 (R u65 Z875 65) 113),Z6983,(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,Z1616,Z3589,(R Z5080 u78 78)⟩,⟨⟨Z1101,Z7425,Z1101,Z1101⟩,(R (R u43 Z2225 43) u44 44),(R (R Z4082 u32 32) u76 76),(R Z5234 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z5271 u32 32) u106 106),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z1128,(R Z7507 u52 52),Z1128,Z1128⟩,(R u113 Z2508 113),Z4379⟩,⟨⟨Z267,(R (R Z5642 u63 63) u106 106),Z267,Z267⟩,(R Z1253 u120 120),Z2830,Z4805⟩,⟨⟨(R (R Z506 u76 76) u78 78),Z6849,(R (R Z506 u76 76) u78 78),(R (R Z506 u76 76) u78 78)⟩,Z1516,Z3380,(R (R Z4978 u63 63) u76 76)⟩,⟨⟨Z985,Z7098,Z985,Z985⟩,(R u43 (R u36 Z1789 36) 43),Z3684,(R Z5115 u78 78)⟩⟩,⟨⟨⟨(R u1 Z42 1),(R Z5375 u32 32),(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1152,Z7598,Z1152,Z1152⟩,(R u49 Z2532 49),(R Z4648 u63 63)⟩,⟨⟨Z320,(R (R Z5742 u63 63) u106 106),Z320,Z320⟩,Z1324,Z2946,(R Z4861 u32 32)⟩,⟨⟨(R u109 Z663 109),Z6908,(R u109 Z663 109),(R u109 Z663 109)⟩,Z1560,Z3465,(R Z5005 u76 76)⟩,⟨⟨Z1027,Z7215,Z1027,Z1027⟩,(R Z1967 u40 40),Z3828,(R Z5140 u78 78)⟩⟩,⟨⟨⟨(R u1 Z91 1),Z5481,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨Z1181,Z7656,Z1181,Z1181⟩,(R (R Z2626 u99 99) u123 123),(R (R Z4745 u76 76) u106 106)⟩,⟨⟨Z356,(R Z6009 u52 52),Z356,Z356⟩,Z1360,(R u109 Z3139 109),(R (R Z4913 u76 76) u78 78)⟩,⟨⟨(R (R Z776 u75 75) u111 111),Z6962,(R (R Z776 u75 75) u111 111),(R (R Z776 u75 75) u111 111)⟩,Z1603,Z3533,(R (R (R Z5046 u63 63) u76 76) u106 106)⟩,⟨⟨Z1083,(R Z7273 u52 52),Z1083,Z1083⟩,(R u112 (R u104 Z2084 104) 112),(R Z3975 u76 76),(R (R (R Z5181 u62 62) u78 78) u106 106)⟩⟩,⟨⟨⟨(R Z190 u100 100),(R Z5565 u63 63),(R Z190 u100 100),(R Z190 u100 100)⟩,⟨(R u56 Z1214 56),(R Z7771 u52 52),(R u56 Z1214 56),(R u56 Z1214 56)⟩,Z2734,Z4773⟩,⟨⟨(R u104 Z398 104),Z6781,(R u104 Z398 104),(R u104 Z398 104)⟩,Z1467,(R (R (R Z3262 u111 111) u123 123) u128 128),(R Z4941 u76 76)⟩,⟨⟨Z906,Z7005,Z906,Z906⟩,Z1624,Z3613,(R Z5089 u78 78)⟩,⟨⟨Z1105,Z7432,Z1105,Z1105⟩,(R u45 Z2309 45),(R (R Z4120 u63 63) u76 76),Z5239⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),(R Z5290 u62 62),(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z1136,(R Z7558 u52 52),Z1136,Z1136⟩,(R u113 Z2512 113),(R Z4462 u62 62)⟩,⟨⟨Z285,(R Z5665 u32 32),Z285,Z285⟩,Z1286,(R Z2835 u120 120),Z4813⟩,⟨⟨(R (R (R Z511 u76 76) u78 78) u106 106),Z6854,(R (R (R Z511 u76 76) u78 78) u106 106),(R (R (R Z511 u76 76) u78 78) u106 106)⟩,Z1525,Z3412,(R Z4984 u76 76)⟩,⟨⟨Z990,(R Z7140 u52 52),Z990,Z990⟩,(R (R (R (R u36 Z1862 36) u40 40) u44 44) u52 52),Z3712,(R Z5120 u78 78)⟩⟩,⟨⟨⟨(R u65 Z62 65),(R Z5396 u63 63),(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z1160,Z7603,Z1160,Z1160⟩,(R u113 Z2552 113),(R (R Z4732 u62 62) u63 63)⟩,⟨⟨Z331,(R (R Z5767 u32 32) u63 63),Z331,Z331⟩,(R Z1328 u28 28),Z2990,(R Z4881 u62 62)⟩,⟨⟨(R u16 Z682 16),Z6915,(R u16 Z682 16),(R u16 Z682 16)⟩,(R Z1570 u78 78),Z3491,(R (R Z5013 u32 32) u76 76)⟩,⟨⟨Z1031,Z7223,Z1031,Z1031⟩,(R u104 Z1981 104),Z3858,(R (R Z5147 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u65 Z126 65),(R (R Z5498 u63 63) u106 106),(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1186,(R Z7668 u52 52),Z1186,Z1186⟩,(R (R Z2678 u100 100) u124 124),(R Z4752 u78 78)⟩,⟨⟨(R u16 Z364 16),(R Z6677 u52 52),(R u16 Z364 16),(R u16 Z364 16)⟩,(R u92 Z1388 92),(R u109 Z3147 109),(R (R (R Z4920 u63 63) u76 76) u78 78)⟩,⟨⟨(R u16 Z788 16),Z6967,(R u16 Z788 16),(R u16 Z788 16)⟩,Z1607,Z3563,(R Z5061 u78 78)⟩,⟨⟨Z1093,Z7402,Z1093,Z1093⟩,Z2175,Z3983,Z5200⟩⟩,⟨⟨⟨(R u1 Z195 1),(R Z5592 u106 106),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1229,Z7778,Z1229,Z1229⟩,Z2777,(R Z4782 u62 62)⟩,⟨⟨(R u65 Z437 65),Z6790,(R u65 Z437 65),(R u65 Z437 65)⟩,Z1487,Z3322,(R (R Z4950 u62 62) u76 76)⟩,⟨⟨Z930,(R Z7011 u52 52),Z930,Z930⟩,(R u92 Z1662 92),Z3652,(R Z5094 u78 78)⟩,⟨⟨Z1109,(R Z7456 u52 52),Z1109,Z1109⟩,(R u109 Z2326 109),(R Z4164 u78 78),(R Z5246 u63 63)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z5302 u63 63) u106 106),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z1143,Z7574,Z1143,Z1143⟩,(R u113 Z2516 113),(R Z4550 u63 63)⟩,⟨⟨Z296,(R Z5686 u63 63),Z296,Z296⟩,Z1306,(R u64 (R u56 Z2842 56) 64),(R Z4836 u62 62)⟩,⟨⟨(R u16 Z576 16),Z6886,(R u16 Z576 16),(R u16 Z576 16)⟩,Z1546,Z3433,(R Z4991 u76 76)⟩,⟨⟨(R (R Z1014 u28 28) u52 52),Z7189,(R (R Z1014 u28 28) u52 52),(R (R Z1014 u28 28) u52 52)⟩,(R u109 Z1925 109),Z3718,(R Z5127 u78 78)⟩⟩,⟨⟨⟨(R u65 Z66 65),(R Z5441 u62 62),(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z1167,Z7610,Z1167,Z1167⟩,(R u113 Z2556 113),(R Z4736 u76 76)⟩,⟨⟨Z346,(R (R (R Z5777 u32 32) u62 62) u106 106),Z346,Z346⟩,(R u92 Z1337 92),(R (R Z2996 u106 106) u124 124),(R (R Z4903 u62 62) u63 63)⟩,⟨⟨Z724,Z6937,Z724,Z724⟩,Z1584,Z3500,(R (R (R Z5020 u32 32) u63 63) u76 76)⟩,⟨⟨(R u92 Z1035 92),Z7234,(R u92 Z1035 92),(R u92 Z1035 92)⟩,Z1996,Z3862,(R (R (R Z5155 u32 32) u62 62) u78 78)⟩⟩,⟨⟨⟨(R u36 Z159 36),(R Z5515 u106 106),(R u36 Z159 36),(R u36 Z159 36)⟩,⟨Z1197,(R Z7680 u52 52),Z1197,Z1197⟩,(R u113 Z2708 113),(R Z4757 u78 78)⟩,⟨⟨Z380,Z6724,Z380,Z380⟩,(R u92 Z1444 92),(R (R Z3205 u110 110) u128 128),(R (R Z4927 u32 32) u76 76)⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z6975,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,Z1612,Z3574,(R (R Z5067 u78 78) u106 106)⟩,⟨⟨Z1097,Z7414,Z1097,Z1097⟩,(R Z2179 u44 44),(R Z4044 u62 62),(R Z5220 u62 62)⟩⟩,⟨⟨⟨(R u65 Z226 65),(R Z5610 u32 32),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1238,Z7791,Z1238,Z1238⟩,(R Z2782 u120 120),Z4788⟩,⟨⟨Z471,(R Z6813 u52 52),Z471,Z471⟩,Z1503,Z3328,(R Z4958 u76 76)⟩,⟨⟨Z934,(R Z7027 u52 52),Z934,Z934⟩,(R u113 (R u65 Z1723 65) 113),Z3671,(R (R Z5101 u63 63) u78 78)⟩,⟨⟨Z1113,Z7464,Z1113,Z1113⟩,(R u45 Z2336 45),(R Z4216 u32 32),(R Z5256 u62 62)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),(R Z5266 u62 62),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z1124,Z7492,Z1124,Z1124⟩,(R u49 Z2505 49),Z4288⟩,⟨⟨Z261,(R Z5632 u106 106),Z261,Z261⟩,⟨(R Z1250 u120 120),(R Z7844 u52 52),(R Z1250 u120 120),(R Z1250 u120 120)⟩,(R u56 Z2797 56),Z4801⟩,⟨⟨Z481,Z6825,Z481,Z481⟩,Z1513,Z3372,(R (R Z4969 u32 32) u76 76)⟩,⟨⟨Z962,Z7073,Z962,Z962⟩,(R Z1780 u100 100),Z3680,(R (R Z5109 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u1 Z38 1),(R Z5330 u32 32),(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1149,Z7584,Z1149,Z1149⟩,(R u49 Z2529 49),(R (R Z4584 u32 32) u62 62)⟩,⟨⟨Z308,(R (R Z5715 u32 32) u62 62),Z308,Z308⟩,Z1315,(R u49 Z2902 49),Z4851⟩,⟨⟨(R u109 Z657 109),Z6897,(R u109 Z657 109),(R u109 Z657 109)⟩,Z1554,Z3454,(R (R Z5001 u63 63) u76 76)⟩,⟨⟨(R u92 Z1023 92),Z7200,(R u92 Z1023 92),(R u92 Z1023 92)⟩,(R Z1964 u40 40),Z3763,(R (R Z5136 u62 62) u78 78)⟩⟩,⟨⟨⟨Z87,(R Z5465 u32 32),Z87,Z87⟩,⟨Z1178,Z7652,Z1178,Z1178⟩,(R u113 Z2602 113),(R (R Z4741 u32 32) u76 76)⟩,⟨⟨Z353,(R (R Z5842 u63 63) u106 106),Z353,Z353⟩,(R u92 Z1348 92),Z3105,(R (R Z4909 u76 76) u78 78)⟩,⟨⟨(R (R (R Z773 u75 75) u80 80) u111 111),Z6950,(R (R (R Z773 u75 75) u80 80) u111 111),(R (R (R Z773 u75 75) u80 80) u111 111)⟩,Z1600,Z3522,(R (R Z5040 u62 62) u76 76)⟩,⟨⟨Z1070,(R Z7260 u52 52),Z1070,Z1070⟩,(R u104 Z2032 104),Z3875,(R (R Z5172 u78 78) u106 106)⟩⟩,⟨⟨⟨Z179,(R (R Z5545 u32 32) u106 106),Z179,Z179⟩,⟨(R u56 Z1208 56),Z7703,(R u56 Z1208 56),(R u56 Z1208 56)⟩,(R u113 Z2720 113),(R (R Z4767 u63 63) u78 78)⟩,⟨⟨Z391,Z6755,Z391,Z391⟩,(R (R u92 (R Z1464 u76 76) 92) u124 124),(R (R (R Z3258 u111 111) u123 123) u128 128),(R Z4937 u76 76)⟩,⟨⟨(R u113 (R u65 Z876 65) 113),Z7001,(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,Z1617,Z3591,(R Z5081 u78 78)⟩,⟨⟨Z1102,Z7426,Z1102,Z1102⟩,(R u45 Z2297 45),(R (R Z4084 u32 32) u76 76),Z5235⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R (R Z5275 u32 32) u62 62),(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z1131,(R Z7534 u52 52),Z1131,Z1131⟩,(R u113 Z2509 113),(R Z4384 u32 32)⟩,⟨⟨Z268,(R (R Z5652 u62 62) u63 63),Z268,Z268⟩,Z1255,Z2831,Z4806⟩,⟨⟨(R (R (R Z507 u76 76) u78 78) u106 106),(R Z6851 u52 52),(R (R (R Z507 u76 76) u78 78) u106 106),(R (R (R Z507 u76 76) u78 78) u106 106)⟩,Z1518,Z3382,(R Z4979 u76 76)⟩,⟨⟨Z986,(R Z7102 u52 52),Z986,Z986⟩,(R u36 Z1841 36),Z3707,(R Z5116 u78 78)⟩⟩,⟨⟨⟨(R u1 Z43 1),(R (R Z5376 u32 32) u106 106),(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z1154,(R Z7600 u52 52),Z1154,Z1154⟩,(R u113 Z2549 113),(R Z4652 u106 106)⟩,⟨⟨Z321,(R (R Z5752 u62 62) u63 63),Z321,Z321⟩,Z1325,(R u60 Z2962 60),(R (R Z4862 u32 32) u106 106)⟩,⟨⟨(R u109 Z664 109),Z6910,(R u109 Z664 109),(R u109 Z664 109)⟩,Z1563,Z3473,(R (R Z5006 u76 76) u106 106)⟩,⟨⟨Z1028,Z7216,Z1028,Z1028⟩,(R Z1969 u40 40),Z3830,(R Z5141 u78 78)⟩⟩,⟨⟨⟨(R u1 Z100 1),(R Z5486 u62 62),(R u1 Z100 1),(R u1 Z100 1)⟩,⟨Z1182,Z7657,Z1182,Z1182⟩,(R (R (R Z2675 u100 100) u120 120) u124 124),(R (R Z4749 u62 62) u76 76)⟩,⟨⟨(R u16 Z358 16),(R Z6149 u52 52),(R u16 Z358 16),(R u16 Z358 16)⟩,Z1371,(R u109 Z3141 109),(R (R Z4914 u76 76) u78 78)⟩,⟨⟨(R u16 Z778 16),Z6963,(R u16 Z778 16),(R u16 Z778 16)⟩,Z1604,Z3547,(R (R (R Z5056 u62 62) u63 63) u76 76)⟩,⟨⟨Z1089,Z7276,Z1089,Z1089⟩,(R u112 (R u104 Z2090 104) 112),(R Z3976 u76 76),(R (R (R Z5182 u63 63) u78 78) u106 106)⟩⟩,⟨⟨⟨(R (R Z191 u76 76) u100 100),(R Z5571 u63 63),(R (R Z191 u76 76) u100 100),(R (R Z191 u76 76) u100 100)⟩,⟨(R u56 Z1217 56),Z7772,(R u56 Z1217 56),(R u56 Z1217 56)⟩,(R u56 Z2750 56),(R Z4774 u32 32)⟩,⟨⟨(R Z400 u80 80),Z6784,(R Z400 u80 80),(R Z400 u80 80)⟩,Z1468,(R (R Z3263 u111 111) u123 123),(R Z4944 u76 76)⟩,⟨⟨Z907,Z7006,Z907,Z907⟩,(R u92 Z1652 92),Z3620,(R Z5090 u78 78)⟩,⟨⟨Z1106,Z7435,Z1106,Z1106⟩,(R u45 Z2310 45),(R Z4138 u78 78),Z5240⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),(R Z5291 u63 63),(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z1137,Z7569,Z1137,Z1137⟩,(R u113 Z2513 113),(R Z4466 u63 63)⟩,⟨⟨Z289,(R (R Z5666 u32 32) u106 106),Z289,Z289⟩,Z1293,(R Z2836 u120 120),(R Z4816 u32 32)⟩,⟨⟨(R u43 Z519 43),(R Z6858 u52 52),(R u43 Z519 43),(R u43 Z519 43)⟩,Z1527,Z3417,(R (R Z4985 u76 76) u106 106)⟩,⟨⟨Z992,Z7141,Z992,Z992⟩,(R (R (R (R u36 Z1863 36) u40 40) u44 44) u52 52),Z3713,(R (R Z5121 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z63 65),(R Z5402 u63 63),(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1161,Z7605,Z1161,Z1161⟩,(R u113 Z2553 113),(R (R Z4733 u76 76) u78 78)⟩,⟨⟨Z334,(R (R Z5768 u32 32) u106 106),Z334,Z334⟩,(R Z1330 u28 28),(R (R Z2993 u106 106) u124 124),(R Z4882 u63 63)⟩,⟨⟨(R u16 Z683 16),Z6933,(R u16 Z683 16),(R u16 Z683 16)⟩,(R Z1571 u78 78),Z3493,(R (R Z5014 u32 32) u76 76)⟩,⟨⟨(R u92 Z1032 92),Z7225,(R u92 Z1032 92),(R u92 Z1032 92)⟩,(R u104 Z1982 104),Z3859,(R (R Z5149 u32 32) u78 78)⟩⟩,⟨⟨⟨(R (R Z139 u75 75) u99 99),(R (R Z5508 u62 62) u63 63),(R (R Z139 u75 75) u99 99),(R (R Z139 u75 75) u99 99)⟩,⟨Z1187,Z7669,Z1187,Z1187⟩,(R (R (R Z2679 u100 100) u120 120) u124 124),(R Z4754 u78 78)⟩,⟨⟨(R u16 Z367 16),Z6713,(R u16 Z367 16),(R u16 Z367 16)⟩,(R u92 Z1391 92),(R u109 Z3150 109),(R Z4921 u76 76)⟩,⟨⟨(R (R (R u16 Z803 16) u32 32) u48 48),Z6968,(R (R (R u16 Z803 16) u32 32) u48 48),(R (R (R u16 Z803 16) u32 32) u48 48)⟩,Z1608,Z3569,(R (R Z5063 u32 32) u78 78)⟩,⟨⟨Z1094,(R Z7406 u52 52),Z1094,Z1094⟩,(R Z2176 u44 44),(R Z4010 u32 32),Z5201⟩⟩,⟨⟨⟨(R u1 Z200 1),(R Z5597 u63 63),(R u1 Z200 1),(R u1 Z200 1)⟩,⟨Z1232,(R Z7787 u52 52),Z1232,Z1232⟩,Z2778,(R Z4783 u63 63)⟩,⟨⟨(R u65 Z440 65),Z6797,(R u65 Z440 65),(R u65 Z440 65)⟩,Z1489,Z3324,(R (R Z4951 u63 63) u76 76)⟩,⟨⟨Z931,Z7012,Z931,Z931⟩,(R (R Z1675 u80 80) u128 128),Z3653,(R Z5095 u78 78)⟩,⟨⟨Z1110,Z7457,Z1110,Z1110⟩,(R u109 Z2327 109),(R (R Z4184 u62 62) u78 78),Z5247⟩⟩⟩,⟨⟨⟨⟨(R u65 Z34 65),(R (R Z5312 u62 62) u63 63),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1145,Z7576,Z1145,Z1145⟩,(R u113 Z2517 113),(R Z4552 u63 63)⟩,⟨⟨(R Z297 u78 78),(R (R Z5697 u63 63) u106 106),(R Z297 u78 78),(R Z297 u78 78)⟩,Z1307,(R u64 (R u56 Z2849 56) 64),(R Z4837 u63 63)⟩,⟨⟨(R (R Z589 u28 28) u44 44),Z6888,(R (R Z589 u28 28) u44 44),(R (R Z589 u28 28) u44 44)⟩,Z1547,Z3436,(R (R Z4992 u32 32) u76 76)⟩,⟨⟨Z1016,Z7190,Z1016,Z1016⟩,(R u109 Z1931 109),Z3719,(R (R Z5128 u32 32) u78 78)⟩⟩,⟨⟨⟨(R u65 Z67 65),(R Z5442 u63 63),(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1168,(R Z7623 u52 52),Z1168,Z1168⟩,(R u113 Z2557 113),(R Z4737 u76 76)⟩,⟨⟨Z348,(R (R (R Z5778 u32 32) u63 63) u106 106),Z348,Z348⟩,Z1341,(R Z2997 u106 106),(R (R Z4904 u76 76) u78 78)⟩,⟨⟨(R u16 Z732 16),Z6938,(R u16 Z732 16),(R u16 Z732 16)⟩,Z1586,Z3501,(R (R Z5030 u76 76) u106 106)⟩,⟨⟨Z1038,Z7239,Z1038,Z1038⟩,(R Z2017 u40 40),Z3863,(R (R (R Z5156 u32 32) u63 63) u78 78)⟩⟩,⟨⟨⟨(R u36 Z160 36),(R Z5532 u32 32),(R u36 Z160 36),(R u36 Z160 36)⟩,⟨Z1201,Z7683,Z1201,Z1201⟩,(R u113 Z2712 113),(R (R Z4758 u32 32) u78 78)⟩,⟨⟨Z382,Z6729,Z382,Z382⟩,(R u92 Z1450 92),(R (R Z3207 u110 110) u128 128),(R Z4929 u76 76)⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z6977 u52 52),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,Z1613,Z3575,(R (R Z5071 u62 62) u78 78)⟩,⟨⟨Z1098,(R Z7418 u52 52),Z1098,Z1098⟩,(R u43 Z2222 43),(R Z4047 u63 63),Z5222⟩⟩,⟨⟨⟨(R u65 Z232 65),(R (R Z5611 u32 32) u106 106),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1239,Z7792,Z1239,Z1239⟩,(R Z2783 u120 120),(R Z4789 u32 32)⟩,⟨⟨Z472,Z6814,Z472,Z472⟩,Z1506,Z3335,(R (R Z4960 u76 76) u106 106)⟩,⟨⟨Z936,(R Z7028 u52 52),Z936,Z936⟩,(R u36 Z1742 36),Z3672,(R Z5102 u78 78)⟩,⟨⟨Z1114,(R Z7479 u52 52),Z1114,Z1114⟩,(R u45 Z2338 45),(R Z4248 u62 62),(R Z5257 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z20 65),(R Z5269 u32 32),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z1125,(R Z7496 u52 52),Z1125,Z1125⟩,(R u113 Z2506 113),(R Z4364 u62 62)⟩,⟨⟨Z262,(R Z5636 u62 62),Z262,Z262⟩,⟨(R Z1251 u120 120),(R Z7846 u52 52),(R Z1251 u120 120),(R Z1251 u120 120)⟩,Z2827,Z4802⟩,⟨⟨Z484,Z6830,Z484,Z484⟩,Z1514,Z3375,(R (R Z4973 u76 76) u106 106)⟩,⟨⟨Z983,Z7078,Z983,Z983⟩,(R (R Z1781 u100 100) u106 106),Z3682,(R (R Z5113 u62 62) u78 78)⟩⟩,⟨⟨⟨(R u1 Z39 1),(R Z5351 u63 63),(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z1150,Z7586,Z1150,Z1150⟩,(R u49 Z2530 49),(R (R Z4588 u32 32) u63 63)⟩,⟨⟨Z309,(R Z5730 u62 62),Z309,Z309⟩,Z1316,(R u113 Z2928 113),(R Z4858 u63 63)⟩,⟨⟨(R u109 Z659 109),Z6904,(R u109 Z659 109),(R u109 Z659 109)⟩,Z1556,Z3458,(R (R Z5002 u32 32) u76 76)⟩,⟨⟨(R u92 Z1024 92),Z7203,(R u92 Z1024 92),(R u92 Z1024 92)⟩,(R Z1965 u40 40),Z3774,(R (R Z5137 u63 63) u78 78)⟩⟩,⟨⟨⟨Z88,(R Z5466 u32 32),Z88,Z88⟩,⟨Z1179,Z7653,Z1179,Z1179⟩,(R u113 Z2605 113),(R Z4743 u76 76)⟩,⟨⟨Z354,(R (R Z5852 u62 62) u63 63),Z354,Z354⟩,(R u92 Z1349 92),(R u109 Z3134 109),(R (R Z4910 u76 76) u78 78)⟩,⟨⟨(R (R Z774 u80 80) u111 111),Z6959,(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,Z1601,Z3524,(R (R Z5041 u63 63) u76 76)⟩,⟨⟨Z1072,Z7261,Z1072,Z1072⟩,(R (R Z2048 u99 99) u111 111),Z3881,(R (R Z5176 u62 62) u78 78)⟩⟩,⟨⟨⟨(R Z188 u76 76),(R (R Z5549 u32 32) u62 62),(R Z188 u76 76),(R Z188 u76 76)⟩,⟨(R u56 Z1211 56),Z7708,(R u56 Z1211 56),(R u56 Z1211 56)⟩,(R u113 Z2725 113),Z4768⟩,⟨⟨(R u104 Z392 104),(R Z6759 u52 52),(R u104 Z392 104),(R u104 Z392 104)⟩,(R (R u92 (R Z1465 u76 76) 92) u124 124),(R (R (R Z3260 u111 111) u123 123) u128 128),(R Z4938 u76 76)⟩,⟨⟨Z883,Z7002,Z883,Z883⟩,Z1618,Z3603,(R (R Z5086 u62 62) u78 78)⟩,⟨⟨Z1103,(R Z7429 u52 52),Z1103,Z1103⟩,(R u45 Z2299 45),(R Z4096 u76 76),Z5236⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z5285,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z1133,Z7535,Z1133,Z1133⟩,(R u113 Z2510 113),Z4426⟩,⟨⟨Z269,(R Z5653 u32 32),Z269,Z269⟩,Z1279,Z2833,(R Z4811 u62 62)⟩,⟨⟨(R (R (R Z508 u76 76) u78 78) u106 106),Z6852,(R (R (R Z508 u76 76) u78 78) u106 106),(R (R (R Z508 u76 76) u78 78) u106 106)⟩,Z1519,Z3388,(R Z4980 u76 76)⟩,⟨⟨Z988,Z7109,Z988,Z988⟩,(R (R (R (R u36 Z1858 36) u40 40) u44 44) u52 52),Z3708,(R (R Z5117 u32 32) u78 78)⟩⟩,⟨⟨⟨(R u1 Z44 1),(R (R Z5380 u32 32) u62 62),(R u1 Z44 1),(R u1 Z44 1)⟩,⟨Z1155,Z7601,Z1155,Z1155⟩,(R u113 Z2550 113),(R (R Z4688 u62 62) u106 106)⟩,⟨⟨Z323,(R (R Z5762 u32 32) u106 106),Z323,Z323⟩,Z1326,(R Z2971 u62 62),(R (R Z4866 u32 32) u62 62)⟩,⟨⟨(R Z665 u78 78),(R Z6912 u52 52),(R Z665 u78 78),(R Z665 u78 78)⟩,(R Z1566 u78 78),Z3488,(R (R Z5010 u62 62) u76 76)⟩,⟨⟨(R u92 Z1029 92),Z7218,(R u92 Z1029 92),(R u92 Z1029 92)⟩,(R u104 Z1972 104),Z3848,(R (R Z5142 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u65 Z115 65),(R Z5493 u63 63),(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1184,Z7658,Z1184,Z1184⟩,(R (R Z2676 u120 120) u124 124),(R (R Z4750 u63 63) u76 76)⟩,⟨⟨Z359,Z6185,Z359,Z359⟩,(R Z1383 u28 28),(R u109 Z3143 109),(R (R (R Z4915 u76 76) u78 78) u106 106)⟩,⟨⟨(R u16 Z779 16),Z6964,(R u16 Z779 16),(R u16 Z779 16)⟩,Z1605,Z3553,(R Z5057 u78 78)⟩,⟨⟨Z1090,(R Z7284 u52 52),Z1090,Z1090⟩,(R (R u104 (R Z2098 u100 100) 104) u120 120),(R Z3979 u78 78),(R (R (R Z5192 u62 62) u63 63) u78 78)⟩⟩,⟨⟨⟨(R (R Z192 u76 76) u100 100),(R (R Z5576 u63 63) u106 106),(R (R Z192 u76 76) u100 100),(R (R Z192 u76 76) u100 100)⟩,⟨(R u56 Z1220 56),Z7774,(R u56 Z1220 56),(R u56 Z1220 56)⟩,Z2768,Z4776⟩,⟨⟨Z406,(R Z6788 u52 52),Z406,Z406⟩,Z1471,Z3317,(R Z4945 u76 76)⟩,⟨⟨Z924,Z7007,Z924,Z924⟩,Z1653,Z3639,(R Z5091 u78 78)⟩,⟨⟨Z1107,Z7442,Z1107,Z1107⟩,(R u45 Z2312 45),(R (R Z4150 u32 32) u78 78),(R Z5241 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),(R Z5292 u106 106),(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z1140,Z7571,Z1140,Z1140⟩,(R u113 Z2514 113),(R Z4476 u32 32)⟩,⟨⟨(R Z294 u78 78),(R (R Z5671 u32 32) u63 63),(R Z294 u78 78),(R Z294 u78 78)⟩,Z1304,(R Z2837 u120 120),(R Z4825 u63 63)⟩,⟨⟨(R u43 Z522 43),(R Z6864 u52 52),(R u43 Z522 43),(R u43 Z522 43)⟩,Z1536,Z3418,(R (R Z4989 u62 62) u76 76)⟩,⟨⟨Z995,Z7142,Z995,Z995⟩,(R u45 Z1892 45),Z3715,(R (R Z5125 u62 62) u78 78)⟩⟩,⟨⟨⟨(R u65 Z64 65),(R (R Z5407 u63 63) u106 106),(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z1164,(R Z7607 u52 52),Z1164,Z1164⟩,(R u113 Z2554 113),(R Z4734 u76 76)⟩,⟨⟨Z340,(R (R Z5772 u32 32) u62 62),Z340,Z340⟩,(R Z1333 u28 28),(R Z2994 u124 124),(R Z4888 u63 63)⟩,⟨⟨(R u16 Z685 16),Z6934,(R u16 Z685 16),(R u16 Z685 16)⟩,Z1572,Z3495,(R (R (R Z5015 u32 32) u76 76) u106 106)⟩,⟨⟨(R u92 Z1033 92),Z7229,(R u92 Z1033 92),(R u92 Z1033 92)⟩,(R u104 Z1985 104),Z3860,(R (R Z5150 u32 32) u78 78)⟩⟩,⟨⟨⟨Z141,(R Z5511 u32 32),Z141,Z141⟩,⟨Z1189,(R Z7678 u52 52),Z1189,Z1189⟩,(R (R (R Z2680 u100 100) u120 120) u124 124),(R Z4755 u78 78)⟩,⟨⟨(R u16 Z370 16),Z6719,(R u16 Z370 16),(R u16 Z370 16)⟩,(R (R Z1412 u75 75) u123 123),Z3189,(R Z4924 u76 76)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z6969,(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,Z1610,Z3570,(R Z5065 u78 78)⟩,⟨⟨Z1095,Z7411,Z1095,Z1095⟩,(R Z2177 u44 44),(R Z4011 u32 32),(R Z5206 u62 62)⟩⟩,⟨⟨⟨(R u1 Z206 1),(R Z5607 u63 63),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1233,(R Z7788 u52 52),Z1233,Z1233⟩,Z2780,Z4785⟩,⟨⟨(R u65 Z449 65),(R Z6801 u52 52),(R u65 Z449 65),(R u65 Z449 65)⟩,Z1490,Z3325,(R Z4954 u76 76)⟩,⟨⟨Z932,Z7014,Z932,Z932⟩,(R u49 (R u1 Z1688 1) 49),Z3654,(R (R Z5096 u78 78) u106 106)⟩,⟨⟨Z1111,Z7458,Z1111,Z1111⟩,(R (R (R u109 (R Z2328 u105 105) 109) u110 110) u111 111),(R (R Z4188 u63 63) u78 78),(R Z5248 u32 32)⟩⟩⟩,⟨⟨⟨⟨Z35,(R Z5317 u32 32),Z35,Z35⟩,⟨Z1146,Z7579,Z1146,Z1146⟩,(R u113 Z2518 113),(R Z4560 u32 32)⟩,⟨⟨(R Z298 u78 78),(R (R Z5707 u62 62) u63 63),(R Z298 u78 78),(R Z298 u78 78)⟩,Z1312,(R u64 (R u56 Z2855 56) 64),(R Z4839 u32 32)⟩,⟨⟨(R u45 Z622 45),Z6889,(R u45 Z622 45),(R u45 Z622 45)⟩,Z1549,Z3437,(R Z4994 u76 76)⟩,⟨⟨(R u92 Z1017 92),Z7191,(R u92 Z1017 92),(R u92 Z1017 92)⟩,Z1939,Z3721,(R Z5130 u78 78)⟩⟩,⟨⟨⟨(R u65 Z68 65),Z5446,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z1175,(R Z7624 u52 52),Z1175,Z1175⟩,(R u113 Z2558 113),(R Z4738 u76 76)⟩,⟨⟨Z349,(R (R (R Z5788 u32 32) u62 62) u63 63),Z349,Z349⟩,(R u92 Z1344 92),(R (R Z2998 u106 106) u124 124),(R (R Z4905 u76 76) u78 78)⟩,⟨⟨Z750,(R Z6941 u52 52),Z750,Z750⟩,Z1589,Z3505,(R (R Z5034 u62 62) u76 76)⟩,⟨⟨Z1044,Z7246,Z1044,Z1044⟩,(R Z2018 u40 40),Z3864,(R (R Z5166 u78 78) u106 106)⟩⟩,⟨⟨⟨(R u36 Z161 36),(R Z5541 u63 63),(R u36 Z161 36),(R u36 Z161 36)⟩,⟨Z1202,Z7698,Z1202,Z1202⟩,(R u113 Z2713 113),(R Z4760 u78 78)⟩,⟨⟨(R u104 Z383 104),Z6736,(R u104 Z383 104),(R u104 Z383 104)⟩,(R (R u92 Z1461 92) u124 124),(R (R Z3208 u110 110) u128 128),(R (R Z4931 u76 76) u106 106)⟩,⟨⟨(R u113 (R u65 Z866 65) 113),Z6978,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,Z1614,Z3577,(R Z5073 u78 78)⟩,⟨⟨Z1099,Z7419,Z1099,Z1099⟩,(R u43 Z2223 43),(R Z4048 u63 63),(R Z5225 u32 32)⟩⟩,⟨⟨⟨(R u65 Z237 65),(R (R Z5615 u32 32) u62 62),(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1241,(R Z7808 u52 52),Z1241,Z1241⟩,(R Z2784 u120 120),(R Z4793 u106 106)⟩,⟨⟨Z475,Z6816,Z475,Z475⟩,Z1507,Z3337,(R (R Z4964 u62 62) u76 76)⟩,⟨⟨Z941,Z7031,Z941,Z941⟩,Z1756,Z3674,(R Z5103 u78 78)⟩,⟨⟨Z1115,Z7483,Z1115,Z1115⟩,(R u45 (R u43 Z2393 43) 45),(R Z4252 u63 63),(R Z5258 u32 32)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),(R Z5270 u32 32),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z1127,Z7503,Z1127,Z1127⟩,(R u113 Z2507 113),Z4370⟩,⟨⟨Z263,(R Z5637 u63 63),Z263,Z263⟩,(R Z1252 u120 120),Z2828,(R Z4803 u32 32)⟩,⟨⟨Z485,Z6848,Z485,Z485⟩,Z1515,Z3378,(R (R Z4977 u62 62) u76 76)⟩,⟨⟨Z984,Z7086,Z984,Z984⟩,(R Z1782 u106 106),Z3683,(R (R Z5114 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u1 Z40 1),(R Z5374 u32 32),(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1151,Z7597,Z1151,Z1151⟩,(R u49 Z2531 49),(R Z4644 u62 62)⟩,⟨⟨Z310,(R Z5731 u63 63),Z310,Z310⟩,Z1317,(R (R Z2942 u105 105) u123 123),(R Z4860 u32 32)⟩,⟨⟨(R u109 Z660 109),Z6905,(R u109 Z660 109),(R u109 Z660 109)⟩,Z1558,Z3464,(R Z5004 u76 76)⟩,⟨⟨(R u92 Z1026 92),(R Z7210 u52 52),(R u92 Z1026 92),(R u92 Z1026 92)⟩,(R Z1966 u40 40),Z3823,(R (R Z5138 u32 32) u78 78)⟩⟩,⟨⟨⟨(R u1 Z89 1),(R (R Z5467 u32 32) u106 106),(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1180,(R Z7655 u52 52),Z1180,Z1180⟩,(R u113 Z2614 113),(R Z4744 u76 76)⟩,⟨⟨(R u16 Z355 16),(R (R (R Z5862 u62 62) u63 63) u106 106),(R u16 Z355 16),(R u16 Z355 16)⟩,Z1358,(R u109 Z3137 109),(R (R (R Z4911 u32 32) u76 76) u78 78)⟩,⟨⟨(R (R (R Z775 u75 75) u80 80) u111 111),Z6960,(R (R (R Z775 u75 75) u80 80) u111 111),(R (R (R Z775 u75 75) u80 80) u111 111)⟩,Z1602,Z3527,(R (R (R Z5045 u62 62) u76 76) u106 106)⟩,⟨⟨Z1082,Z7263,Z1082,Z1082⟩,(R u112 (R u104 Z2077 104) 112),(R Z3974 u76 76),(R (R Z5177 u63 63) u78 78)⟩⟩,⟨⟨⟨(R (R Z189 u76 76) u100 100),(R (R Z5550 u32 32) u63 63),(R (R Z189 u76 76) u100 100),(R (R Z189 u76 76) u100 100)⟩,⟨Z1213,Z7769,Z1213,Z1213⟩,(R u113 Z2726 113),Z4772⟩,⟨⟨(R u104 Z395 104),Z6780,(R u104 Z395 104),(R u104 Z395 104)⟩,Z1466,(R (R Z3261 u111 111) u128 128),(R Z4939 u76 76)⟩,⟨⟨Z894,(R Z7004 u52 52),Z894,Z894⟩,Z1620,Z3606,(R (R Z5087 u63 63) u78 78)⟩,⟨⟨Z1104,Z7430,Z1104,Z1104⟩,(R u45 Z2300 45),(R (R Z4116 u62 62) u76 76),(R Z5237 u32 32)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),(R Z5286 u106 106),(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z1134,(R Z7557 u52 52),Z1134,Z1134⟩,(R u113 Z2511 113),(R Z4430 u32 32)⟩,⟨⟨Z270,(R Z5664 u32 32),Z270,Z270⟩,Z1281,(R Z2834 u120 120),(R Z4812 u63 63)⟩,⟨⟨(R (R Z510 u78 78) u106 106),Z6853,(R (R Z510 u78 78) u106 106),(R (R Z510 u78 78) u106 106)⟩,Z1524,Z3394,(R (R Z4981 u32 32) u76 76)⟩,⟨⟨Z989,(R Z7113 u52 52),Z989,Z989⟩,(R (R (R u36 Z1859 36) u40 40) u44 44),Z3710,(R Z5119 u78 78)⟩⟩,⟨⟨⟨(R u1 Z45 1),(R (R Z5381 u32 32) u63 63),(R u1 Z45 1),(R u1 Z45 1)⟩,⟨Z1158,Z7602,Z1158,Z1158⟩,(R u113 Z2551 113),(R (R Z4692 u63 63) u106 106)⟩,⟨⟨Z328,(R (R Z5766 u32 32) u62 62),Z328,Z328⟩,Z1327,Z2979,(R (R Z4867 u32 32) u63 63)⟩,⟨⟨Z676,Z6913,Z676,Z676⟩,(R Z1568 u78 78),Z3489,(R (R Z5011 u63 63) u76 76)⟩,⟨⟨(R u92 Z1030 92),Z7219,(R u92 Z1030 92),(R u92 Z1030 92)⟩,(R u104 Z1973 104),Z3854,(R (R Z5146 u62 62) u78 78)⟩⟩,⟨⟨⟨(R u65 Z117 65),(R (R Z5497 u62 62) u106 106),(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1185,Z7663,Z1185,Z1185⟩,(R (R Z2677 u100 100) u120 120),(R Z4751 u78 78)⟩,⟨⟨(R u16 Z361 16),(R Z6429 u52 52),(R u16 Z361 16),(R u16 Z361 16)⟩,(R Z1385 u28 28),(R u109 Z3145 109),(R (R (R Z4919 u62 62) u76 76) u78 78)⟩,⟨⟨(R u16 Z782 16),(R Z6966 u52 52),(R u16 Z782 16),(R u16 Z782 16)⟩,Z1606,Z3559,(R Z5060 u78 78)⟩,⟨⟨Z1091,(R Z7285 u52 52),Z1091,Z1091⟩,(R u45 (R u43 Z2103 43) 45),(R Z3980 u78 78),Z5193⟩⟩,⟨⟨⟨(R (R Z193 u76 76) u100 100),(R (R Z5586 u62 62) u63 63),(R (R Z193 u76 76) u100 100),(R (R Z193 u76 76) u100 100)⟩,⟨(R Z1222 u32 32),(R Z7777 u52 52),(R Z1222 u32 32),(R Z1222 u32 32)⟩,Z2769,(R Z4778 u106 106)⟩,⟨⟨(R u1 Z414 1),Z6789,(R u1 Z414 1),(R u1 Z414 1)⟩,Z1477,Z3321,(R (R Z4946 u76 76) u106 106)⟩,⟨⟨Z926,Z7009,Z926,Z926⟩,(R u92 Z1656 92),Z3641,(R (R Z5092 u32 32) u78 78)⟩,⟨⟨Z1108,Z7453,Z1108,Z1108⟩,(R u109 Z2325 109),(R (R Z4152 u32 32) u78 78),(R Z5245 u62 62)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z5301 u62 62) u106 106),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1142,(R Z7573 u52 52),Z1142,Z1142⟩,(R u113 Z2515 113),(R Z4516 u32 32)⟩,⟨⟨(R Z295 u78 78),(R Z5685 u62 62),(R Z295 u78 78),(R Z295 u78 78)⟩,Z1305,(R Z2838 u120 120),(R Z4828 u32 32)⟩,⟨⟨(R u43 Z531 43),(R Z6874 u52 52),(R u43 Z531 43),(R u43 Z531 43)⟩,(R (R Z1541 u32 32) u62 62),Z3420,(R (R Z4990 u63 63) u76 76)⟩,⟨⟨Z1001,(R Z7163 u52 52),Z1001,Z1001⟩,(R u109 Z1924 109),Z3716,(R (R Z5126 u63 63) u78 78)⟩⟩,⟨⟨⟨(R u65 Z65 65),(R (R Z5417 u62 62) u63 63),(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z1166,Z7608,Z1166,Z1166⟩,(R u113 Z2555 113),(R Z4735 u76 76)⟩,⟨⟨Z343,(R (R Z5773 u32 32) u63 63),Z343,Z343⟩,(R u92 Z1335 92),(R (R Z2995 u106 106) u124 124),(R (R Z4893 u63 63) u106 106)⟩,⟨⟨Z696,Z6935,Z696,Z696⟩,Z1583,Z3498,(R (R (R Z5019 u32 32) u62 62) u76 76)⟩,⟨⟨Z1034,(R Z7233 u52 52),Z1034,Z1034⟩,(R Z1994 u110 110),Z3861,(R (R (R Z5151 u32 32) u78 78) u106 106)⟩⟩,⟨⟨⟨Z158,Z5513,Z158,Z158⟩,⟨Z1190,(R Z7679 u52 52),Z1190,Z1190⟩,(R u49 Z2694 49),(R Z4756 u78 78)⟩,⟨⟨(R Z376 u40 40),Z6722,(R Z376 u40 40),(R Z376 u40 40)⟩,(R u92 Z1440 92),Z3202,(R Z4926 u76 76)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z6973,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,Z1611,Z3572,(R Z5066 u78 78)⟩,⟨⟨Z1096,Z7412,Z1096,Z1096⟩,(R Z2178 u44 44),(R Z4012 u32 32),Z5215⟩⟩,⟨⟨⟨(R u65 Z221 65),(R Z5609 u32 32),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1235,(R Z7789 u52 52),Z1235,Z1235⟩,(R Z2781 u120 120),Z4786⟩,⟨⟨Z459,Z6809,Z459,Z459⟩,Z1500,Z3326,(R (R Z4956 u32 32) u76 76)⟩,⟨⟨Z933,Z7018,Z933,Z933⟩,(R u113 (R u65 Z1714 65) 113),Z3656,(R (R Z5100 u62 62) u78 78)⟩,⟨⟨Z1112,Z7459,Z1112,Z1112⟩,(R u45 Z2334 45),Z4212,(R Z5252 u106 106)⟩⟩⟩,⟨⟨⟨⟨(R u1 Z36 1),(R Z5326 u63 63),(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1147,Z7581,Z1147,Z1147⟩,(R u113 Z2519 113),(R Z4564 u32 32)⟩,⟨⟨(R Z299 u78 78),(R Z5709 u32 32),(R Z299 u78 78),(R Z299 u78 78)⟩,Z1313,(R u56 (R (R Z2863 u40 40) u52 52) 56),(R Z4848 u63 63)⟩,⟨⟨(R u45 Z628 45),Z6892,(R u45 Z628 45),(R u45 Z628 45)⟩,Z1550,Z3439,(R (R Z4996 u76 76) u106 106)⟩,⟨⟨Z1021,Z7193,Z1021,Z1021⟩,Z1943,Z3735,(R Z5131 u78 78)⟩⟩,⟨⟨⟨(R u65 Z69 65),(R Z5452 u62 62),(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z1176,(R Z7625 u52 52),Z1176,Z1176⟩,Z2574,(R Z4739 u76 76)⟩,⟨⟨Z350,(R (R Z5827 u63 63) u106 106),Z350,Z350⟩,(R u92 Z1346 92),(R u60 (R u43 Z3009 43) 60),(R (R Z4906 u76 76) u78 78)⟩,⟨⟨Z764,Z6942,Z764,Z764⟩,(R (R Z1596 u32 32) u63 63),Z3512,(R (R Z5035 u63 63) u76 76)⟩,⟨⟨Z1065,Z7257,Z1065,Z1065⟩,(R Z2020 u40 40),Z3866,(R (R Z5170 u62 62) u78 78)⟩⟩,⟨⟨⟨Z162,(R Z5543 u32 32),Z162,Z162⟩,⟨Z1204,(R Z7700 u52 52),Z1204,Z1204⟩,(R u113 Z2714 113),(R (R Z4762 u78 78) u106 106)⟩,⟨⟨(R u104 Z386 104),Z6739,(R u104 Z386 104),(R u104 Z386 104)⟩,(R (R u92 (R Z1462 u76 76) 92) u124 124),(R Z3209 u110 110),(R (R Z4935 u62 62) u76 76)⟩,⟨⟨(R u113 (R u65 Z872 65) 113),Z6980,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,Z1615,Z3578,(R (R Z5078 u32 32) u78 78)⟩,⟨⟨Z1100,Z7420,Z1100,Z1100⟩,(R u43 Z2224 43),(R (R Z4052 u76 76) u78 78),(R Z5233 u62 62)⟩⟩,⟨⟨⟨(R u65 Z239 65),(R Z5630 u62 62),(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1244,(R Z7809 u52 52),Z1244,Z1244⟩,(R Z2786 u120 120),(R Z4797 u62 62)⟩,⟨⟨Z478,Z6820,Z478,Z478⟩,Z1509,Z3339,(R (R Z4965 u63 63) u76 76)⟩,⟨⟨Z959,Z7032,Z959,Z959⟩,(R (R Z1778 u100 100) u106 106),Z3675,(R (R Z5105 u32 32) u78 78)⟩,⟨⟨Z1119,Z7484,Z1119,Z1119⟩,(R u45 (R u43 Z2395 43) 45),(R Z4274 u32 32),Z5260⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p15607 ok15607)
