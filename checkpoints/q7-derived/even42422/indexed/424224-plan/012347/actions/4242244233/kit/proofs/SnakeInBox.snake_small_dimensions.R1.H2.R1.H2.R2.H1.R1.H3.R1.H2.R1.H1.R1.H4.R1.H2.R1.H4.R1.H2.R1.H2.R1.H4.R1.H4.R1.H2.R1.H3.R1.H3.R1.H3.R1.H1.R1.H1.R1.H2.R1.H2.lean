import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1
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
  | n + 1, v => if v == 0 then 0 else (1 <<< (v &&& 511)) ||| mkLits n (v >>> 9)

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
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  let w := w >>> 14
  let st := stepTok depth mask st (w &&& 16383)
  stepTok depth mask st (w >>> 14)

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
  have h1 := stepTok_sound depth n hs ha (w &&& 16383)
  have h2 := stepTok_sound depth n h1.1 h1.2 ((w >>> 14) &&& 16383)
  have h3 := stepTok_sound depth n h2.1 h2.2 (((w >>> 14) >>> 14) &&& 16383)
  exact stepTok_sound depth n h3.1 h3.2 (((w >>> 14) >>> 14) >>> 14)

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
    let mask : Nat := 72057594037927935
    .w4 (x &&& mask) ((x >>> 56) &&& mask)
      ((x >>> 112) &&& mask) (x >>> 168)
  | d + 1, x =>
    let n := 224 * 2 ^ d
    .seq (packedGroup d (x &&& ((1 <<< n) - 1))) (packedGroup d (x >>> n))

end ReplayFast

open ReplayFast ReplayFast.Store4
private abbrev w := ReplayFast.Prog.w4
private abbrev q := ReplayFast.Prog.seq
set_option maxRecDepth 524288 in
private def s32129 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 200035) (lf 3589) (lf 3589)) (node (lf 28604965) (lf 32262643776) (lf 28604965) (lf 28604965)) (node (lf 29715958413) (lf 6697969033705486) (lf 29715958413) (lf 29715958413)) (lf 17349582640356)) (node (node (lf 27022140041) (lf 52528712) (lf 27022140041) (lf 27022140041)) (node (lf 25414683285) (lf 8950045889560606) (lf 25414683285) (lf 25414683285)) (node (lf 16520780026000) (lf 6697285060158502) (lf 16520780026000) (lf 16520780026000)) (lf 8813030826419378)) (node (node (lf 28089589385) (lf 14595960645708) (lf 28089589385) (lf 28089589385)) (node (lf 8740695583) (lf 25801293882) (lf 8740695583) (lf 8740695583)) (node (lf 113355) (lf 32811051116) (lf 113355) (lf 113355)) (lf 34560404157)) (node (node (lf 38671498256) (lf 24203257896) (lf 38671498256) (lf 38671498256)) (node (lf 60661447) (lf 6626362533106696) (lf 60661447) (lf 60661447)) (lf 64342693) (lf 204069))) (node (node (node (lf 99987) (lf 203659) (lf 99987) (lf 99987)) (node (lf 25681548967) (lf 53538892) (lf 25681548967) (lf 25681548967)) (node (lf 6020685853485730830) (lf 8597238751192084) (lf 6020685853485730830) (lf 6020685853485730830)) (lf 32409243343)) (node (node (lf 20193805) (lf 66160252) (lf 20193805) (lf 20193805)) (node (lf 33201942195) (lf 7471478959269928) (lf 33201942195) (lf 33201942195)) (node (lf 8600134121530516) (lf 31988440106) (lf 8600134121530516) (lf 8600134121530516)) (lf 32943483573)) (node (node (lf 18973560415236) (lf 32263434352) (lf 18973560415236) (lf 18973560415236)) (node (lf 34276212407) (lf 8458431312731200) (lf 34276212407) (lf 34276212407)) (node (lf 32817757) (lf 17617736727612) (lf 32817757) (lf 32817757)) (lf 13449173917023294)) (node (node (lf 8034428933981316) (lf 25815449646) (lf 8034428933981316) (lf 8034428933981316)) (node (lf 28104298181) (lf 19900934156) (lf 28104298181) (lf 28104298181)) (lf 119401) (lf 210235))) (node (node (node (lf 51718789) (lf 210303) (lf 51718789) (lf 51718789)) (node (lf 7933290003) (lf 66123872) (lf 7933290003) (lf 7933290003)) (node (lf 13040393805) (lf 26349701156) (lf 13040393805) (lf 13040393805)) (lf 8953355323415726)) (node (node (lf 4866635143709728266) (lf 16518890971176) (lf 4866635143709728266) (lf 4866635143709728266)) (node (lf 16524801587) (lf 8949360842271790) (lf 16524801587) (lf 16524801587)) (node (lf 111255) (lf 25279625266) (lf 111255) (lf 111255)) (lf 17487962426550)) (node (node (lf 81559) (lf 37810192) (lf 81559) (lf 81559)) (node (lf 50691773) (lf 55388180) (lf 50691773) (lf 50691773)) (node (lf 6381115388755739682) (lf 8177094309748804) (lf 6381115388755739682) (lf 6381115388755739682)) (lf 34560932593)) (node (node (lf 5513169417) (lf 28501387316) (lf 5513169417) (lf 5513169417)) (node (lf 8177645701662856) (lf 25538100236) (lf 8177645701662856) (lf 8177645701662856)) (lf 16524007557288) (lf 209221))) (node (node (node (lf 9808650761) (lf 51199006) (lf 9808650761) (lf 9808650761)) (node (lf 8201194005) (lf 6415534129699870) (lf 8201194005) (lf 8201194005)) (node (lf 13040390673) (lf 8598477849266212) (lf 13040390673) (lf 13040390673)) (lf 34557255377)) (node (node (lf 7258857692533894) (lf 28505319482) (lf 7258857692533894) (lf 7258857692533894)) (node (lf 17070645) (lf 7050092735397940) (lf 17070645) (lf 17070645)) (node (lf 56994505) (lf 31725246526) (lf 56994505) (lf 56994505)) (lf 66451179)) (node (node (lf 41760403) (lf 22590017566) (lf 41760403) (lf 41760403)) (node (lf 27567426181) (lf 62504558) (lf 27567426181) (lf 27567426181)) (lf 8530729332999330) (lf 206089)) (node (node (lf 87595) (lf 34139077686) (lf 87595) (lf 87595)) (node (lf 5984022775292528652) (lf 8317824282959884) (lf 5984022775292528652) (lf 5984022775292528652)) (lf 8812479994762410) (lf 210263)))) (node (node (node (node (lf 71301) (lf 209257) (lf 71301) (lf 71301)) (node (lf 8468059687) (lf 27432884296) (lf 8468059687) (lf 8468059687)) (node (lf 7754883078391948) (lf 6274108103346196) (lf 7754883078391948) (lf 7754883078391948)) (lf 17349582637260)) (node (node (lf 11279883) (lf 54101582) (lf 11279883) (lf 11279883)) (node (lf 93751) (lf 8881051534403614) (lf 93751) (lf 93751)) (node (lf 108227) (lf 8597928361883686) (lf 108227) (lf 108227)) (lf 16808995381)) (node (node (lf 14313150027912) (lf 17344739735628) (lf 14313150027912) (lf 14313150027912)) (node (lf 17062723103) (lf 16519547359290) (lf 17062723103) (lf 17062723103)) (node (lf 128735) (lf 6697973865543730) (lf 128735) (lf 128735)) (lf 34021432029)) (node (node (lf 84643) (lf 26887622696) (lf 84643) (lf 84643)) (node (lf 102985) (lf 27952979976) (lf 102985) (lf 102985)) (lf 29150759) (lf 208167))) (node (node (node (lf 9703941) (lf 215971) (lf 9703941) (lf 9703941)) (node (lf 32128196267) (lf 54050894) (lf 32128196267) (lf 32128196267)) (node (lf 32132931215) (lf 17624974026772) (lf 32132931215) (lf 32132931215)) (lf 32409231023)) (node (node (lf 27552717445) (lf 14044987168798) (lf 27552717445) (lf 27552717445)) (node (lf 48065193) (lf 8949360036965416) (lf 48065193) (lf 48065193)) (node (lf 45639) (lf 6697972791801898) (lf 45639) (lf 45639)) (lf 16868812368052)) (node (node (lf 18977863510532) (lf 22586347536) (lf 18977863510532) (lf 18977863510532)) (node (lf 25683648159) (lf 17480549986368) (lf 25683648159) (lf 25683648159)) (node (lf 58043085) (lf 8177093236006972) (lf 58043085) (lf 58043085)) (lf 34560931567)) (node (node (lf 7394315783) (lf 28499814446) (lf 7394315783) (lf 7394315783)) (node (lf 31325523593) (lf 6625950753114124) (lf 31325523593) (lf 31325523593)) (lf 15194165801) (lf 209815))) (node (node (node (lf 10228231) (lf 217471) (lf 10228231) (lf 10228231)) (node (lf 12531150963858) (lf 34154282096) (lf 12531150963858) (lf 12531150963858)) (node (lf 15187877449) (lf 31986867236) (lf 15187877449) (lf 15187877449)) (lf 15195757137)) (node (node (lf 27821153931) (lf 12531146714164) (lf 27821153931) (lf 27821153931)) (node (lf 5660817894048293930) (lf 17478134035502) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 114375) (lf 31990537266) (lf 114375) (lf 114375)) (lf 13237654830239832)) (node (node (lf 48049811) (lf 7048438636105744) (lf 48049811) (lf 48049811)) (node (lf 35395) (lf 14315953102886) (lf 35395) (lf 35395)) (node (lf 117443) (lf 8389851421921360) (lf 117443) (lf 117443)) (lf 34560669936)) (node (node (lf 20354934524964) (lf 33870116916) (lf 20354934524964) (lf 20354934524964)) (node (lf 61709003) (lf 31712139276) (lf 61709003) (lf 61709003)) (lf 120427) (lf 218441))) (node (node (node (lf 9293627406684676) (lf 51207214) (lf 9293627406684676) (lf 9293627406684676)) (node (lf 10844766129644580) (lf 7260371382986782) (lf 10844766129644580) (lf 10844766129644580)) (node (lf 32401366733) (lf 17623904475172) (lf 32401366733) (lf 32401366733)) (lf 34557252305)) (node (node (lf 2285640201) (lf 16518897262656) (lf 2285640201) (lf 2285640201)) (node (lf 34007775925) (lf 16516865122356) (lf 34007775925) (lf 34007775925)) (node (lf 47691) (lf 31189946436) (lf 47691) (lf 47691)) (lf 129661)) (node (node (lf 8138255) (lf 41448478) (lf 8138255) (lf 8138255)) (node (lf 28642216581) (lf 13080613125170) (lf 28642216581) (lf 28642216581)) (lf 28625477) (lf 198933)) (node (node (lf 23398794378) (lf 54041658) (lf 23398794378) (lf 23398794378)) (node (lf 28105348805) (lf 17623898183692) (lf 28105348805) (lf 28105348805)) (lf 16806894157) (lf 218455)))) (node (node (node (node (lf 71303) (lf 209263) (lf 71303) (lf 71303)) (node (lf 14914706987) (lf 32264740936) (lf 14914706987) (lf 14914706987)) (node (lf 8318658068973708) (lf 22855832596) (lf 8318658068973708) (lf 8318658068973708)) (lf 15195741743)) (node (node (lf 53287563) (lf 83552) (lf 53287563) (lf 53287563)) (node (lf 10915272581735446) (lf 6415535471877160) (lf 10915272581735446) (lf 10915272581735446)) (node (lf 15725791765) (lf 8177090283216934) (lf 15725791765) (lf 15725791765)) (lf 16807930421)) (node (node (lf 75283) (lf 16521171361876) (lf 75283) (lf 75283)) (node (lf 8471207455) (lf 34124382266) (lf 8471207455) (lf 8471207455)) (node (lf 108187) (lf 8597929972496434) (lf 108187) (lf 108187)) (lf 9024618900871388)) (node (node (lf 84517) (lf 44089384) (lf 84517) (lf 84517)) (node (lf 10890807817) (lf 6626912288924680) (lf 10890807817) (lf 10890807817)) (lf 61198023) (lf 216367))) (node (node (node (lf 37032581) (lf 199555) (lf 37032581) (lf 37032581)) (node (lf 32128196239) (lf 34145369166) (lf 32128196239) (lf 32128196239)) (node (lf 32132402831) (lf 22860026916) (lf 32132402831) (lf 32132402831)) (lf 34288291535)) (node (node (lf 27418237578) (lf 26213937182) (lf 27418237578) (lf 27418237578)) (node (lf 50686633) (lf 7472303592996904) (lf 50686633) (lf 50686633)) (node (lf 60999) (lf 17617463572522) (lf 60999) (lf 60999)) (lf 33354359)) (node (node (lf 47524485) (lf 37778448) (lf 47524485) (lf 47524485)) (node (lf 13219822918814) (lf 16519547371592) (lf 13219822918814) (lf 13219822918814)) (node (lf 49759) (lf 17623373893692) (lf 49759) (lf 49759)) (lf 34560925375)) (node (node (lf 23532490375) (lf 33868544046) (lf 23532490375) (lf 23532490375)) (node (lf 31325522569) (lf 22316862476) (lf 31325522569) (lf 31325522569)) (lf 32407670473) (lf 217409))) (node (node (node (lf 43848327) (lf 51191824) (lf 43848327) (lf 43848327)) (node (lf 16654588003474) (lf 6133646834028574) (lf 16654588003474) (lf 16654588003474)) (node (lf 15187877393) (lf 8597240898675748) (lf 15187877393) (lf 15187877393)) (lf 25303962933328)) (node (node (lf 23529857679) (lf 26219704372) (lf 23529857679) (lf 23529857679)) (node (lf 5660817893911712794) (lf 8950048037044270) (lf 5660817893911712794) (lf 5660817893911712794)) (node (lf 126615) (lf 26355992636) (lf 126615) (lf 126615)) (lf 33356411)) (node (node (lf 77461) (lf 13213492084752) (lf 77461) (lf 77461)) (node (lf 100933) (lf 55408700) (lf 100933) (lf 100933)) (node (lf 118467) (lf 17623922301032) (lf 118467) (lf 118467)) (lf 34560663744)) (node (node (lf 44387977) (lf 26891292726) (lf 44387977) (lf 44387977)) (node (lf 8247326714725514) (lf 8315762698642444) (lf 8247326714725514) (lf 8247326714725514)) (lf 65919723) (lf 215375))) (node (node (node (lf 52761223) (lf 51211318) (lf 52761223) (lf 52761223)) (node (lf 24340417173) (lf 6767927609027614) (lf 24340417173) (lf 24340417173)) (node (lf 32401366673) (lf 6696735304340518) (lf 32401366673) (lf 32401366673)) (lf 17624595026128)) (node (node (lf 10876100105) (lf 14595423774792) (lf 10876100105) (lf 10876100105)) (node (lf 66158781) (lf 7190830493237302) (lf 66158781) (lf 66158781)) (node (lf 63059) (lf 31729965136) (lf 63059) (lf 63059)) (lf 13378667731269692)) (node (node (lf 15281266963606) (lf 27690310686) (lf 15281266963606) (lf 15281266963606)) (node (lf 8036632260609156) (lf 34421718636) (lf 8036632260609156) (lf 8036632260609156)) (lf 62247653) (lf 206101)) (node (node (lf 16103756350602) (lf 61498) (lf 16103756350602) (lf 16103756350602)) (node (lf 27567950477) (lf 22854259726) (lf 27567950477) (lf 27567950477)) (lf 34020383467) (lf 207763)))) (node (node (node (node (lf 75403) (lf 218023) (lf 75403) (lf 75403)) (node (lf 14914706959) (lf 27702369356) (lf 14914706959) (lf 14914706959)) (node (lf 14918915599) (lf 31177363476) (lf 14918915599) (lf 14918915599)) (lf 6597710727469374510)) (node (node (lf 44906123) (lf 63014512) (lf 44906123) (lf 44906123)) (node (lf 50163367) (lf 8948810281147432) (lf 50163367) (lf 50163367)) (node (lf 29718055573) (lf 26351274026) (lf 29718055573) (lf 29718055573)) (lf 32947153589)) (node (node (lf 47001235) (lf 17483252431956) (lf 47001235) (lf 47001235)) (node (lf 17062194735) (lf 13769690353728) (lf 17062194735) (lf 17062194735)) (node (lf 8811378329097370) (lf 17617734106162) (lf 8811378329097370) (lf 8811378329097370)) (lf 8918858818762940)) (node (node (lf 30783394469) (lf 34135407656) (lf 30783394469) (lf 30783394469)) (node (lf 5911824443228325896) (lf 8175711867140104) (lf 5911824443228325896) (lf 5911824443228325896)) (lf 62770855) (lf 210231))) (node (node (node (lf 39131781) (lf 213919) (lf 39131781) (lf 39131781)) (node (lf 16380782793870) (lf 33878505556) (lf 16380782793870) (lf 16380782793870)) (node (lf 8389164252630158) (lf 17615046071332) (lf 8389164252630158) (lf 8389164252630158)) (lf 8953355324476622)) (node (node (lf 10615529999) (lf 12392097146920) (lf 10615529999) (lf 10615529999)) (node (lf 25817606312) (lf 7472853348814888) (lf 25817606312) (lf 25817606312)) (node (lf 111315) (lf 8317828309491754) (lf 111315) (lf 111315)) (lf 64874167)) (node (node (lf 14592727393412) (lf 27686640656) (lf 14592727393412) (lf 14592727393412)) (node (lf 17480430476446) (lf 58527752) (lf 17480430476446) (lf 17480430476446)) (node (lf 114383) (lf 8177093504442430) (lf 114383) (lf 114383)) (lf 9024756340341950)) (node (node (lf 8104385361822854) (lf 25817022516) (lf 8104385361822854) (lf 8104385361822854)) (node (lf 7614145052117128) (lf 7330050516997132) (lf 7614145052117128) (lf 7614145052117128)) (lf 32407669417) (lf 198981))) (node (node (node (lf 43855495) (lf 16518884679696) (lf 43855495) (lf 43855495)) (node (lf 15719492147) (lf 11566103679006) (lf 15719492147) (lf 15719492147)) (node (lf 15192072781) (lf 8175715625236516) (lf 15192072781) (lf 15192072781)) (lf 34557255405)) (node (node (lf 27824823947) (lf 14044993460278) (lf 27824823947) (lf 27824823947)) (node (lf 16794286651) (lf 7260511774731316) (lf 16794286651) (lf 16794286651)) (node (lf 31765077) (lf 31993158716) (lf 31765077) (lf 31765077)) (lf 33355323)) (node (node (lf 111241) (lf 8458012553416720) (lf 111241) (lf 111241)) (node (lf 5840189336398889988) (lf 55418960) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 120483) (lf 17624997619822) (lf 120483) (lf 120483)) (lf 207763)) (node (node (lf 61166245) (lf 47759414) (lf 61166245) (lf 61166245)) (node (lf 14651005509) (lf 8175712404011020) (lf 14651005509) (lf 14651005509)) (lf 62772939) (lf 211285))) (node (node (node (lf 27015844485) (lf 50415168) (lf 27015844485) (lf 27015844485)) (node (lf 64322229) (lf 21231596574) (lf 64322229) (lf 64322229)) (node (lf 32401363601) (lf 31182082086) (lf 32401363601) (lf 32401363601)) (lf 65923827)) (node (node (lf 21242381) (lf 17344202864712) (lf 21242381) (lf 21242381)) (node (lf 8740697647) (lf 8950049110786102) (lf 8740697647) (lf 8740697647)) (node (lf 63003) (lf 32004693096) (lf 63003) (lf 63003)) (lf 34023008957)) (node (node (lf 17055249) (lf 41480222) (lf 17055249) (lf 17055249)) (node (lf 27038279) (lf 19094576136) (lf 27038279) (lf 27038279)) (lf 64346853) (lf 218399)) (node (node (lf 16012813) (lf 27430787136) (lf 16012813) (lf 16012813)) (node (lf 31867642573) (lf 31175790606) (lf 31867642573) (lf 31867642573)) (lf 32408718029) (lf 217441))))) (node (node (node (node (node (lf 5639) (lf 207203) (lf 5639) (lf 5639)) (node (lf 28592653) (lf 50393152) (lf 28592653) (lf 28592653)) (node (lf 31863442061) (lf 17617456232462) (lf 31863442061) (lf 31863442061)) (lf 16524545476812)) (node (node (lf 52777609) (lf 53560908) (lf 52777609) (lf 52777609)) (node (lf 32932981413) (lf 8458014432464926) (lf 32932981413) (lf 32932981413)) (node (lf 16520779501712) (lf 17616120341542) (lf 16520779501712) (lf 16520779501712)) (lf 125557)) (node (node (lf 28089588361) (lf 27431583820) (lf 28089588361) (lf 28089588361)) (node (lf 17062723127) (lf 17480549957690) (lf 17062723127) (lf 17062723127)) (node (lf 128733) (lf 67229804) (lf 128733) (lf 128733)) (lf 34560400093)) (node (node (lf 18979) (lf 24471694376) (lf 18979) (lf 18979)) (node (lf 54365831) (lf 6907837511914504) (lf 54365831) (lf 54365831)) (lf 60132005) (lf 207141))) (node (node (node (lf 6836920372497540) (lf 211321) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 23533014671) (lf 33876408396) (lf 23533014671) (lf 23533014671)) (node (lf 6020685853350202382) (lf 8597925945964564) (lf 6020685853350202382) (lf 6020685853350202382)) (lf 32409243311)) (node (node (lf 20191749) (lf 66668158) (lf 20191749) (lf 20191749)) (node (lf 33201942183) (lf 8456641385097256) (lf 33201942183) (lf 33201942183)) (node (lf 8599858840176788) (lf 32793749546) (lf 8599858840176788) (lf 8599858840176788)) (lf 17350255036628)) (node (node (lf 18977855382532) (lf 17349571573872) (lf 18977855382532) (lf 18977855382532)) (node (lf 25954180767) (lf 14182013508672) (lf 25954180767) (lf 25954180767)) (node (lf 24422989) (lf 7331843665856572) (lf 24422989) (lf 24422989)) (lf 13449173914926142)) (node (node (lf 15692243223684) (lf 26889195566) (lf 15692243223684) (lf 15692243223684)) (node (lf 31325523653) (lf 17612086978572) (lf 31325523653) (lf 31325523653)) (lf 16270021223) (lf 212283))) (node (node (node (lf 51726981) (lf 211867) (lf 51726981) (lf 51726981)) (node (lf 24609384083) (lf 66649184) (lf 24609384083) (lf 24609384083)) (node (lf 15187877453) (lf 27960320036) (lf 15187877453) (lf 15187877453)) (lf 8953285932850350)) (node (node (lf 4866635143709728262) (lf 17343524698152) (lf 4866635143709728262) (lf 4866635143709728262)) (node (lf 8471209515) (lf 13217510224942) (lf 8471209515) (lf 8471209515)) (node (lf 108231) (lf 25548061746) (lf 108231) (lf 108231)) (lf 13237654830239832)) (node (node (lf 77447) (lf 33860679696) (lf 77447) (lf 77447)) (node (lf 67470015) (lf 55396388) (lf 67470015) (lf 67470015)) (node (lf 118501) (lf 17620154753092) (lf 118501) (lf 118501)) (lf 34560932545)) (node (node (lf 14103629349) (lf 47235124) (lf 14103629349) (lf 14103629349)) (node (lf 104011) (lf 26343409676) (lf 104011) (lf 104011)) (lf 16042568028328) (lf 211273))) (node (node (node (lf 4758337232222555140) (lf 44123688) (lf 4758337232222555140) (lf 4758337232222555140)) (node (lf 15719492133) (lf 11978410581022) (lf 15719492133) (lf 15719492133)) (node (lf 15187874321) (lf 8177090014781476) (lf 15187874321) (lf 15187874321)) (lf 34557254377)) (node (node (lf 7259957204161670) (lf 51179578) (lf 7259957204161670) (lf 7259957204161670)) (node (lf 16794286645) (lf 8458017385254964) (lf 16794286645) (lf 16794286645)) (node (lf 111317) (lf 31993683006) (lf 111317) (lf 111317)) (lf 66975475)) (node (node (lf 41760395) (lf 23395327006) (lf 41760395) (lf 41760395)) (node (lf 30791799493) (lf 64071284) (lf 30791799493) (lf 30791799493)) (lf 28627557) (lf 208137)) (node (node (lf 15490603) (lf 50364474) (lf 15490603) (lf 15490603)) (node (lf 5984585725245949964) (lf 17620140072972) (lf 5984585725245949964) (lf 5984585725245949964)) (lf 121453) (lf 213335)))) (node (node (node (node (lf 75397) (lf 201071) (lf 75397) (lf 75397)) (node (lf 6319525391) (lf 27701320776) (lf 6319525391) (lf 6319525391)) (node (lf 8317833031813260) (lf 6625951826855956) (lf 8317833031813260) (lf 8317833031813260)) (lf 122479)) (node (node (lf 37558923) (lf 55658068) (lf 37558923) (lf 37558923)) (node (lf 8470160935) (lf 17475986571294) (lf 8470160935) (lf 8470160935)) (node (lf 124627) (lf 17617462523942) (lf 124627) (lf 124627)) (lf 16271067733)) (node (node (lf 27955371148) (lf 17482178690124) (lf 27955371148) (lf 27955371148)) (node (lf 8471211567) (lf 27674057786) (lf 8471211567) (lf 8471211567)) (node (lf 114331) (lf 7331292567861298) (lf 114331) (lf 114331)) (lf 34021431997)) (node (node (lf 85667) (lf 27424495656) (lf 85667) (lf 85667)) (node (lf 10890808901) (lf 31174217736) (lf 10890808901) (lf 10890808901)) (lf 27037223) (lf 216361))) (node (node (node (lf 18092549) (lf 217465) (lf 18092549) (lf 18092549)) (node (lf 32123999887) (lf 32266313806) (lf 32123999887) (lf 32123999887)) (node (lf 32132404935) (lf 5992772710976548) (lf 32132404935) (lf 32132404935)) (lf 34288293583)) (node (node (lf 19364385924) (lf 14594742986782) (lf 19364385924) (lf 19364385924)) (node (lf 93877) (lf 13216704918568) (lf 93877) (lf 93877)) (node (lf 61017) (lf 7331291494119466) (lf 61017) (lf 61017)) (lf 8883330578753716)) (node (node (lf 47524499) (lf 23391656976) (lf 47524499) (lf 47524499)) (node (lf 34275684015) (lf 14045642004552) (lf 34275684015) (lf 34275684015)) (node (lf 66435797) (lf 8317830725410876) (lf 66435797) (lf 66435797)) (lf 34560931519)) (node (node (lf 5299825134215644166) (lf 45662254) (lf 5299825134215644166) (lf 5299825134215644166)) (node (lf 31327621829) (lf 7329638200133644) (lf 31327621829) (lf 31327621829)) (lf 16267907625) (lf 211265))) (node (node (node (lf 10231303) (lf 219519) (lf 10231303) (lf 10231303)) (node (lf 16654588274338) (lf 66123896) (lf 16654588274338) (lf 16654588274338)) (node (lf 10892382737) (lf 32792176676) (lf 10892382737) (lf 10892382737)) (lf 15195755089)) (node (node (lf 21378702983) (lf 24201950260) (lf 21378702983) (lf 21378702983)) (node (lf 5660817894048293914) (lf 7050091930091566) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 114327) (lf 32795846706) (lf 114327) (lf 114327)) (lf 25854794584152)) (node (node (lf 41758343) (lf 11564224630800) (lf 41758343) (lf 41758343)) (node (lf 101059) (lf 55399466) (lf 101059) (lf 101059)) (node (lf 117411) (lf 17623379136592) (lf 117411) (lf 117411)) (lf 17695063007424)) (node (node (lf 20354934524936) (lf 34138553396) (lf 20354934524936) (lf 20354934524936)) (node (lf 53843595) (lf 31980575756) (lf 53843595) (lf 53843595)) (lf 29153899) (lf 211277))) (node (node (node (lf 38081159) (lf 47269428) (lf 38081159) (lf 38081159)) (node (lf 10844766129644564) (lf 12390737405982) (lf 10844766129644564) (lf 10844766129644564)) (node (lf 28105874065) (lf 17624978221092) (lf 28105874065) (lf 28105874065)) (lf 17624595028200)) (node (node (lf 4464141) (lf 17343530989632) (lf 4464141) (lf 4464141)) (node (lf 50428596) (lf 13218583966774) (lf 50428596) (lf 50428596)) (node (lf 63069) (lf 31726819396) (lf 63069) (lf 63069)) (lf 16807942717)) (node (node (lf 5155429569463331854) (lf 25811255326) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8036632798268098) (lf 34406442546) (lf 8036632798268098) (lf 8036632798268098)) (lf 28625445) (lf 199957)) (node (node (lf 31452649122) (lf 55617594) (lf 31452649122) (lf 31452649122)) (node (lf 31864494795) (lf 17624971929612) (lf 31864494795) (lf 31864494795)) (lf 32825965) (lf 210267)))) (node (node (node (node (lf 75399) (lf 211313) (lf 75399) (lf 75399)) (node (lf 14910510607) (lf 52490312) (lf 14910510607) (lf 14910510607)) (node (lf 106063) (lf 17615041877012) (lf 106063) (lf 106063)) (lf 17074789935)) (node (node (lf 40705675) (lf 49219) (lf 40705675) (lf 40705675)) (node (lf 10915272581729302) (lf 11979752758312) (lf 10915272581729302) (lf 10915272581729302)) (node (lf 6128983214411523140) (lf 23935345706) (lf 6128983214411523140) (lf 6128983214411523140)) (lf 6705727163172169780)) (node (node (lf 13380115) (lf 16521179750484) (lf 13380115) (lf 13380115)) (node (lf 17062196783) (lf 7191381591232576) (lf 17062196783) (lf 17062196783)) (node (lf 128715) (lf 17617465669682) (lf 128715) (lf 128715)) (lf 9024618900871356)) (node (node (lf 13914661) (lf 32256352296) (lf 13914661) (lf 13914661)) (node (lf 14112033289) (lf 6697968228399112) (lf 14112033289) (lf 14112033289)) (lf 61197991) (lf 219439))) (node (node (node (lf 39129733) (lf 201607) (lf 39129733) (lf 39129733)) (node (lf 13080233331854) (lf 55623764) (lf 13080233331854) (lf 13080233331854)) (node (lf 8389164252632262) (lf 6626366291203108) (lf 8389164252632262) (lf 8389164252632262)) (lf 34288291503)) (node (node (lf 27417449604) (lf 17339227109406) (lf 27417449604) (lf 27417449604)) (node (lf 98997) (lf 13216713310248) (lf 98997) (lf 98997)) (node (lf 36375) (lf 17617732009002) (lf 36375) (lf 36375)) (lf 31780407)) (node (node (lf 55913093) (lf 25807585296) (lf 55913093) (lf 55913093)) (node (lf 17480567057582) (lf 16520084242508) (lf 17480567057582) (lf 17480567057582)) (node (lf 48719) (lf 17623910766652) (lf 48719) (lf 48719)) (lf 34291441343)) (node (node (lf 31050257063) (lf 34136980526) (lf 31050257063) (lf 31050257063)) (node (lf 31329723081) (lf 22853735436) (lf 31329723081) (lf 31329723081)) (lf 32407670441) (lf 219457))) (node (node (node (lf 52236935) (lf 13421542128656) (lf 52236935) (lf 52236935)) (node (lf 92725) (lf 6344753068134430) (lf 92725) (lf 92725)) (node (lf 13040392777) (lf 17616119817252) (lf 13040392777) (lf 13040392777)) (lf 25303962931280)) (node (node (lf 27824824975) (lf 17343527843892) (lf 27824824975) (lf 27824824975)) (node (lf 96829) (lf 14179591298094) (lf 96829) (lf 96829)) (node (lf 8670640303869078) (lf 27966611516) (lf 8670640303869078) (lf 8670640303869078)) (lf 32831035)) (node (node (lf 77449) (lf 8457462797598736) (lf 77449) (lf 77449)) (node (lf 11428729413) (lf 58554428) (lf 11428729413) (lf 11428729413)) (node (lf 118435) (lf 17624190737512) (lf 118435) (lf 118435)) (lf 34560139456)) (node (node (lf 61166247) (lf 27428165686) (lf 61166247) (lf 61166247)) (node (lf 105037) (lf 6697968765270028) (lf 105037) (lf 105037)) (lf 62248651) (lf 216399))) (node (node (node (lf 27022135943) (lf 83514) (lf 27022135943) (lf 27022135943)) (node (lf 32930883237) (lf 12528176360478) (lf 32930883237) (lf 32930883237)) (node (lf 32401365705) (lf 17615046595622) (lf 32401365705) (lf 32401365705)) (lf 17624594501840)) (node (node (lf 21242383) (lf 26894712904) (lf 21242383) (lf 21242383)) (node (lf 66157236) (lf 7472305472045110) (lf 66157236) (lf 66157236)) (node (lf 42523) (lf 31998401616) (lf 42523) (lf 42523)) (lf 34560407285)) (node (node (lf 15281266963598) (lf 28495620126) (lf 15281266963598) (lf 15281266963598)) (node (lf 8036632797480068) (lf 34423815796) (lf 8036632797480068) (lf 8036632797480068)) (lf 64344805) (lf 210207)) (node (node (lf 16012837) (lf 66123834) (lf 16012837) (lf 16012837)) (node (lf 31863445133) (lf 6626363338413070) (lf 31863445133) (lf 31863445133)) (lf 32408721101) (lf 211297)))) (node (node (node (node (lf 83595) (lf 219505) (lf 83595) (lf 83595)) (node (lf 10629947297647630) (lf 28507678796) (lf 10629947297647630) (lf 10629947297647630)) (node (lf 6020685853485732934) (lf 31714236436) (lf 6020685853485732934) (lf 6020685853485732934)) (lf 34288819947)) (node (node (lf 53302923) (lf 83576) (lf 53302923) (lf 53302923)) (node (lf 64847543) (lf 6415947788740648) (lf 64847543) (lf 64847543)) (node (lf 32939281045) (lf 27961892906) (lf 32939281045) (lf 32939281045)) (lf 34021427925)) (node (node (lf 47003283) (lf 32263430240) (lf 47003283) (lf 47003283)) (node (lf 17062194719) (lf 8458018995867712) (lf 17062194719) (lf 17062194719)) (node (lf 113245) (lf 17623371272242) (lf 113245) (lf 113245)) (lf 9024618093459644)) (node (node (lf 12392097727620) (lf 24204830766) (lf 12392097727620) (lf 12392097727620)) (node (lf 5912387942937561096) (lf 17617454659592) (lf 5912387942937561096) (lf 5912387942937561096)) (lf 64868007) (lf 213303))) (node (node (node (lf 43326085) (lf 215421) (lf 43326085) (lf 43326085)) (node (lf 16380782791822) (lf 34146942036) (lf 16380782791822) (lf 16380782791822)) (node (lf 8389164117101710) (lf 23933772836) (lf 8389164117101710) (lf 8389164117101710)) (lf 8953355324476590)) (node (node (lf 10611334667) (lf 13216730873896) (lf 10611334667) (lf 10611334667)) (node (lf 8471737899) (lf 13766469128232) (lf 8471737899) (lf 8471737899)) (node (lf 114393) (lf 17623369175082) (lf 114393) (lf 114393)) (lf 66973415)) (node (node (lf 77335) (lf 28491950096) (lf 77335) (lf 77335)) (node (lf 98881) (lf 55384076) (lf 98881) (lf 98881)) (node (lf 130783) (lf 8600955240108094) (lf 130783) (lf 130783)) (lf 9024756338244798)) (node (node (lf 8104935117636742) (lf 26890768436) (lf 8104935117636742) (lf 8104935117636742)) (node (lf 8177095005538440) (lf 8315212942824460) (lf 8177095005538440) (lf 8177095005538440)) (lf 31332864681) (lf 200005))) (node (node (node (lf 52252295) (lf 26210267152) (lf 52252295) (lf 52252295)) (node (lf 7126927893) (lf 8455815409192990) (lf 7126927893) (lf 7126927893)) (node (lf 13040392721) (lf 8316453114640420) (lf 13040392721) (lf 13040392721)) (lf 32409246417)) (node (node (lf 23529856647) (lf 14594749278262) (lf 23529856647) (lf 23529856647)) (node (lf 16021045) (lf 12531129150516) (lf 16021045) (lf 16021045)) (node (lf 25473609) (lf 32798468156) (lf 25473609) (lf 25473609)) (lf 32298555)) (node (node (lf 29030426760) (lf 14038125811728) (lf 29030426760) (lf 29030426760)) (node (lf 5840189336935760900) (lf 60931688) (lf 5840189336935760900) (lf 5840189336935760900)) (lf 124611) (lf 220075)) (node (node (lf 31317117577) (lf 32260022326) (lf 31317117577) (lf 31317117577)) (node (lf 14651005453) (lf 8316449893414924) (lf 14651005453) (lf 14651005453)) (lf 62772907) (lf 212309))) (node (node (node (lf 52761221) (lf 50366016) (lf 52761221) (lf 52761221)) (node (lf 47532693) (lf 17475986551838) (lf 47532693) (lf 47532693)) (node (lf 16520780028104) (lf 31718955046) (lf 16520780028104) (lf 16520780028104)) (lf 64349875)) (node (node (lf 21242377) (lf 17481641819208) (lf 21242377) (lf 21242377)) (node (lf 8740697631) (lf 17479207796790) (lf 8740697631) (lf 8740697631)) (node (lf 6237280849675981850) (lf 32810002536) (lf 6237280849675981850) (lf 6237280849675981850)) (lf 34023004861)) (node (node (lf 25443857) (lf 33864349726) (lf 25443857) (lf 25443857)) (node (lf 54366919) (lf 22047377416) (lf 54366919) (lf 54366919)) (lf 62245573) (lf 220447)) (node (node (lf 28604971) (lf 27699223616) (lf 28604971) (lf 28604971)) (node (lf 29717011085) (lf 31712663566) (lf 29717011085) (lf 29717011085)) (lf 34020383437) (lf 218465))))) (node (node (node (node (node (lf 4650039322884967428) (lf 201065) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 28604941) (lf 33873262656) (lf 28604941) (lf 28604941)) (node (lf 31867640461) (lf 8177087061991438) (lf 31867640461) (lf 31867640461)) (lf 17349582640332)) (node (node (lf 7048438653193348) (lf 53577292) (lf 7048438653193348) (lf 7048438653193348)) (node (lf 32930876053) (lf 13765133242398) (lf 32930876053) (lf 32930876053)) (node (lf 43603) (lf 6697972254930982) (lf 43603) (lf 43603)) (lf 16271074901)) (node (node (lf 19498866824) (lf 16520106008652) (lf 19498866824) (lf 19498866824)) (node (lf 8740691487) (lf 14183076237370) (lf 8740691487) (lf 8740691487)) (node (lf 113307) (lf 67230830) (lf 113307) (lf 113307)) (lf 34560400061)) (node (node (lf 20003) (lf 44069928) (lf 20003) (lf 20003)) (node (lf 60657287) (lf 25268615176) (lf 60657287) (lf 60657287)) (lf 29151847) (lf 197927))) (node (node (node (lf 68101) (lf 213369) (lf 68101) (lf 68101)) (node (lf 32123999911) (lf 34144844876) (lf 32123999911) (lf 32123999911)) (node (lf 28105873039) (lf 17617457805332) (lf 28105873039) (lf 28105873039)) (lf 34288819919)) (node (node (lf 9434636550935556) (lf 66684542) (lf 9434636550935556) (lf 9434636550935556)) (node (lf 8668436843023510) (lf 12392085874728) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 8600133718083732) (lf 67195946) (lf 8600133718083732) (lf 8600133718083732)) (lf 17350255036596)) (node (node (lf 9716666117399556) (lf 33874049144) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 34276212399) (lf 14594324080704) (lf 34276212399) (lf 34276212399)) (node (lf 32815701) (lf 8176268602279996) (lf 32815701) (lf 32815701)) (lf 13449173378055230)) (node (node (lf 85543) (lf 27426068526) (lf 85543) (lf 85543)) (node (lf 27030030985) (lf 5992632050796556) (lf 27030030985) (lf 27030030985)) (lf 16270021193) (lf 215355))) (node (node (node (lf 6907426824589445) (lf 213375) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 32662973107) (lf 62976112) (lf 32662973107) (lf 32662973107)) (node (lf 10892384785) (lf 31181557796) (lf 10892384785) (lf 10892384785)) (lf 123505)) (node (node (lf 21378702987) (lf 14044991363118) (lf 21378702987) (lf 21378702987)) (node (lf 16524273195) (lf 23379080238) (lf 16524273195) (lf 16524273195)) (node (lf 126675) (lf 31185227826) (lf 126675) (lf 126675)) (lf 25854794590312)) (node (node (lf 93847) (lf 34129116176) (lf 93847) (lf 93847)) (node (lf 67470013) (lf 58542116) (lf 67470013) (lf 67470013)) (node (lf 120549) (lf 17623375990852) (lf 120549) (lf 120549)) (lf 34560926401)) (node (node (lf 14103629321) (lf 32259498036) (lf 14103629321) (lf 14103629321)) (node (lf 20748875) (lf 27954028556) (lf 20748875) (lf 20748875)) (lf 16524007542952) (lf 214345))) (node (node (node (lf 9293627404848132) (lf 51204136) (lf 9293627404848132) (lf 9293627404848132)) (node (lf 15719492117) (lf 6767377853209630) (lf 15719492117) (lf 15719492117)) (node (lf 15192072721) (lf 8317827504185380) (lf 15192072721) (lf 15192072721)) (lf 32408720081)) (node (node (lf 7259959083209862) (lf 14182024780864) (lf 7259959083209862) (lf 7259959083209862)) (node (lf 32801341) (lf 13768086032436) (lf 32801341) (lf 32801341)) (node (lf 111305) (lf 67206206) (lf 111305) (lf 111305)) (lf 66975467)) (node (node (lf 21247108234) (lf 24200636446) (lf 21247108234) (lf 21247108234)) (node (lf 28641168005) (lf 131283) (lf 28641168005) (lf 28641168005)) (lf 30724709) (lf 199949)) (node (node (lf 5372024291182003210) (lf 52465722) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 5984586550283113484) (lf 17623361310732) (lf 5984586550283113484) (lf 5984586550283113484)) (lf 15195231821) (lf 214359)))) (node (node (node (node (lf 83589) (lf 205711) (lf 83589) (lf 83589)) (node (lf 14910510631) (lf 28506630216) (lf 14910510631) (lf 14910510631)) (node (lf 8318658068976780) (lf 8596276678510612) (lf 8318658068976780) (lf 8318658068976780)) (lf 17075330639)) (node (node (lf 40704651) (lf 55674452) (lf 40704651) (lf 40704651)) (node (lf 10911423350197270) (lf 16513912332318) (lf 10911423350197270) (lf 10911423350197270)) (node (lf 108179) (lf 8598065800838182) (lf 108179) (lf 108179)) (lf 16271067701)) (node (node (lf 27955371144) (lf 27700019278) (lf 27955371144) (lf 27955371144)) (node (lf 8471211551) (lf 16520352668730) (lf 8471211551) (lf 8471211551)) (node (lf 108235) (lf 8316454993688626) (lf 108235) (lf 108235)) (lf 34021423805)) (node (node (lf 87715) (lf 27692932136) (lf 87715) (lf 87715)) (node (lf 14114132551) (lf 31711090696) (lf 14114132551) (lf 14114132551)) (lf 62771943) (lf 207147))) (node (node (node (lf 9710085) (lf 219513) (lf 9710085) (lf 9710085)) (node (lf 25681546895) (lf 54063182) (lf 25681546895) (lf 25681546895)) (node (lf 27836386959) (lf 22323153956) (lf 27836386959) (lf 27836386959)) (lf 34288293551)) (node (node (lf 14038137640068) (lf 16514593382430) (lf 14038137640068) (lf 14038137640068)) (node (lf 98999) (lf 17477328729128) (lf 98999) (lf 98999)) (node (lf 45591) (lf 8316453919946794) (lf 45591) (lf 45591)) (lf 17350251358388)) (node (node (lf 55913107) (lf 24196966416) (lf 55913107) (lf 55913107)) (node (lf 34275683999) (lf 8458294947518536) (lf 34275683999) (lf 34275683999)) (node (lf 66435789) (lf 8388199470112828) (lf 66435789) (lf 66435789)) (lf 34560929519)) (node (node (lf 5299825683971458054) (lf 32257925166) (lf 5299825683971458054) (lf 5299825683971458054)) (node (lf 31329718981) (lf 8314800625960972) (lf 31329718981) (lf 31329718981)) (lf 6489413298765219880) (lf 213313))) (node (node (node (lf 18632199) (lf 221567) (lf 18632199) (lf 18632199)) (node (lf 8527149196461202) (lf 66649208) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 15192072783) (lf 67192868) (lf 15192072783) (lf 15192072783)) (lf 15195230801)) (node (node (lf 23526186631) (lf 14594748753972) (lf 23526186631) (lf 23526186631)) (node (lf 5660817894048289818) (lf 7472304398303278) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 126663) (lf 67200050) (lf 126663) (lf 126663)) (lf 25854794059864)) (node (node (lf 48053911) (lf 8878850632083472) (lf 48053911) (lf 48053911)) (node (lf 102083) (lf 58545194) (lf 102083) (lf 102083)) (node (lf 120551) (lf 17623916009552) (lf 120551) (lf 120551)) (lf 34560669888)) (node (node (lf 44388005) (lf 47739958) (lf 44388005) (lf 44388005)) (node (lf 54367883) (lf 32785885196) (lf 54367883) (lf 54367883)) (lf 29152811) (lf 212301))) (node (node (node (lf 22720877191) (lf 51210292) (lf 22720877191) (lf 22720877191)) (node (lf 47539877) (lf 8456640042919966) (lf 47539877) (lf 47539877)) (node (lf 32401366729) (lf 22860551206) (lf 32401366729) (lf 32401366729)) (lf 16593399697616)) (node (node (lf 10876100109) (lf 14045667956808) (lf 10876100109) (lf 10876100109)) (node (lf 33873296052) (lf 24452822070) (lf 33873296052) (lf 33873296052)) (node (lf 47643) (lf 67209284) (lf 47643) (lf 47643)) (lf 13378667733375068)) (node (node (lf 25677346447) (lf 26885001246) (lf 25677346447) (lf 25677346447)) (node (lf 7473132551373956) (lf 34409063996) (lf 7473132551373956) (lf 7473132551373956)) (lf 30722629) (lf 202005)) (node (node (lf 16103756350602) (lf 49210) (lf 16103756350602) (lf 16103756350602)) (node (lf 28105348749) (lf 22048950286) (lf 28105348749) (lf 28105348749)) (lf 29678157) (lf 212315)))) (node (node (node (node (lf 83591) (lf 215409) (lf 83591) (lf 83591)) (node (lf 8468057615) (lf 33875359816) (lf 8468057615) (lf 8468057615)) (node (lf 14919441935) (lf 23929578516) (lf 14919441935) (lf 14919441935)) (lf 6597710796861000750)) (node (node (lf 44899979) (lf 99936) (lf 44899979) (lf 44899979)) (node (lf 50163379) (lf 7259960408300584) (lf 50163379) (lf 50163379)) (node (lf 6128138514200037396) (lf 25277528106) (lf 6128138514200037396) (lf 6128138514200037396)) (lf 34021435093)) (node (node (lf 40708755) (lf 28505337940) (lf 40708755) (lf 40708755)) (node (lf 17062196767) (lf 7261750335934528) (lf 17062196767) (lf 17062196767)) (node (lf 104091) (lf 8175854943239218) (lf 104091) (lf 104091)) (lf 9024618900863164)) (node (node (lf 5263726380768838660) (lf 44101672) (lf 5263726380768838660) (lf 5263726380768838660)) (node (lf 14114132489) (lf 6909074462504968) (lf 14114132489) (lf 14114132489)) (lf 64872167) (lf 212277))) (node (node (node (lf 43324037) (lf 211325) (lf 43324037) (lf 43324037)) (node (lf 16380782793894) (lf 32267886676) (lf 16380782793894) (lf 16380782793894)) (node (lf 7825252091006094) (lf 7330053738222628) (lf 7825252091006094) (lf 7825252091006094)) (lf 32138698415)) (node (node (lf 27418237572) (lf 17343522076702) (lf 27418237572) (lf 27418237572)) (node (lf 92841) (lf 8457466018824232) (lf 92841) (lf 92841)) (node (lf 60951) (lf 17618537318442) (lf 60951) (lf 60951)) (lf 33353271)) (node (node (lf 55929493) (lf 26881331216) (lf 55929493) (lf 55929493)) (node (lf 17480567057566) (lf 14596203128910) (lf 17480567057566) (lf 17480567057566)) (node (lf 65119) (lf 17624179203132) (lf 65119) (lf 65119)) (lf 34290392767)) (node (node (lf 6415535501558918) (lf 24474840116) (lf 6415535501558918) (lf 6415535501558918)) (node (lf 31329718921) (lf 6626363069977612) (lf 31329718921) (lf 31329718921)) (lf 31333388969) (lf 220481))) (node (node (node (lf 43851399) (lf 13426105548816) (lf 43851399) (lf 43851399)) (node (lf 8201201189) (lf 6415121812836382) (lf 8201201189) (lf 8201201189)) (node (lf 15187876425) (lf 6697971986495524) (lf 15187876425) (lf 15187876425)) (lf 25303962406992)) (node (node (lf 27829019279) (lf 13768365740086) (lf 27829019279) (lf 27829019279)) (node (lf 8740173365) (lf 16516057710638) (lf 8740173365) (lf 8740173365)) (node (lf 25473621) (lf 31187849276) (lf 25473621) (lf 25473621)) (lf 33355379)) (node (node (lf 76425) (lf 7191375148781584) (lf 76425) (lf 76425)) (node (lf 11428727301) (lf 58555454) (lf 11428727301) (lf 11428727301)) (node (lf 124651) (lf 17624996046952) (lf 124651) (lf 124651)) (lf 197891)) (node (node (lf 31317118601) (lf 27696602166) (lf 31317118601) (lf 31317118601)) (node (lf 10891859525) (lf 6909074999375884) (lf 10891859525) (lf 10891859525)) (lf 62248619) (lf 218447))) (node (node (node (lf 38081157) (lf 99898) (lf 38081157) (lf 38081157)) (node (lf 49638053) (lf 8949358694788126) (lf 49638053) (lf 49638053)) (node (lf 28105347729) (lf 25276479526) (lf 28105347729) (lf 28105347729)) (lf 30729779)) (node (node (lf 4463113) (lf 16519569137736) (lf 4463113) (lf 4463113)) (node (lf 97855) (lf 13218592358454) (lf 97855) (lf 97855)) (node (lf 63051) (lf 67215440) (lf 63051) (lf 63051)) (lf 34560407277)) (node (node (lf 15281266961550) (lf 41467934) (lf 15281266961550) (lf 15281266961550)) (node (lf 101959) (lf 18826139656) (lf 101959) (lf 101959)) (lf 61196997) (lf 213279)) (node (node (lf 11291149) (lf 66649146) (lf 11291149) (lf 11291149)) (node (lf 31864494789) (lf 25270188046) (lf 31864494789) (lf 31864494789)) (lf 34019333837) (lf 213345)))) (node (node (node (node (lf 99979) (lf 205173) (lf 99979) (lf 99979)) (node (lf 10633247847109670) (lf 53526604) (lf 10633247847109670) (lf 10633247847109670)) (node (lf 6020121941324106766) (lf 67184660) (lf 6020121941324106766) (lf 6020121941324106766)) (lf 32409245359)) (node (node (lf 7118946179815563) (lf 99960) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 48058007) (lf 6767791512250408) (lf 48058007) (lf 48058007)) (node (lf 8600134121530564) (lf 31183130666) (lf 8600134121530564) (lf 8600134121530564)) (lf 34021427893)) (node (node (lf 7400970914441363) (lf 51179616) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 17062190623) (lf 7473268886903872) (lf 17062190623) (lf 17062190623)) (node (lf 25475669) (lf 7331431348993084) (lf 25475669) (lf 25475669)) (lf 130687)) (node (node (lf 15692244011682) (lf 24473267246) (lf 15692244011682) (lf 15692244011682)) (node (lf 5912387943877872648) (lf 8316999112361992) (lf 5912387943877872648) (lf 5912387943877872648)) (lf 60657319) (lf 214327))) (node (node (node (lf 51714693) (lf 219517) (lf 51714693) (lf 51714693)) (node (lf 91699) (lf 62972000) (lf 91699) (lf 91699)) (node (lf 107089) (lf 25275955236) (lf 107089) (lf 107089)) (lf 8460704723606702)) (node (node (lf 10615537167) (lf 13770111881256) (lf 10615537167) (lf 10615537167)) (node (lf 8202774059) (lf 6767792317556782) (lf 8202774059) (lf 8202774059)) (node (lf 111303) (lf 17623906048042) (lf 111303) (lf 111303)) (lf 66973367)) (node (node (lf 14433815) (lf 37797904) (lf 14433815) (lf 14433815)) (node (lf 17071677) (lf 58529804) (lf 17071677) (lf 17071677)) (node (lf 114335) (lf 17623374417982) (lf 114335) (lf 114335)) (lf 9024755801373886)) (node (node (lf 8104935922943110) (lf 27427641396) (lf 8104935922943110) (lf 8104935922943110)) (node (lf 8177644761352328) (lf 23927481356) (lf 8177644761352328) (lf 8177644761352328)) (lf 32407655081) (lf 204101))) (node (node (node (lf 6977933276680327) (lf 17343518406672) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 15717393957) (lf 11566109970462) (lf 15717393957) (lf 15717393957)) (node (lf 15187876369) (lf 8597928093448228) (lf 15187876369) (lf 15187876369)) (lf 34557255401)) (node (node (lf 27824823943) (lf 26894700602) (lf 27824823943) (lf 27824823943)) (node (lf 16793237045) (lf 8456780434664500) (lf 16793237045) (lf 16793237045)) (node (lf 31769177) (lf 67205180) (lf 31769177) (lf 31769177)) (lf 66976507)) (node (node (lf 79387) (lf 8458287431325712) (lf 79387) (lf 79387)) (node (lf 28642218693) (lf 61974124) (lf 28642218693) (lf 28642218693)) (lf 124579) (lf 198921)) (node (node (lf 61166217) (lf 47771702) (lf 61166217) (lf 61166217)) (node (lf 14649952781) (lf 17617455708172) (lf 14649952781) (lf 14649952781)) (lf 65918635) (lf 214357))) (node (node (node (lf 44376713) (lf 51216448) (lf 44376713) (lf 44376713)) (node (lf 64318117) (lf 7050089782607902) (lf 64318117) (lf 64318117)) (node (lf 14390073069712) (lf 67193894) (lf 14390073069712) (lf 14390073069712)) (lf 64874163)) (node (node (lf 19499129481) (lf 14183643782220) (lf 19499129481) (lf 19499129481)) (node (lf 17062723131) (lf 13769684058170) (lf 17062723131) (lf 17062723131)) (node (lf 114397) (lf 67227752) (lf 114397) (lf 114397)) (lf 34560404205)) (node (node (lf 25461279) (lf 34132786206) (lf 25461279) (lf 25461279)) (node (lf 60658375) (lf 22315813896) (lf 60658375) (lf 60658375)) (lf 62245541) (lf 203041)) (node (node (lf 28595725) (lf 28504533056) (lf 28595725) (lf 28595725)) (node (lf 31864494733) (lf 67181582) (lf 31864494733) (lf 31864494733)) (lf 34019330765) (lf 220075))))) (node (node (node (node (node (lf 69253) (lf 207209) (lf 69253) (lf 69253)) (node (lf 89647) (lf 34141699136) (lf 89647) (lf 89647)) (node (lf 8318658068976836) (lf 22050523156) (lf 8318658068976836) (lf 8318658068976836)) (lf 17349179197644)) (node (node (lf 3938827) (lf 54085198) (lf 3938827) (lf 3938827)) (node (lf 8597930391455892) (lf 14589766969374) (lf 8597930391455892) (lf 8597930391455892)) (node (lf 109267) (lf 7331290957248550) (lf 109267) (lf 109267)) (lf 16808995413)) (node (node (lf 14313150027912) (lf 27431596108) (lf 14313150027912) (lf 14313150027912)) (node (lf 17062723119) (lf 26868748346) (lf 17062723119) (lf 17062723119)) (node (lf 114379) (lf 67233908) (lf 114379) (lf 114379)) (lf 34560391869)) (node (node (lf 22051) (lf 25813876776) (lf 22051) (lf 22051)) (node (lf 8106588688450694) (lf 26342361096) (lf 8106588688450694) (lf 8106588688450694)) (lf 27577895) (lf 200999))) (node (node (node (lf 3412485) (lf 214393) (lf 3412485) (lf 3412485)) (node (lf 25681548943) (lf 28508203086) (lf 25681548943) (lf 25681548943)) (node (lf 32132931271) (lf 8175850916707348) (lf 32132931271) (lf 32132931271)) (lf 34288819887)) (node (node (lf 27552717451) (lf 13426109218846) (lf 27552717451) (lf 27552717451)) (node (lf 50687669) (lf 12529508576296) (lf 50687669) (lf 50687669)) (node (lf 45651) (lf 6626916852327466) (lf 45651) (lf 45651)) (lf 17350255028404)) (node (node (lf 9716666117399556) (lf 21244165136) (lf 9716666117399556) (lf 9716666117399556)) (node (lf 34276212383) (lf 16518473629760) (lf 34276212383) (lf 34276212383)) (node (lf 32815693) (lf 17618542037052) (lf 32815693) (lf 32815693)) (lf 34560931575)) (node (node (lf 7394316839) (lf 27694505006) (lf 7394316839) (lf 7394316839)) (node (lf 31327621831) (lf 22048425996) (lf 31327621831) (lf 31327621831)) (lf 16270021161) (lf 219451))) (node (node (node (lf 3936775) (lf 215423) (lf 3936775) (lf 3936775)) (node (lf 32662972051) (lf 33885845616) (lf 32662972051) (lf 32662972051)) (node (lf 13040393801) (lf 31718430756) (lf 13040393801) (lf 13040393801)) (lf 15195757161)) (node (node (lf 23526186635) (lf 14594747181102) (lf 23526186635) (lf 23526186635)) (node (lf 5658706694147429402) (lf 16516057691182) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 108183) (lf 31722100786) (lf 108183) (lf 108183)) (lf 25854794590296)) (node (node (lf 41758355) (lf 5921851526102032) (lf 41758355) (lf 41758355)) (node (lf 34410429628) (lf 58543142) (lf 34410429628) (lf 34410429628)) (node (lf 124645) (lf 17624986609732) (lf 124645) (lf 124645)) (lf 34560402113)) (node (node (lf 14103628297) (lf 47247412) (lf 14103628297) (lf 14103628297)) (node (lf 54368971) (lf 31175266316) (lf 54368971) (lf 54368971)) (lf 16524007018664) (lf 216393))) (node (node (node (lf 9293627406684678) (lf 45696558) (lf 9293627406684678) (lf 9293627406684678)) (node (lf 15717386773) (lf 8948808938970142) (lf 15717386773) (lf 15717386773)) (node (lf 28105874121) (lf 17620146364452) (lf 28105874121) (lf 28105874121)) (lf 34557254353)) (node (node (lf 74257) (lf 16518487007296) (lf 74257) (lf 74257)) (node (lf 32799285) (lf 8880504731375668) (lf 32799285) (lf 32799285)) (node (lf 47699) (lf 27968708676) (lf 47699) (lf 47699)) (lf 17488635880682)) (node (node (lf 81439) (lf 24469072926) (lf 81439) (lf 81439)) (node (lf 30791801541) (lf 131295) (lf 30791801541) (lf 30791801541)) (lf 27576901) (lf 206095)) (node (node (lf 31587128971) (lf 53516346) (lf 31587128971) (lf 31587128971)) (node (lf 5984586550283110412) (lf 8601223407130636) (lf 5984586550283110412) (lf 5984586550283110412)) (lf 15195228749) (lf 217431)))) (node (node (node (node (lf 99973) (lf 207215) (lf 99973) (lf 99973)) (node (lf 8468059663) (lf 52478024) (lf 8468059663) (lf 8468059663)) (node (lf 8318657665534092) (lf 17614236567572) (lf 8318657665534092) (lf 8318657665534092)) (lf 17075330607)) (node (node (lf 44898955) (lf 49187) (lf 44898955) (lf 44898955)) (node (lf 10915272581735462) (lf 17338547105822) (lf 10915272581735462) (lf 10915272581735462)) (node (lf 109141) (lf 17617730960422) (lf 109141) (lf 109141)) (lf 16271059509)) (node (node (lf 27955370120) (lf 28505325652) (lf 27955370120) (lf 27955370120)) (node (lf 17062196791) (lf 32241664058) (lf 17062196791) (lf 17062196791)) (node (lf 128723) (lf 8386823738390578) (lf 128723) (lf 128723)) (lf 34019326653)) (node (node (lf 91811) (lf 28498241576) (lf 91811) (lf 91811)) (node (lf 14114132549) (lf 67178504) (lf 14114132549) (lf 14114132549)) (lf 64869095) (lf 210223))) (node (node (node (lf 18098693) (lf 221561) (lf 18098693) (lf 18098693)) (node (lf 32123997839) (lf 33876932686) (lf 32123997839) (lf 32123997839)) (node (lf 32132404879) (lf 6696460157996068) (lf 32132404879) (lf 32132404879)) (lf 32139746991)) (node (node (lf 14038137640068) (lf 16518888349726) (lf 14038137640068) (lf 14038137640068)) (node (lf 93865) (lf 7050091124785192) (lf 93865) (lf 93865)) (node (lf 42567) (lf 8597928898754602) (lf 42567) (lf 42567)) (lf 126583)) (node (node (lf 28635900563) (lf 24465402896) (lf 28635900563) (lf 28635900563)) (node (lf 34275679903) (lf 14595397822536) (lf 34275679903) (lf 34275679903)) (node (lf 33880910028) (lf 17620152655932) (lf 33880910028) (lf 33880910028)) (lf 34560929471)) (node (node (lf 24607806119) (lf 45674542) (lf 24607806119) (lf 24607806119)) (node (lf 29178038921) (lf 17614234470412) (lf 29178038921) (lf 29178038921)) (lf 6489131342348980264) (lf 215361))) (node (node (node (lf 37556871) (lf 42803216) (lf 37556871) (lf 37556871)) (node (lf 16654319568018) (lf 34157427836) (lf 16654319568018) (lf 16654319568018)) (node (lf 13040393745) (lf 6626916047021092) (lf 13040393745) (lf 13040393745)) (lf 12955629021876304)) (node (node (lf 27821153927) (lf 16518894116916) (lf 27821153927) (lf 27821153927)) (node (lf 5660817756472759322) (lf 13217518616622) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 102039) (lf 25550683196) (lf 102039) (lf 102039)) (lf 128635)) (node (node (lf 48049799) (lf 7050087903559696) (lf 48049799) (lf 48049799)) (node (lf 104131) (lf 49325628) (lf 104131) (lf 104131)) (node (lf 124647) (lf 17624184446032) (lf 124647) (lf 124647)) (lf 17695063007424)) (node (node (lf 22726658697) (lf 25817546806) (lf 22726658697) (lf 22726658697)) (node (lf 61707915) (lf 67180556) (lf 61707915) (lf 61707915)) (lf 62773995) (lf 210255))) (node (node (node (lf 44372615) (lf 47793718) (lf 44372615) (lf 44372615)) (node (lf 64318131) (lf 12528166399006) (lf 64318131) (lf 64318131)) (node (lf 28105872017) (lf 6626366559638566) (lf 28105872017) (lf 28105872017)) (lf 17624595028176)) (node (node (lf 4464137) (lf 14183106911304) (lf 4464137) (lf 4464137)) (node (lf 33873296052) (lf 17479207777334) (lf 33873296052) (lf 33873296052)) (node (lf 42571) (lf 31193092176) (lf 42571) (lf 42571)) (lf 13378667733366844)) (node (node (lf 15277104901262) (lf 27421874206) (lf 15277104901262) (lf 15277104901262)) (node (lf 8036082504795268) (lf 34418292796) (lf 8036082504795268) (lf 8036082504795268)) (lf 30722597) (lf 205077)) (node (node (lf 31451858058) (lf 62971962) (lf 31451858058) (lf 31451858058)) (node (lf 31863445189) (lf 6626088460504078) (lf 31863445189) (lf 31863445189)) (lf 32823885) (lf 218459)))) (node (node (node (node (lf 99975) (lf 216433) (lf 99975) (lf 99975)) (node (lf 14910508559) (lf 34143796296) (lf 14910508559) (lf 14910508559)) (node (lf 10622897679) (lf 25271760916) (lf 10622897679) (lf 10622897679)) (lf 6597218146260130862)) (node (node (lf 53288587) (lf 62998128) (lf 53288587) (lf 53288587)) (node (lf 48064167) (lf 11979762719784) (lf 48064167) (lf 48064167)) (node (lf 6128983214411523092) (lf 25545964586) (lf 6128983214411523092) (lf 6128983214411523092)) (lf 34021435061)) (node (node (lf 47000211) (lf 17345813477460) (lf 47000211) (lf 47000211)) (node (lf 8470158879) (lf 7472856570040384) (lf 8470158879) (lf 8470158879)) (node (lf 128667) (lf 8386961177345074) (lf 128667) (lf 128667)) (lf 9024618898766012)) (node (node (lf 24337795717) (lf 33866971176) (lf 24337795717) (lf 24337795717)) (node (lf 5912387943877872708) (lf 7331286930716680) (lf 5912387943877872708) (lf 5912387943877872708)) (lf 62770887) (lf 214325))) (node (node (node (lf 51712645) (lf 212349) (lf 51712645) (lf 51712645)) (node (lf 16378768215182) (lf 55636052) (lf 16378768215182) (lf 16378768215182)) (node (lf 8389164252632206) (lf 8315216164049956) (lf 8389164252632206) (lf 8389164252632206)) (lf 34288279215)) (node (node (lf 73231) (lf 12392068042787) (lf 73231) (lf 73231)) (node (lf 98985) (lf 8950047231737896) (lf 98985) (lf 98985)) (node (lf 6165082517612825622) (lf 8177090820087850) (lf 6165082517612825622) (lf 6165082517612825622)) (lf 66973427)) (node (node (lf 28635900549) (lf 27418204176) (lf 28635900549) (lf 28635900549)) (node (lf 17480567053470) (lf 16520352677966) (lf 17480567053470) (lf 17480567053470)) (node (lf 48671) (lf 17624984512572) (lf 48671) (lf 48671)) (lf 9024756340350174)) (node (node (lf 8104935923207842) (lf 47215668) (lf 8104935923207842) (lf 8104935923207842)) (node (lf 8177645701663940) (lf 6907838048785420) (lf 8177645701663940) (lf 8177645701663940)) (lf 32407669449) (lf 222127))) (node (node (node (lf 52240007) (lf 14044983498768) (lf 52240007) (lf 52240007)) (node (lf 8201201173) (lf 7048440515153950) (lf 8201201173) (lf 8201201173)) (node (lf 10891858449) (lf 7331290688813092) (lf 10891858449) (lf 10891858449)) (lf 32409246441)) (node (node (lf 23529856651) (lf 13770115551286) (lf 23529856651) (lf 23529856651)) (node (lf 17070651) (lf 12531119189044) (lf 17070651) (lf 17070651)) (node (lf 23374409) (lf 31724722236) (lf 23374409) (lf 23374409)) (lf 33355371)) (node (node (lf 111253) (lf 13763247902736) (lf 111253) (lf 111253)) (node (lf 5840188786643076100) (lf 55412804) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 120515) (lf 17624997095532) (lf 120515) (lf 120515)) (lf 206083)) (node (node (lf 44386953) (lf 28501911606) (lf 44386953) (lf 44386953)) (node (lf 14649955909) (lf 7331287467587596) (lf 14649955909) (lf 14649955909)) (lf 65920747) (lf 221519))) (node (node (node (lf 22720877189) (lf 50364451) (lf 22720877189) (lf 22720877189)) (node (lf 49638037) (lf 13215362741278) (lf 49638037) (lf 49638037)) (node (lf 32401365649) (lf 27960844326) (lf 32401365649) (lf 32401365649)) (lf 64875251)) (node (node (lf 10876099081) (lf 26894725192) (lf 10876099081) (lf 10876099081)) (node (lf 8740697655) (lf 13218598649910) (lf 8740697655) (lf 8740697655)) (node (lf 38427) (lf 31736256616) (lf 38427) (lf 38427)) (lf 34023009005)) (node (node (lf 7824008685366414) (lf 32253730846) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 20746823) (lf 17611012184072) (lf 20746823) (lf 20746823)) (lf 61196965) (lf 215327)) (node (node (lf 28595749) (lf 26893914176) (lf 28595749) (lf 28595749)) (node (lf 28105345677) (lf 27954552846) (lf 28105345677) (lf 28105345677)) (lf 34020383461) (lf 215393)))) (node (node (node (node (lf 83603) (lf 207221) (lf 83603) (lf 83603)) (node (lf 10633247847109646) (lf 32265789516) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 6020685853485732878) (lf 6626913899537428) (lf 6020685853485732878) (lf 6020685853485732878)) (lf 34288819943)) (node (node (lf 72205) (lf 66143868) (lf 72205) (lf 72205)) (node (lf 64843431) (lf 7049266491058216) (lf 64843431) (lf 64843431)) (node (lf 7755433910044820) (lf 31720003626) (lf 7755433910044820) (lf 7755433910044820)) (lf 34021419701)) (node (node (lf 76309) (lf 33874049120) (lf 76309) (lf 76309)) (node (lf 25954184863) (lf 14182007217216) (lf 25954184863) (lf 25954184863)) (node (lf 25475661) (lf 8598068753628220) (lf 25475661) (lf 25475661)) (lf 13449173917031518)) (node (node (lf 15690632610948) (lf 45642798) (lf 15690632610948) (lf 15690632610948)) (node (lf 5912387943877871624) (lf 19095624716) (lf 5912387943877871624) (lf 5912387943877871624)) (lf 8671741968485542) (lf 219447))) (node (node (node (lf 43330181) (lf 221565) (lf 43330181) (lf 43330181)) (node (lf 7933291059) (lf 61536) (lf 7933291059) (lf 7933291059)) (node (lf 10892384841) (lf 25544391716) (lf 10892384841) (lf 10892384841)) (lf 8953355324464302)) (node (node (lf 4866635141830415366) (lf 14044989790248) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8202774043) (lf 12530313882670) (lf 8202774043) (lf 8202774043)) (node (lf 126681) (lf 17624979793962) (lf 126681) (lf 126681)) (lf 64868023)) (node (node (lf 77459) (lf 32250060816) (lf 77459) (lf 77459)) (node (lf 42966744124) (lf 58530830) (lf 42966744124) (lf 42966744124)) (node (lf 12391577405141072) (lf 17624179727422) (lf 12391577405141072) (lf 12391577405141072)) (lf 8989227831901374)) (node (node (lf 86569) (lf 27696077876) (lf 86569) (lf 86569)) (node (lf 8177645701663880) (lf 25269663756) (lf 8177645701663880) (lf 8177645701663880)) (lf 16524007557320) (lf 206149))) (node (node (node (lf 70153) (lf 42810398) (lf 70153) (lf 70153)) (node (lf 15717393941) (lf 8948396622106654) (lf 15717393941) (lf 15717393941)) (node (lf 15192072777) (lf 17617461999652) (lf 15192072777) (lf 15192072777)) (lf 32409244369)) (node (node (lf 27829026447) (lf 27431573562) (lf 27829026447) (lf 27829026447)) (node (lf 32799291) (lf 8949361647578164) (lf 32799291) (lf 32799291)) (node (lf 31765065) (lf 27967135806) (lf 31765065) (lf 31765065)) (lf 66451187)) (node (node (lf 15482395) (lf 16512031178768) (lf 15482395) (lf 15482395)) (node (lf 30789702341) (lf 61980268) (lf 30789702341) (lf 30789702341)) (lf 100003) (lf 200969)) (node (node (lf 15965644998792) (lf 33870641206) (lf 15965644998792) (lf 15965644998792)) (node (lf 5984586550283113540) (lf 17618529454092) (lf 5984586550283113540) (lf 5984586550283113540)) (lf 61707947) (lf 218453))) (node (node (node (lf 52765321) (lf 52512328) (lf 52765321) (lf 52765321)) (node (lf 64318101) (lf 13215371132958) (lf 64318101) (lf 64318101)) (node (lf 16520780028048) (lf 6626916315456550) (lf 16520780028048) (lf 16520780028048)) (lf 65922739)) (node (node (lf 28089589389) (lf 14595952257100) (lf 28089589389) (lf 28089589389)) (node (lf 8740695599) (lf 25795002426) (lf 8740695599) (lf 8740695599)) (node (lf 113363) (lf 32005741676) (lf 113363) (lf 113363)) (lf 34560404189)) (node (node (lf 25461265) (lf 23397948456) (lf 25461265) (lf 25461265)) (node (lf 52792967) (lf 22852686856) (lf 52792967) (lf 52792967)) (lf 64342725) (lf 198949)) (node (node (lf 16009741) (lf 50380864) (lf 16009741) (lf 16009741)) (node (lf 31867640517) (lf 6626913094231054) (lf 31867640517) (lf 31867640517)) (lf 8882986311862476) (lf 221537))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x3659046420d08629a90823905d7b6f88d9575dcdb229a861e35a8e4175cc28229e81a208682de03580ea0b09b0175bca763128e6e39d899a35e866206a9c65711ca7a1bd88de7115d6b3598d95720c9c67205bcf29e865a6f35d6729e8c4a0698e6e2669c65758c152011492b2428929757c78a1f2493b24e9c361b18c05756c6ee1ce5d5732a904e754d05240a4eaf1a9872d002c00a3f88ead720cd3e72049432438a562505d4f03f9d4b23c8219751c2b60a28571750c9ca03f821e0868116059807a01c9d3f1dc9d3b26782b574dcd963069d1b74690553efcffa3ef4f9f4218f9d74cc0620555d2b29a8d6274a43e30c683e174bc6327425d2b3078ca63929c024095d1f29d9d1d749c95a255852570dc90e70d4f0b2438f09748cb5626f80c21bb88961ce5d1f3a08c4e39d5d1b329902f40c902d646ca5a2fd8e21617d90264684ba6175d172968e21744c6c624e5c832438a567205d0f2968e2d742c34e1495d072369ae93c8d0323c85d032fd8a5a38c5cff2439c81737cd8e41bdcde41b5cfb7308d8d73dc26e097804573cca5638c5cef1e38a3173aca2a2075ce70968045738cc4e3a95cdf41c9049736cda63449cd716e8ddd734cd7a723ca763a19c8d733c90a343892d732cb4a3295cc72719c3d704ca0a27e9c11730cfb64125cbf03a80d60115cbb3478d8d6f6cd626f65cb71489cb31659caf3cd8f4741c8f4572acda26fd5ca7018815d3ccd0863cc5ca33168f6d727cd8e6dcdb723cc5c9b70090453f0d0863f0896d3dbcd6e35d8ac1250c9c62504f6b3db8f69725d0923e9d0323e95c932fd88ee2065c8f36e8e71722cd3e2958e29721cd123635abf3599abd720c26a2505c7f26f9c7b2d28d9571dc9b622f8a7d71cc1a66bb5c6f6ad804571acdbe38a5c672388871718c9621ce5c5f2bb83393bdcf6e3bd5c5b28b8e29715c5223ced0523ce5bdf6f79081714cdca3718ac1713c9163718d01712c42666c5c47069886970fc90e70f5c431ba89a570fca522505c3b243894170dc6ba24e5c33235878e2045c2f24389393fdcffa3fd5c2b08b8491709ca761978c4e39e5c233168c662b05c1f36985b23775c1b11f9a11705cc3630f8ac1704c29a0b85c0f0b1818a0b75c0b3fd8ffa3d95c073f99c0342190816ffca5a2fd8e2d6feca6a35a86063905bf729a8d6a18d8e416fcd07241b4fbb3ee8dde41490756fbc47e1655beb4148fb96f6ca6a3689bda390906e41c90896f9cb1a39b4fab3ea906d3bccffa3bc5be33fd8ffa4165bdf4218f556f6cda23775bd70b182e13c2ca521ae893d3aec11e1128c812cec0c63c290623ae4b372ce8b362695bd32ed8c756f3cd7a39c5b7b0c58b3a6de5bab0c5857214f89a62ce9ba9127caaa2ac82361275bbb0c69bb96f2c0720595bc704781556f0c0726ad81556efcae62e047472ba87462e15b430c69b416eecbaa6d05bb73858af2303416b04c8a31058c16200481696eccb1e33e85423978d816ebcafe3525bab02d83716e9ca326ad87e20594f7f3f88f7d6e8cae23019b9f2a68b816e6c1666e5c7e62028a316e4c6fa1df5b8f1bf80456e2c22e6e1c31e1275b8327089a56dfcae22e05b7b02d83756ddcb9e3004ecb4198ec96dcd0864114eab3aa80096dbc44602a83da2a683796dacafa300503f2ee8a31349c31234946e71a588061b94e370c4807e1408345349c4ea0d147ff1ff87de28c482313a9b5d093cd26093882240f4e273898a0638d5b671a586e56d8c0b6269503b1a486b63498f7a40690396d7c31201d83356d6c0aa0dc5b330da836e0089b316d5cb020c484fa0ce5b130c49b116d4ca823c390664004c130c48c116d3d0623c25b4b0c480862c183416d1cb1a2e05b4304783dd6cfc69a02b88622cb870d6cecba22e98a316cdcb9e31d5b332a683d96cbc6960218b061b74ee33988ea13acc6960218b061b848233ac8ee1205c82228088156cac7962065b271bf89ca1df5b230c480862c1833d6c7c0760555b1b2ef81360f75b1733d849d6c4cb0233d849e0058345304c49212580162a38345302cc0a2a28c116c3c30e02584160d54ee74218ee56accaea2df551b2bd8e21541d5066aa550b0248b0e0d555076ab8c8e6ac54bb04a83e32ea83e152bd04e4148f5d2e3cb8e52b950a2d3950552dd0563e3d0323e34b8f2e394ba2d294b52e3cb522d595192e2cb8e2a18b896baca726ba58570c283060c398551d6c44a6c347471d687462695b0f2ed8c796c2c4a22aa83e16c1dad20bb9b030b180451e0c6fa1bf83791ddc78225e87756bfce5e3a85afb2ec8bae28c5af73fa8fb741c8fb56bcc2c604e4fab41c8fe91f0c78a1f04eb73ad8fa96bbca721bd878e23388696bac6f621c5ae71e3880d320cbb60f84c7f3208a9a31f5ae335e866d6b7cd7e2b05adb04c83dd6b5cb0a2e68c2d6b4c28e0b082ed6b3c45e0de5acb2b98b7d6b1cbea2fe8ac16b0c5ae4f65abf11f8521135c47e16a84d56aec2b603e85716adc11a0488a31) (ReplayFast.packedGroup 6 0x7e1cc1e3925f8304a8045400c12a4005f7f2b88e257dec1be21d5b6b2ea9b697ddcdb21898e417dcccf63545f6f04783d97dacc527d9c8d221b5f631a78a317d7cc4a2195f5b3489cd57d5c9a20bb5e9b1899e997d4c12a0f65f4f01d83457d2cb6a2dd8ac17d1cb9e2b05cd73699cd52a0ca823df86ad60ed9da24898397d0dc3a70b8e220999f3f2bd86dd7cec2c606c82dd7cdc16e0b75f331c389a5777ddde2495f2f3698fd57cacfd24165f2709e9caa35a8fca4235f232a78d4933cccf23525f1f2fd8bee1b75f1b04581557c5c6f62195f1303782860ad5f0f2d38d997c2c9ea1f25f073359de72fb9de57c0c78a3f55eff25f89a20ad5efb2fd88ee33946db01e86d97bdca2a2065ef31bb950978fca3a26a88a61a99e3d7bbc6e22bd88197bac1ae06d8045391c0aa3915ee72d59d696b9c8d26b95ee32c19b657b7cfa63fc5edb22095097b5c6f623f5ed31dc86a224a41c31bd81c17b3cb9e3015ecb1a88d0670b5ec726688757b0c65a0b85ebf2fd88e62038a2638c5ebb73e892d7adc07a1b75e7f79f90917acc83672588457abc1160575eab26882e179ac8da79a5ea7289881d7a8cd7a1968e7d7a4cd627a45e9f76b8a317a6cc1e38f5e9725a8d8d7a4cc1a2115e8f01b80622055e8b01c81557a1dac61e4880d122cd721228d017a0c9ea2115e7f3e9832979ecda279dcd622115e23242877e1dd86ea1a88fc63ed89250a4c2927885e7336c9e6f3588e41217dafa21787a179ac6f621a5e671e58811798c6ee20e5e5f2bc8c01796c1022de821e086877601e9e570458165794c07a0595af76bd8925793cdf628c5e4b3f88d95791c2e62688a2e39f5e433cc9abd774ca3a3479dd178fc92a3ed9e3b3fa8a7d78dceb640d5e330a3804578bcd623688e4178aca2a21d5e2719982e9788c48608e5e1f2bf86dd786dcc22495e171e38865356c6ee20f4d4f3568a8e3535e131e28839774ca7e6bd892d772c28e08e5d6f6be8c79759c65275945831608fd5002c00a2a05d670d7847574bc11e0594ed33aa8ed1719cbb60f75b6f0218b060d15b3336e8e716c2cb4a3665b0736e8e6d6b3ddea39b550b1e28835421dc2e41cc0821b750671e38869418cc1e18c8e493e5c6f61db4067019806e24f429f0a780a626947bf1ef88363e78f9524ec90e24e50532909dc9413dd6675b503b2b69039410ca7a6c150332729dd1408cd6a74b501b0c79b09404ca7271950070c69b31400c31a6db4ffb0e29509391c3166b343570c283550f2c30e0f246af1a486ad1acc6921ac46b71a486b520eca6620e492f242892d249c90a2494a7f2988a7d390ca6a39042d729b82d538fca6a391484729a8e3d210ca66211483f299884120dca6620d432b299883d0c1c3060ca49f73fe89f53f4cffa3f44f933fe8f913b6d0423b64fdb4198fd93ddd0663dd4ed74198ed53c5d0323c54fcb4148fc93f8d0524134f2f4148f2d3f3d0723f34f9b41c8f993cad0723ca4fd74218fd53d0d0863d04f1f4218f1d3d4cf524084fdf3d490113e0cf523e04ecf3f88ecd3b0cfe23b04edf4068edd3aad0623aa4a834018a813f6d0022a049f73f789f53f5cfd627d4fcf3f689f525bcfce25b4fcb3f2896d3f4cfd225b4fc73f1896d0d6c30a0d65c772989c75783c0326e15c372708a5270d5e0b0a082e1392ca6a3925d132959d116f9ca766f95d932729d91747cdba7475bd729e9bd570ac31e70a5b5b0c59b593aec31a3ae54bb0c694b96c5c31e6c55b131399b111e0c3161e0475b2cc8759320c31a32043470c483450d0c3120d046d71a586d51b8c6961b84d032458d016b6c31a6b6423b24682390cec3120ce433f0c4833d0cdc3120cd43770c583750dec3160de43d30c683d10dcc3160dc436f0c5836d0dac3160da494b243894924fc90e24f494724389451e8c69e1e846db1a586d91b7c6961b7486b29c88691c3c69a1c343d70c683d50f7c31a0f743db0c683d921bca7221b486729c886521cca7221c487729c887539fca7639f4e6f29d8e6d39dca7639d44a30c784a1126c31e12644930c78491125c31e12542eb29e82e90b7ca7a0b742e329e82e139cca7639c4e7b29d8e79734c6427345c4f35b9c4d6c6c31a6c65ad329e9ad1781c27e0ad42ef29e82ed780c6fa2695dff1bd88de1df5dfb70380450b9ca7a0b95df77268d8d77cca9e2e05def2908da23589dc9744c90e34d9d116f9cd766f95deb34d8d2a7055de72f88f6d778cb1e2e15d5329c86f62695c0f29e9c0d5b1c9225b14f8b7548f89777dcc23645ddb06281960115dd71dd87722b98b222e05dd323c80fe0ad899e1df5dcb26e9dc9773cd663635dcb7378ddd771d04a3615dc32239d5952bd4ae19f5dbf22f8ca5717c3127175dbb3da867d76ddbde19f5db326f8b563655daf3708dbe2b05dab235880d769ca0a28b8e31768cf5e767d0523e25d9b2fb8be22b05d9723c9d41764c28203f82b5763cdba1979d1d762c2b6761c4ee1755d8334b8d3a7055d7f)) (q (ReplayFast.packedGroup 6 0x191a04d878cc2638f52031bb888e20e51ff48091fe01161df33d8499876c06207e9ead310cc421c088656bcc1b26bc5e9f2969e9d875c9b62238a7d874c22a0498045873c9b6872ca4229f5e9b36c9e99871c29a18f82e9364cd662d58d91870d0924258fa63fd88362548a7d86fc9c603a82660ad61bb26d88be42061b75df987a10199ad86ccbaa86bcafa30155772d38b4a55d61ab01d8165869d1322d29101868d02e3fc619f2958a5a6d9619b1c48b7d865caf62bf8e2585ad4222d3931178ec8a678e55474c98b4a4c4553f5518b4a54f56fb85a838e0e196f985ae16a5bd619362683fe5e7618f62583fe5e65f6f2c084fa354595b66a98b762283e664e586f2ed9f6d5edd9aa5e383fe62257772968bfa38b57735dc98ae0fa97ad5dcc3f20f997555dad9565dc83fe61a575308b84a156cd77656c976a0fb975156cc3fa56c57775ed98b60fa99595d6d75a0fc83fe61b575b5dd83e65d6618b26e88b27f061870e19879860c03a007816585ed23a2d291e5859d92e61f83e6667615761f99c2100999d83dc06a723cafa0cf58530e1987d486d21a61491ea22c91d9614c8be2299209486d236479889248655bb112836d56dcb020ce55b31019865529d4a63a1868d54dc01a055551b2ed9b41534ca5634d951a70b54a715b94a6859a0f672385d23a18dba39d8c16357898a7348a7685594d22ed83de85f94da00480323138c6e2958e1a09c953662684b612e985154dd53656d95ba86095b1534dc8e174856e7348e8685594a683d936a534954e85bc32662654db6c68bb6535dada28c54d3672858665254a715ba17a859a0f672385d23a18dba39d8c1635d8d5e2689cd285b8c4e31b8c5a67285164db861a161a18652994d253694d6860cb4e226a181861dbd60ba83de39198e5860c9ba7468d957efdfbe365616f0dba16d63dd8f60fb985985fcbb60f5617b83d85d27238e8615ba15611f989a0c9930985dd26285cc2f64b4616f672851663e616b0e29859859dcd2174a0f6858d3ba4f8847e4e360f773485d23a1a0f666661430af9abe186a141857d92666383ee61d615b00c8271855c9a225f833601a807e0ad61536ada0be055614f5de83ea61d614b2be8339851c07209c61433cd8f461634e472cc8e452c7cb1e360613f2958bee34d8e2184ecb7a7e7613728f8a7d84cca3e22c8a7d84bca3e2298a7d277c9de3f2612b06e81b2011612701e9ead848cce62148cd5847c3160c483bd846c07e2525faf2829fae25161172d0a08d844c07e021893d843ca8a31e610b03b83be01d821d841c6ba80460bb38ba0ba38a61032398bf633955cf2f58bda57360ff33da0fb2bc8d4983dc49633f8cfa39c60f323c8b7a1df60ef0d98b3d83ac8f26cb60e73688d8e7268845838ddae33c60df3138e7a39d897e35d8a0624f9c3a2bf9c51836cb360de4297267829621aa0d71e68045834c87221b899e28a82ed3c2c9c23c260cf2e987a1832c9c21df60c72a68b7d830ce8a193868d82fc07201e893d82de07282d60bb36e9de66b343630d8846582dddda82ce0720ba82e60a59b0169fcc2669f60af3db8e7982ac18e0668045036c0ee0368045829c0767f360a304581c5728ce727288e75827db6e0ef5f0b37681427c2609b040821978ec6a628e87c23e69e39825cdb24206093289880d823c9822678779822c8ea1dd60872038a2664660831c1819e21a607f2aa8d5181ec5b66856013040a01181dcd625b95fa709e9fa581cc2c20a382e181bc8f20875dcb0b09dc981ac2be16e8da672c6067186827a6af82be3cf8ef20b560632d7a05f0318ec24035e5b23c9e59816c2c228c60571e28329814ca2639d5e330a59e31813c1a20b95cb311f861a72c9abd7e8cd667e8603736ea035812cd6635893c1811c64606882e97cadf2a36560431938e7180fc6460ba603b3138cd580dce2a1a09c8d80ccda62f48de16afc27a6af602f2aa8c0580ac7a228c5abf1869abd809ca42737602318583c6659601f11583d1806cbde37860171e28f9e0ca60132de88f21dd5cdf3449cdd803e00e804992a0ff9765804c3e60fa977d803d87a5d383f2618600b0f983ee66b60072a78d51800d9b65e683f26515fff01f9ffb2c08345530dffa530863a18994dd530d4c218a957d7fedff618786365315ff718b861618c94f57fcc0826d95fef06a82197fadc9a36547677018a7d1d3c7661d389a57f9cb222c789a57f7dfde21a5fe328e892d7f7c4622195fdb730892d7dfcae67df5fd70f999497f4cd6a420d08229f5fcf2be83457f2ca7a29d86715b9ca3a7ae56e326c8d1e2919eb9375d6e237596e57f1c6a624a5df73448e433689df63905fc33639fbf6f88a7d7eecd6235995f57edc0120f65fb326c8d0e2929eb97ebc9820b85cdf7379cd97eacd6a7155fa73599d76187847e715dc564235fa377d9d757e7c6f6236877d7e6cc4e39e5ae72fd9ae57e5cc4e39d50834208fe57e4ca5a2fd880d7e3dede20f5f8b3438d8d) (ReplayFast.packedGroup 6 0x2d595458d9ca762438a5636e9ab58d8d0c20be9129781c9c60969e05887c87e2299451786d1220be90bd69dc9b27865a2b886a21d613da2a61384be69d635f0ec8756022635b25c898e0ad63576259a020fb99458d4d79a24897418d3d9d60fe99318d2ca8a2a68b858d1c27e08e6343668988210099d58cfc28602e633b2389fed8cde14a0ce8b023884c3b6c684723148c3a1e862d366899b6248982d74ec97a74e577303fa2d25dc54eb17d94e98ccc77e1dc8aea6d9632f0278062042632b36e8c4e8c9ce8239b632327282b604185718c7c9b272e631b8b98db216a847e8c5d08a3d185958c4c90a2918fcd74dd11644680450b4d0e24378045034cd6274d40cf3588f9e0b4a2f5000c0ce00080d1362cd8a2558d99845cc527c55f0f4119c028b95c973929c968155d1b34789b22d39d1a7c35e1b7868d997cbc2be7cb5c9f3599c9e6af516b26c8d0e2498d9a1a8a115459d16645a80458c3c28603882b573ec9be29186a63479cf98c2cd6236c8c1a7ac42d30b488398c1c5fa17b93c18c0c29a19482e98bfc1aa31b8871826c8f282662fb16b867d8bdca6a7008fc2278c9e279b62f328a82dd7f1ca467f154eb17b85fa53a60e7358a0e581dc9ba81d614311fa14172cc2be72c60373a1a03571ec9b671e5ebf2969ebd774c9ba7745b0b26d9b09883c6068835b472b99b45418cd6a41862ef0a382dd8a4ca3a8a445932bf85918bacda26fe55bb2cc95b96bcc79a6bc61ab047a1a97b0c29a7b05fff1429ffd744c9c274462e736c85fa79b60d721c886e1c1a0d58b8dc7622f8ff240b8ca98b7cd7635b9c527058e756e0c90e6e062db3439cfb73e89258b5c88e1bb8835217ca3204b885d029c0a61d2870d1efc78a1ef62cf1e2920180cc5b280c62bf21d88f5469c6961a68aa22a489c28af519b8b3919a34391a58b4caa22a48b868ab8b818b3cd1e344922d3eecd223ee62cb26a8a4a3438fbb3ee892d8b1d08a8b0dbf237662bf1db87720408b816aacd0e6aa629f23aa29d8aec6962ad8a92271893e70b826a35262b704197718accd628254c7731d88758aaca2e38b58c344aa2a68aa80fe6308e8e3a1913244e91024528d6222f89ba71f90464169c023fd8a7e2759bf615690e1630e2a68aa80fa2a485662a880fe2e1a2b6630a2b22ad8a92354913a436911a3479aa9630cab62a485668aaa2a603e8aa203f8b86432801e0d0a2b635486967be913a44090da446910a34783261a998c18adc69629589c60aa893d8aac56e8aa618b28fa1898ace1a644e617b85e92358aae2a60078aa22a4802e432a2aa15983428ab8b8648c855a0dd62af23ca29d8aad0ca0078aa22a4802e2e0855a0dd85660d092315dcc6961a689ca1de576b5dc97698a9d12a0bd90a18a8c01e00e8156059921723b9f910c8c32256c84025d651fb29d89121a691df35e9215476d1da22088a647751db47e888e4765f931a5869e7e4629f1a5869a8a6c0fe27287715bec8e25be58f31a5869e2968bf620756fb1a7869a7d752335be9716622838263c52170a289a547dd21647d86a648c6297064879a21a629326a8a7d164c9361b8458f16489f2163601f2c68bae2b05c0704aa01d5b0ca7e7018e3d59fd69a5b0842659f568b5a9968a0f996998a2c022055622b1598dd55afd6a65a284025af46e701e8af61b94dd73759ff789996a65a283e6100969a6ee96bd5aacc4630e8ac1560c7ea6cb4dd715a96aa29d84fa560833e2bea22a5028e9a375558313d806a26589760ad54c329d8a7a53095828a29ff618895dd8a3c00e00481c98a2ca7629e95827fd94c253a4ffb04783e10c2c30a3fe628708181558a0c31a0f78aae011627f006816588ae22a5a9627b01d9c8d89dca8a0cf622b28489fa5af8e32100a22989cc11e0f4626f2bba21701d833d5aac6765aa855688556ab5aa867629d8a7a155866989acb260db626759e968a0ff96a578ec9be78e62632bb83b688dc06a0cf43ab0eaa235897c0c63b08f05896ca9a301625713e8e29894c2f64ff624f2c996b5892d3ae4f5861e51d62472cc83755adccc66df56735a296720e396b5890cb260dd623f0dd846d885ca7629ea21688fa20e881e206540623f8858a7629e94e257ca23b18a95d588dcb2688cc0a20dd622f2cc836d88ac4fa5a261f302a8369581c63a581568f5a396720e09689560ca7629e94c2533a1f2560622702883715b7c0a20da54bf2c98371375cdd65b754ab5a296b60e1968d160c58252f862e554458318e863252a457f15f8581888c9b658b621f4ba82fe493621b0bc82fa49e621729ea216537c61218185fa537621729d8a7a88595de17d94e9885ca7629e85ee18094f5884c2fa4c8620f18d861e53b620b024a1e9881c61a58162032cc837187fca763a84b0b2c28b5d87ec1ce05661f719d8ea187cc61a56461ef187862a52a61eb2c48355530ca7629e94c1879cb5e3f7cfde3c4451f2cc9b59146c51e25a85193e0c12a11183d93b1cf823b1604f))) (q (q (ReplayFast.packedGroup 6 0x927cbaa6b6644b359a50990dc5be378623b23a86ba204601b03b8209784e3da3f94d4378489292f2cb4e8fa8d421bba49e3428bc955dc09e011516b88e834b886834a92f908a3ed82fa55d916a09aa43545ae4be4238fe24229bf23ed856a4c885564ec9ee650789ca03f82b6806943a3c294662929169806cda28064d4326fa4490d2e5520be93b2521834a51989b22928d0e773904a6fc9c1e4f6434b0bea55650e827a1808d660b39e1a8d8957615a89c609a8f0a4c89c3e5078d4234c9ee64118f32149834e4d59c224f685b23698349955c6020bea55619fa55b16c93d9955c2fa55d82ce68a856a4c88a4e09e86023d58f5a3d78ee66fc8fe27b9941e4f682be80c82d651e816e7535ee726f9ee50d2c2be09e8ee63cc8f420b58526166816e0d283c211b65531559575953c0520c15eef7bb881189dc076047a2760f6654b235a29590dc23e90d9465951cd0e707654323b881594fca920115ce335e8656738653b1e388d62065a771a89a757e2c9b27e246cb00982c9022c10208740671b2806682fa1120225ef321f9ef194ddc2292e6437292a43593dcb56362608b1ae80fe822557793d82fa55d948194bc892329557755d82fa94b65332618a3194bd3da93fe06a4ec55770be957693f652b52b8d8993fc5c651993da29285f693e9cd955dd5761718d1293fa52a88688ee15782fa4f6932217d94ae3628b422d5941e1aea52303f877555dc5c634486763a99576353a52155de4fe19da52a17182fa51ea21a271855e55d9c361ae80fe23a9dd555dcea62e295761779a6194ac2fa50e64cb9329075949ca4a70765231779a6d947c78e900651b045821d944cd4e2898a0633c86ce94465172898a0670d86ba33ca5132bc880d943ca42942c9ba7f06507313a4b9940cd1e3625e373299e3620f64ff93d82fa4f6948217d85b23698a4e8e3a4fb76e907d6ebc93e6eb9c3993dc2fa4e15aeb23c8c4a6ba86f6064819e1dc86ca0115e972569e9588ec2fa520602f2d289be3f88d9a2589c7d784c6a21dd5da308fa321405c8827844c3318da2392f3dda21cb4bcb2f28bce4058c3159bc9b2291892556ac28680b55a756a8c4a31395a556ad66e31b95a993cd79e5c781d25fe5e0335f9e011b5caf61b564ef3a0904d93acdba3a0a32a1988e71939c5f68be64e352b9d698ccc6f6237a331937e2e66f7dbde8be601b29385ca80664db2939c1d935cd3a34b8ac1934cbc675564cf6f98b7d777c9b27774eaf22a8ead932cfe2931cb4e36264c32ef87a192fc61278b5e973f89e956e3c69a6e35ecb30595093b2ceca3af4d9b3f89d9e3669eca1cb64bb35e865639f64b735e8e6d92ccb7a33664af2b88b7d8f3ca4e8f34b3b0c280922ce64ab3438ddd929cd3a34b9c21738ce727388e7d928cd3670e649f2d288aa329649b1959d1d8e1c88605ea385925c1021df6403312a401924caba352558b18285f6562648f188959d922c0769015f232a19f21921ca922ad8d49920cb360dd63732a88ab6360a37191fca922a88b7d91edfe62df4c772a8869a2ab869e31d64771de8cca1dc64732a58aa62e0646f26c9eb91ebca6e0af8da61eb606f03fa06d7b8c0867b8646b2d399f9919e1961b564633588db218a9d7d6e7ca8a6e7645f13da45b01f8341915c8de7fb645311394b9913c07e7f3644b22a9d557facd6279b8b4e7fa64470da836e02c8b35910cbda050979190fc1360f6602f1bf9b81588ca8e80b55f76c68a311f3cbaa0f747c71f189d21f355db576862a18695f5576d62218d95d98fece868fe643b3228b4e54f643726c9ccd212c84a28c63b728c9afa8ed62c7368a2c590cca8a2aa8d456d9c07a6d962c78b19e2d90bc97628c642b29d9b1a0478a3237283dd909c35e119642333da3c1907caf22bd89497cbca6e7cb565f26c89be597641b1e28882309a1c239264171bf877d904cbaa0f5640f220a135902c11e05764072c0834177dcd6277d6403238886d8ffc70621d63fb36e8e2d8fdcc528fcc1aa21b63ef29c86f66e063eb2d58a461a99a758f9c12a11d63e30f199498f7c9ba28f8d1e6bd63bb8ee906930bd01630b63db3d085998f5c62642063cf369a3cd8f4cd0e6bd63cf16fa019845c8da84563cb22d90817b5c77a7b587758f1cda242047af6fc8fb629389b234389261eba3116bdc8a61a99af629f63c32c08d498efc86e21d86f624163bb7009e2d8edcc6e1e847af1eb8dd97c2dbf23e68a4e2f79f098ecc8b684d607f2a2a07d4acc8a64ac63af347892d8eacb421df63a719294a58e8c5b68e7c3c6166639b38c893b27089398e5cb0238c639318aa095577c0660ad4f6317c8c2219f8ca640b8f614a4cb4a2d3929153ac60217d95dd537d4de53a94f58e3c5c63448ddd8e2cc228e19e363286387308a055755dd563654bcf2f38bca3f663832d98b72714637f623a00a64f637b3598d6257c63770f78a8a0d163731a68912269636f2f68ca18dae21e220941585ad0a20bf9129551e16a) (ReplayFast.packedGroup 6 0x41190561ba86ee1bc8f3240b945295c8bca4d5943a235a2fd24bc07e0cd48430be86c60028b561c48e8221093862c5892e67e4b172958a5a519943a347a3e924bce8236e9be62e18bee2b98e21210c6c636e8e8241382fa0028b5626f82ce720a36278693da51985f62109a7a155866293a8c4e7c1484351486ee3a08dba1c49be62e18ae6646943a939a21e1a98bcd122c48a6b18e3120bc0fe2dea11e27280fe826a06e83c81166e3419b03f88f2752821e063819a7589d411aae3320649aed019c9ca0998065148c31e0c58549002c6c629b9fda03f89ca0be93da0af85f600294863588db28b9908a42390964268fe23bc8f6a14893b209ea31a0b59386720946624289b23f28d961ba8b4277f877e51488ea20ba31250e4523155938616a867d002dfda0be93da1b182ce8d89e1a21093b224b94667279386002943a23a8a5a6b093da21093b224b9466727938626c8d6617d89ca03f86c6148899e1df867e2d09e4a3d7452336e89ca03f82b615a84fe13b932238a8e8251e84832d3a4e1002dac2002417715f8521002c2ce8d89e1a24b946626c88424ec8d664f685f61b1800a268a4ea51e867e3d78fe23658b4e15aa211002d46629187a626c890a359827a449911e17d82be27280fe29b82b608f82627aea3323428d16514878a19f8f563d68ee63cc8fc23f58fb60b585221498b160268db624a817612086aa002492f21093b24f685f61b19c824e185aa6af8f323d5867d210c6c636e93da17d82be0a2855e1558d7a4c8938616a884250e892e5198d1e73c947a3a085d66ff492f36e8a76272890e7449c368228d2a7f98b82705a325210c0fe272828a0ad823e15593861579322210946626c8d1e5b88a4624b9cf225a8fb251e8ee623c8eea0b5484335e828a36e8a7627280fe2439e0686f9b8275486ea6e394528d9878a19f8f563e79eca20e88422218c168c994797b2c16e05e820e4d5887a7b2a4b988ec20a087816e21e8839727c9b23479c9d81ac8f293aa49615c54eb18494e97f6c2fa5075ddf3a08c4e2fd88ee3375d3f170938573ccb4e94a5ccf2d38ca5730c6f68bf5b0b34aa5356bacd3e73c44f364684f26ff516b3a08dba6464eeb05b82191eac1aa31490111c5cb4e7f68d891b1d16a50287aa3438a4a45aa4be1b194021c593ee71d87af3fb8fe26c2471734380fe1c59d3e4e7471727289b23438a4a0a2855e0ad930e08fa4c67309ccd1b1c6c692f87aa45a9aea4fb87164dc87ae4e78eea2d5855e4c34eeb3ba93c51c5cd0e2928a6e155939e09e8d661c58b566fac56a4c3471726c890a3619dde411905a3f08ff61c58a7d3bac9b23438a4a6fa8eea4128fea361a1d64fd878e25a9cd6358a4025035cd70af816e06a82d618893416facda62929bf216f8ddd6bae4be45a87aa26c8d0e29280fe2729cd64e7828a15582b64dc823e7339bea41d9ae9735cd0e74f47ab45a93fa1b1a23a1ea916a92f940226e8a427358fee3f8a06a4e78d6671e93ed88ec8ea88e606b155855e4dc930e344a4c5735ca7e71d887a88e93ed1eac6c623ba23a735916a92f939e4fb87aa4dca06a4f147ab4e78d6629089ba15aa55e4c390464168f327008ff695c87aa87593424fd81aa947623b3c2826609a9c36822a23a2b9a491735c28a86f855e15586c623b916a92f90f24dc930e2908d1288e93ee93d9cd6412623b2718a522438f0a1ae80fe945825a1dc89926e39ab61e5a23969ddd3a69d87718f4d4022d3930d1ead39e72a940d1ccc6ee21f87311b1e4be1b1916a1ea93f24fea3d24e78d0e03f9d3f3599d3d1eac6c645a93f245a85564dc93fa1ea93c58f4ca4226e93fa8f493ed1b1c6c692f656f02a83751b1e56e45a89ba29093f24dc8d121b1940222c8a7e3fa9cd76fc9aeb73593c51b1cd1227190fa43c8a4226e86c64e78d66773a50a41188a62209c024fb93f672a80fe6ba940d1b1d0fa43c8a4226e828a86f86c64168ff629f887a22988824fb93f675380fe1bda296067893378180451b1c9c6157930e0a2a1be34490fa43c890e3628d8e93d8b4235893ee50388f203f903229d877e1dd9e061be9b8e1b189327149ab681b656f95b916a92f93f250089ba290856a1559d7b22c930e4e78a7e2d38d6675e657309e862e742656f45aa4be4fc90f243e89ba29089c6155a55e4e790464169c023fd9caa29f940e22988824fb93f603f9aeb7819ae995acaf62bc9c2d959cd1277365637b9956d7b6deda4fd655f15a855609a930e4e79d6a7b98b4240c93ed955c17a78dcc2278d6497266897e2dea495954cf0a13f9c3592fd16a4ff50672359065568c6225685fb306a88697cbcb4a2d59569586cb564c356132a68c01582d60a22f888e586560b582889a5845d3f2728a4226e9fb28b6a50a08f86a221e9d3d1ebc90a3448a4226e8a6e1eb47ab2428d1229089ba1ea566f4238fe23614fbf03e821d1ebcd6609e9dce942a2da41187163f047ab73687ae41a907a3fa9f2e3ef8a7e1ea966d)) (q (ReplayFast.packedGroup 6 0x1afc89a58a419b02686c623b9f9220b957a03f89ca0668572804a09a2dea0f23efa11e1b086be1f8903226189921be86fe8749e9d18bc9ca29b93724e793fa4ff8d1e09e8d6626c8a3a7ae9e2208f8b4269d419b55e89ca03f9d4a1b1809a20b88ee7e4800a29b9b724e790f226c827a066934218b8c2e50389e26fa4c2f36e8e8213c482f072809a00286c60a2957a03f89ca15582b608f89f220b93fd27cc5d669e41cb026800a1b189c6072957a03fa29e23a9c361ae9dd643c9205072c6c6720809a072957a8418571072c00a02686c629688ee2fd828a86f89c655e80fe1ae9e061dc880e1e590f26e3409b026800a4ff40cf263828671b409b00293f240880ce026800a8f793f9033c00a4fc81ca27186c6295809a00288a628f9022413a37a26e8a7e3fb8fe23f99c023cc8ee6503939e43d90ee18d9bf609e9dce392852627c89ea36b8daa80b8d1a2c482d60338fda10b8c2d413c9ba28f809a2298a7e00286c60728fee36e8fe22718a561c489ba4e78d667739c7a34194023a09f41408c00a40893713ceddbe4e741cb00293f228f800a02686c615781ca5038d6222989ba29f8fee3f8961a36541cb29589c60a2890e29d8d7a47e89a61ba8f3a4fc89ba2298a3e29f81ca3fb4f3b36e89c629587122d28b5645d956a3a09ace7d041cb2718d99026c00a4ff8f3a002957a4fc8a3e0b39022026959a072800a8de89ba50088b229f8fee3f8955d072c9ca03f88f215ca0128268b7a84e8fbe04590326c986e67fc81ca3368b0611783bd20bd3fa5039372347a075026c00a4fc800a566902220b904e0df8a3e8de89ba50088b229f8fe63fb8f327008fe2503939e4dc90f643b827a18d90626fd9dce8bd85263928dae36a8d1a026a1ea2c49b51413d022566904e20bc6c6295806603f9e0620b8571566c00a4fc855e002959a28f89ba503a3d25008d6222c9fbd566c0fe272800a503959a4f155c328fa419566cd6228f89ba8e49cd6918557b00293ed3cec00a4ff800a3ce80fe4fb4f3b3ce95791c5c9ba28e8d1e1c5557b00293f1557d3728c793f93ced02255e8f3a1578a3e26e902200294024e7937222c8a7e3f98f326af93c53ced0223ce957a413c00a28f89ba75e94013ced02255e8a3e0028f3a4139022002940222c89ca751823e002955e7749371557c00a4fe504f26e95c2557963658b904e3478a7e6f8a4c53cec28a271902229d8d7a24389a61ba957a1b18dba00293ee7548a3e26e94024fd88b229f8fe63e78f3a8e1934155ec00a1b182ce55e855e81a93ed55ed57a144857155ec6c626e800a7b2959a4e786c63a089ba36e800a35ea49a39b96d630595e62729d4608f963a28f89ba2209dd229f957a3f9817a805563b00293f5579ca3e5659eda58a559b3a08a3e36e95e635ea49a39b96d65668c1658e9edb05e88828159ede29f5ecb1b1800a0b3939e78189c6295890e3a08dba29d8d7a47e8e6e39c96d630d852a7a180360b2a0297a1cdba3a0a13e77a9c4e705502300290224ff5e1f36c89696e0dd7e359827a26f800a29b8b567b990467ca8f321bba57258fa33a56750236e089be002856a40893f2229a1363fb8fe276fdee64c35023155939d278d0223cc89e241186ea8ea9d69760cb4e75a5d7f15a9565752c27e09582b56f9cc1a4fd5b830029b8250086c66dc89b24fc93fe22ca1363fb8fe26f9856a8f45be700285564e78d6626c8d956e0c6c60029b7226c9b825038d626f95cd72d088827e793f56f9db7229b93ee15593f24ff93c64e78a460af8db28e4827a75d888242290964fda3123bc9cd61e19e696e0c6c600282ce7209b8225f899a4fb80fe23c877e1dc9efe2db9ff16e0c55693a5b7372093f969ecdba3a09bfd5d4cdba3a0916a7608e6d5b8c13e88e56d736ea4ed590dab6059562736e8e8284f911d481ca5a23a810270d86ba34a87762da9e867d2512770e894a2709b2d447e2de39c504f22f88b2589459b3d185993d4c88e5904f3b92e8c1631b9ed93c4c9c67c4893e1b4804536dc0522b5830508bc22e01f82711bcc6a6481400b1bc800a36d82fa51e856a4e1855e4ec8d6671f90463cc9abe4f6459302085913bacd6671f49e33588f3e3ce8fd242389e136dc2fa1bc8db63ba856a4f693864ec9fa65214eeb36d82fa1bc80fa1b1800a26f8a6e0b38dba3a0a4ea4138d5e35b9efe5d4856a4f693864ec945209e9abe11f86ee3cf96d63f44db715786f1345c4563364bcf3d48f112f2cb4a76f4b1724f9e1e70e46f31bca211033c9be1bb80cd1bcc6f20028b5626f82fa521a4624f6496b3589d7d210cd6675a9b7295c46f30be86c629d800a2d589be0b388428d89e1a4f6947a0af85f61bc938616a8b1673c867e3418d1e3d58f5e5198ee63cc8fe2767890e2719abe71f9c2e70ea02e4ec8d5e25a89621a88082096887a224828a26982d61cd94521c1816e02f80468d9820d1bcc6c6449911e51e8e3a2d589be29b9c82519890a15593b209e8d6675a9f2a) (ReplayFast.packedGroup 6 0x56f445b4e3855a0a0864e0b88a2e52993924e1936a290856e4c09eca4e28e8a3f6845a78893357b2c9ba760905a3fd8a7e232889a49681a64df5be326e8b4a71d9be23615ec741d8fe27e25ebb0c4a53e0d05e4f01a9e4b2bb8341788c34e185991d77acf4616355c704a83d1116c55a571856e1165dd7246890e09c5aa73879e4d116c0aa391828229e83760da8b26811845a06f8ce233582e21a38a222cd89ca23e8bf617955c702a855a391828229e9dea811845a06f82e2288856e0dd8b262cd89ca240953e6a99dd64e2553f90e953e2d595c577ac0aa156856e0da5dd767e8c9667a55df27182665775dbf33d849575fc1520875d7b0a09c0e0b7821a0b09cbd0b5c2be09e861a0b55cff36e8e826f3450b142a459031c08e01381d20315b532b18b0e1ca8c9a2d74f0f2b3830a1ab8f763c35b476d49b4573bc3d68f983dd735c9c673f5cc31878969724cbba0f75c6f11fa0796e0c5b611f8326627564f3e79c025935b7313ea4056d4db525e483fe86d5b5310084065df5b47623974e102a1b56c9cb367cc4ed32ee83d5091ced20914f972338f956b7ca6628f9f016b3c60e7e15a7719d80095b9cd6695c565f35e8e7d593c83e0ca89627a0564b26782dd58fcc5234649e727982d558ec2820ba56371c986ad58cc1ce36b9632231964d58bc9ba809562b714a53553aca421ce54df53a94dd364c9be3644fdb1928fd9586c9aa7f847af26a87ad57ac9ba59755e726b9fc5567c1fa8cb559b272a30d55eccba6d1556b0b0a2ed2efcbbe90f556726f9e49558c8a2329555f243a15154eca567d042970a382954a9c9b25b9529f29a9f25293ca4e80c51fb7b18e79472c7922f051773348cc620550f72fc8ce53eeca4226a8fb9355caf235550ef1a78696207504f246891612650332618869408c70221a49e31e3a3fd1afc6be27896351afc8be1af4fdb3a29f95264c9ba2644fbf2379cc13deca427364f531e58139122c48a34b8ac234e84893cec9127d84f130fc99491cdcc4a1cd4daf36b929e23296353b9cdba3a08e6e3128c3e29d890e2719dea269802a1c34c9f2d28c9d36bc8c222f92a536acbf6239880d366cc4a3a94d1b06a8aff23589f31e3886d273cd1e773499328ea3ad249cede3de47af28e89251cfc78e94c88751cecda62f5a4351cdc78e7d9471729c9ced1b4c6d224f46ff1e39f691b1c0c21ce46ab1e388ce7c542771e388d27d7419b2389f5d026cb621dd400b00293fe1aa871609d80fa1bf819a1c486c6026800a1cd940222f9372346930d1cdc0ea29688ee2fd882e2058a261b88afe1758e311c5c27603e86fe15c82760aa86c6002809a066827603e89c624380be26f8a5a70f893e34186961a887ae1aa882e7cb8d8a1cd90561ba8f8e1cf887a22f89e220691ce29c8bea1c5482f2969c911aac27603e86fe0668712026800a08186aa2e29f2e26447af1a887ae586873726f8d8a52d87351ebc7921e38a0e1a5890e1ba86ee47287151aac27603e86a909dc00a4ff827627c882e1bf819a002940222f93fa4e7937228e8d1e912427727c87ae20b86fe06686c60268a5a0028a6e2719e0609d826636b90fa43c89ce235878e82080460538da9273c9be29b939e50093f609e8d662d286ee3669f2a3fb89ce71d4daf22f940136ac192083427778189c62969d3a6ae9c3e24f8276341869636a90f236ba54a3c44daf26f939e50093f63598b4a1bb9fc22739f2936ac9c624f869621e88be27891ce8a58f1127cc55e1ebc6fe1eb8571278c8be3d447af02689e2235887a20b86fe06686c6296800a27c87ae4dc8d1b4fe8c2f347a2926f8a4f51ebd56a55887ae54e49f37cb89c650093f680b86ee3e88fee9559c764d089d28b58c1630681ca50349e3002819a20b86fe0269f2e27847af34787ae8a449e31c48b8a0878993054930e50093720cd88be0c998c520bc6aa002809a23b821a05b86fe157939e4dca0664f147170a289c61b389a635c9add1aac6c602686fe06689be00289f24c386aa50346ff06689be026800a1b18a6e72085561c580fa1bf95ea592956609e8d662428b5675a9f2a41186ea1bb8f3258fa572235878e7ec959d1c5c5561b19c8200286fe57a964a24287165939d7e0668b4a359827a26f809a0028a6e7609f2a41186ee3cc963e95c88d67fb959d1c5c00a1b186fe720964a242855657a9b8206646ff1bf85561b19c82066800a4fe940228e9c763fb8fe215a8f391bfc00a1b1809a30b940e06689be15a930e1aacb5691893c518bcb4a8b8459b1669089072cdba92e419b06686aa026957a23a80fe072800a18b419b00293fe55e80fe272828a0ad823e15786aa06681ca002937250093fa1c5930d1aad57a03f89ca15586c602688ea06681ca0028a6e6dc94024e793fe28e827a1aa823e15a8d6626c890a500930e8f49d827ca904a1ba8fb67b446ab26c90f24ff80fe27285564e79d4a23aa29e15aa30e74e930e1dc9d821b0905a0118ff61aaa29222693f5)))) (q (q (q (ReplayFast.packedGroup 6 0x25bc96e191933d25bc6464d5991e18f864619385663e18e8e25b93653e1c5ea15b936636c896e4d792564bf89ba79b896a4258b422d58ff64d1a1028ec934925bd33a75d908a6fc935e4d88f7a4cd4733299887e1bb890a29186a63f18fc225b8f9a3e18fa61cc604f2be8c0d807d3664d692fe36c9fe9647c566191933e18f86464ce991e726c6464d7591f64786464cd591f191864e4d9991e26c9d7672689cd647c64643386464cf8a7a0a0864e18f85ea191991e1599352271a37215b93664d793364bf8db226e9df625a93622d38b564d693468079d95647c6464d5581b29e81a2813a0466478a220b18982268981a2a68b320f78471647c1a2813846611d82c671959072d3a461639c34e1859906639991e15e868264564632269ed1916ca5a1c55f8f87586ee7e3564f2268c1a593601f2fd8a5a3a3868238b88ee2fd8a5a2898dbe2038ce63378aea807644b0b78a2a711643f4248fa67bc643b2d289691bfc1be1bf643728a880d907c0120d15ce3196829a0b88a2e738641b7b883bd901c26a25152a73478d664a963ff197a3eb06896398f9cd0673556e30a082e20b781a219947331cc80be5b863db8449ff98f4cd523885b276d89b25816c91a8165ae72969ae58edc3c28f6450714195b558dc05658d50f72db90f58ebd8ea5fa841664a63ab28b82e1640c34e6405eab1fa9f3d709c64e3f69c2628b9ea935dc36e88b8d766c160430ba82e62688a2e810639f2718a7a0a0a03e577a3727ba59031859901879c03a01082ca3ce60bb2369f15706d5b684683356e9c5ee7065b0f2958dba82e4eab2b88cae3004ad321a8c850f2c07a6e9417f044842620a817e0f246b72c38b5e3f79b0d0c3c30e044808e3aa424b2488ad208986b62f78249403c9c670b4ec32c387260158ad23c3830a2f6a1e5032d00e3b080c92d6cb0e2d663874968d124a14ceb2aa8c0d093c922017822633a84be093637b16ba39d846c08684663337b08a2e7a8632f068a3018c9de3226956e31bb878a5b887c18c7cdb238f564f593a2918c6cdb27f45dbb76e8ffd8c5c9ba223a0524808f9e3e98fe64248a7e2759e6d814c9ba35889ea2749081390cd0e3588e417a0e1d63098fe63e79c027a0a2d547ee05247e63132958a311cfca5a1cf603f0a0a03d7e4c2827039f9272f55c318395c13e8ca3e2208fa18c3ca2a28288ea1b08152204450b2c0850958dcace58d4b5b0d58fde2d662ff3588e498bdcb563589ed18bbca521ae880d8b7da6a658841a645625319781be39f8a2628b887626782ed72dcd6272d5bdb2928d0e6f65e973748349790deea113a07178dc0aa111836972dcd1e91b54d76c68baa53540d322880d1547c11a05655132459b8552dd4b674851a30a082dd3d2c17278d495b3698d12171847e3598f4a276a38e737906a2569e413d2cd661659cb67a58f49457d246457834a490519b46691a1543d5125478d2254355133448d1e54441d707781d65ba51df29d91dd88ec3fa61856132a19611887e4327974adf2b7a54d468d22a4688d2249262130c5831a11b557f5bc81ea5cf45171618412145957d87ac28a0a08661033c27e03361b729d8e528ed6153358a31d212c2da212600b61ea00a64a6143069a1c584fc2c60b7613b03580fe0a99f31841c3a68905bab911853a6ea5e7f309817279f8845828cf9e700950a2588845826cd626f8608b191868d3eac9b6229a3ce3eaa13581ecb562239ed181dcdb2187847e8c59d753f2cda616fa39d3ebc6821a299c93e8cc261e2a1c28784ef76f38a2e7b049e729b8fa23eb8fca3bd89e581ac0b60dc60570d38f563cc8519593d64e3f9603317ea02b6f79d75809da6662f83ee658601716da1417fccf6e6c15f577d58e7d787cbf22b05b670a682e16b7c6267875a2b220a1366b78fe5688d65e35e851e1524a831a48a81176cdba17658bb907894a70e88062709eb5628c4462c99b5904ec79e2f08a2e04e589f2ba86e1611c98214e9819610caea6d9583f2c9981b6de837602c89a55d6c7627ec574b5d2a21a89492655d2da2a4b544c3008801204244ab5d684c25d284c612a9841605d25a604d3860bd92c95d6d75a60498ba12f989d604c4ae13298a15d6d81260584b2606574b130983e12e9845130c4ce13084b668855b356c975a10283f65d25fe314f83a93c6c53e1d1417f05f8ece3c65fc7004833d7f0c29a5979fbf28b82ed7eccaea2e15fa72729b8e01180e21dc5f9f19394a575ec1a62389d797e5c09e8285f930809f8b0b082dd7e1c28606582dd249c0fe2728a521ae8f0a23a80661dc825a6e3814e79946b7089892233a824d092c24a24986b540ec92233a90397dac2260905f670e098f97d8d7361c99a4d7d0c02600c81c5566c00e009827256642331249c2a08c82b57cbc22a0b25f2b28e8a3e50d5f2722c889a50c5f0728f9ed158bcd6658b5f032e092317b6d0ea438861a4305ed326e9fbd7b2cd129434ec72b387260008ec61ab5e233588d66) (ReplayFast.packedGroup 6 0x117851d57ac49e6be54db12d84be63546d329486d148fd83a683523b13a920148dd89a68184065e7522763b98860e199dd487c1a257141b70c6a072482a2820f4802e06da0b1486ca5a17952172aa8a8a1298d51482c31a004803a04aa0b1480c33a0cd8a8a00483dd47fcd6a86e51fb2638a3147de34a33551e3478812a0f78baa2aa8a8a1a0a07257181b68a09c920a09e0a28295de1a285668f485e547ac9ca03d82b5479c1ea5e251e31a08a7a0b98a0a2888a2e0b194da11d83d146dd7c66a6840663351b32a39df146bcc6e894519f1978c6e06f91fa8948e4e7d5518f31b828219781be89482ee462c99a78a50ab36e8e8239d434b002834a42a51833418d0e793927545fc6963418d1234390da793911945ec00a5d25113343a0e50d0c34243a50cb309860e3924963702a131255c88228f89562588a7e7b79509211c0be2d09d5918fca3e1e2a1c282888463f9895629f454f32d8cb267a44d70be90f90d0d13a44a9112135834244c863e450889a26e8a4229f8fea6fc8f7a4368fee3f8801e010803a00b854e0b49d823cec562432454f44a9112135834244c863e450889a26e8a4229f8fea6fc8f7a15390d918fc89a26e8f3a3f98a7e8a48a3627589d2630911a29990c24528a7a3069e928c290921bb8fa6440832a270816e0a082ea18fa3713cedc023ce914a42ddf9e63090c1299ca762994f3b36c9e91299df9e92549e78a898f1277cd623ce434313591120d0a2ae44a89ba44086ee22389de4528d6227990d2299a3924308eef0a0a045299ca3e290a515279cd6236c8f3a30989d27ac49df8ab910226e801e010803a00b855a0b48d6627782827e7864e45082ea29085667378459277c01e010803a00b82d22a890c27b689de05b817a4348c4e192847615b8375277c27a1bb8a660b589e63bb89de4804f3b26e8db28f543430d095b13cacd6294243431358f2a0a08a7a0078aa22a4802e15b856615683428dc837627282b22e18f393cac03a00b8e8a3ca4fd71939e093ced2324324f2b1939c26071a04131cc34e636473b7b1a545135c4d643e873a8aba1691ced13a1359112007804200e802e1bc912a44c889a1ce82d215797711cecd661a5869a27280fe8a7877a4428b427c146f385a90f9162c2fe42d44d744e90fa485873a1628a561a589c6720893e70b823e34184d68698d89135c01e010803a00b90464129c023caa2e645290da93984d60b4458b485858a48688f644ea47e1a586f247a9236489920a1a9a3de6a0919e2d5856a46046f3485858a48688f643e873a44e95ea91f911231c8dba3ce8c1630891021a58b4a6a086f245ea1321a98fee4638fe292e8fd646d517b007804200e802e47f918a8a4a4ba3fb91b23f88fd73599c793cecf3a48688f657aa47e4448696007804200e802e3f58b4a6a09a923989a7217b86f245e91fe46ca2923fc902e1579cce45f517b84c9ede7bc46f31bc921d3f5cf3a48688f647991e28a48ff240b9cce45e99e639899be17b855e46b4f3b48688f667a4c7348688f644486962ab8aa231c8ea26a79a8630691f5162d11a440890a43e92161ce913a57aa47e444912a28e888e29f8fe63fc902e476923a44c8a7a700a2e64448a5a29986961a78aae2ad804200e8b4a48f881e20381fe45283de36ea4be3ce9cca64e97f212882ba20c998a1628fd548fcbc68b8523b2968696007869e00e890292451db8d890f91ced13a2ad8a9243e92163a9873a351a47e476a17a48f9aaa48751db450911243e92163a9873a476889a57a801e010803a00b8a4229f8fea6fc9c1e47bcd0e74d51db47a924248d9246489888e8a48d0e9018fe91ced1121a5873a47a924248d92462238da6290a1ce3fa9bf2707a38e3419e4e467473b44491da48e91ee492889a8738a423fa9bf21ce51db91fa2ba294912a86991da23d9a958b3c2828dc5ccb2249cc97f0c1a24685217440912a485911243e913a8d889b69038fe6700a2e64528f9e7bc8c168b3816e3fb8fe23fa9bf20078aae010803a2a8802e7f082d2773a51e4509d8e0f6a4c6434651f3418696007804200e802e3de8d0e4369e4e74d521744490fa44a921685a50a70be82fe4295217223910a48588ee178914216c99a5945d10a485914193bc5f28de64eb294a2b9939c9121a689c647764c70de8839926c9c6295893d20ec87e1e286ee7bca49a20e51630be916192fcaae2a8a32e31ea331926c42e10998d9925cdba8795fc31969fc1771cdde6fc9dc5924c15620455632d2956191bc65a0a682e98a9c65a6f3829a7ef5af726a9af5664d9b215e999156ce2a643043230c895b1844e11261f4e3f17e8e3d918c2fe49d4e3f36c8c1a38f64076fca5258ecc9c624f5e4f271a4050edc3b679362ab2878a122695dc326d9dc1844d7820fa992d840cbaa3e0601f282a2a9726e112792591f2959c2d140c07e14083353f1c3ae6dc496f726896e191864e17a93564cf89ba15ba01d3f0dec63764f874d1934a1a99351)) (q (ReplayFast.packedGroup 6 0x2cda225528c9ba773528f528928d52cd4b25489526187953152cd4b2189861655454b35538632556528f4a3972652c54a349482f64c8458316094a254858074c882fa4c357ff4c0930a4c1962e4cb57270bd92c15c8c9ca77f406f28a8a0a05488d6069881201b820d5c0c78e76a56e71819fd15b4c96e78254eb623993e0fa979141acb4a2318ca53f4d38e16a93e13efe3a60f54f4f6b695f53bcdab66f24e37295a4a1376c12a0714dcb2a1a2592cec38a106804e2ce49f72968811210cafa38d48331118209190d7265c085865c845a33718dca708a0ad167cf4216742d70a09f8677e40b71688d9e02d82d64db93da29086424f793e234489ba210939a3599dce20ca50a4128c9a8b048334f889ba3448a4235985ce77146434f886421569399190c9ba3448e8a2908d9e3599dce9439052412887a1699bf23768bc61a38e6633742d702d85a23718a2e367864221084963f58fbe3f482d64b393ba4ed82be3de906a3d088324ce86228e848333a28dba19285e61a342d72908a6216e8a26367847e58b92f252282be18685960bd8f4e4a08ef20b5816e900945a05e935e1928c4e68b96d220c89f53efca2e02d8fd621086421688d9e16e8fd23ef847e58b92f20af861a1658f4241a94e93efcfd215b8fbd3f4d47e93f92e93efd3ba4c18f3f344a4ca3de484315680b5190c0b63cd80b64e385a2210938a15b930228b8fd64b286424cd96e672b8f3d190c0b643590da4e185a23598e8a3728d9e281864a3139f9a82b868e25f8642169938234390513cfd2ca18682be3f2484302d856e4e185a24e389ba29080b64c088424cd8f3e4dd9c763fb8fe27608f353cfcb4e4e185a22908a2e02d8fd6156936a3599ed2605889a3ef937d210d38e4c08b4e4e189ba28b80b63f592ca15688424da4f37156936902dc0b628b85a24f1937250193fe58b939e7b08a6f45e92d5190e56a60145a336e93e602d940a5ff8dc628b8d9e3f592f629b85ea1908e6619284964ef9362525847e0afa0666af9cb23cd85a63d185a2109999129bc0b636e940a29b8a2e3f592f65ff8d9e15694964f993be72c85a61a34a6f36e8a2e02d940a3f592f65ff8dc62878a0629d8e4e525948226e855a5258a6e4f984964ef827a186847e7278d666af96d251c8f3e2719bae0a89c423f458073358aeb2ba8ae670b57ff36e939102dcdba02d97fe4e4550f54393855ffcdba19d85de02d9ec65ff8e5666e57ff02d93867d6950f0be92c902ccb3602c460310397fd02dd8061718dba19d85de18080b63448a2e3718dca36e8a067828282395865e0b79a6e7d48d4e352a3c265889c695a98be0fb9a6502dcdba19d85de60180b61808dc628b9ec212585c68589f05180d80654386024b4550f02d9806543947e644de964ba550f17182fa4bca4fa3de4f2f4b482fa4f644d372f82b502dd80602d84d2180de964f844d318080b628b9ec24b440b728b86027b098061718dba19d85de3718a0617d80b611e9b8a6eb8d4e543855e14b99124b992f24b0998a41d8f2e3f884d20e18d896ebc9c66eb40b717d8a2e1809ec260185c619d80b634492f102dcdba17799b617a828a35e854a1488dba1778dc62878a06353a486352a3c22bc89c66eb95de09691de02d8046660858664a811e6d1460317a98061718dba19d85de3718a2e12586028109ba678292cd810e04218092d1810c5ea7d6ca2e782460318085f64e65f5763a842e66c5bab1579ba95ffc42e10697fe7d4994d601cdba7b686761778dc64f9980612593be17b847e7c1da123959a2569acf423d5580736e9f067b68dba4f9936217c86761779806395936217c999d601cdca6908532399991669aa2de10b83da04a98057c1c65636e8a2e7c192860bc9b664bd5f3f0e299a97c1d3e67b686761779f064bd85f66675f070a681a20bb5edb16a93e57b1c5b24db551324695117acc44e5715e9311195c5528d53218d94a179ec33e00487cd244c31a24589122ea8afa2b05e4b0088c8178ac39e8895df30ec9c5d737c3b27925ccb01a83ae0cd5c2778690f13c3c7263c35c0b2e78c796d8c07277555770188912246811655d5b5b25ca42d596d65a6d697660fd977d6d6c40a0fe9929596d79264f83f266b565723088ca59648bb59588ba22c92ad595d2aa23296556beca72261885a28c4663198a4b619b5af72b98d516b8dae21985a838d497851d9ca4226e876679e46b31c986b1611c9a26114f0f0158f0d3b1c0563b1503b12f90395d4c9e65d451e72929a812b6c1f6479424f2b6824d6aaca3e6bd4eab2e78ea931dcc760d04fc701a8fc56a6c13693056fb5be83413e0c4466d68a9a3e0448b29684896a5ca568e65a93221a3896a1c3ba8d75a8326ca2d954ec9c654e49cf26c89cd36aca5a36a598b2929f5963cc10283c4c331848c310decca6868a29102cdfca0de80b26d858d70a0a1be82d58cf1a082e960ec0627c657f3018811e8a1577301f84f60cd451f01e86e6201a0ca7cf445f) (ReplayFast.packedGroup 6 0x2e18c3a20b820a1189f525964c3b39a8c1333b8d812e1ce8e1408e261598b22295a07e15ba48a6d0a0092c8ce8e15985021a3855a1458ce6238834219c8cd6389856e38ba3fa2878a1236f8dc23218d82118882e082a48a3a3851633585021a38ce62388e2e3708566156834219ca3fa3218452802482f0aca13919cce8e3358e262a18a9e2a98c4630f8d5229589c638b86720a0a0e1145ce8e1408e26160856e1a3882e1599f7e7788b868018b2229589c67268e2e8aa82a20a98b1624f807a145458315b882e3a388ee7be8bf684890f5140c82e3a3850223b9efa2fda1222fd8e8e15b90f5145c20a7ac94e9140ce8e15985161569c2a15b85021a094a60aa82ae0a885823cd8c12819a28601c9bca6d8a146795811e295a15e61fa1e630ea2422ba968e6f84c3b335a24632f4c130829dc653a4583145882e3a385662f89bb637da44e54e9a6e0f79bca1569c2a7278f35145c55a1458bf62f89bb63a38566160969a15b85668528f36304a1e615b8c3a60a84ce6654c3b8528c39304c32661d98f662545831458be22fd9bb63a3856e159a14a3cd85821a094a63048e1b0c98c3b60794da6294c1315b8c123bba1e6661930a87b9331304c3d652ca111160c51637d856e3a385668528e1e2f88bf66ed8f36556849200984962a783761a08cfa80d97a20c7882e2fb8b8684497620ac801682d823609f803241396ce62689a684e9aa60c99afa30e8581145c56e3a385661458cd61568c122ed95ba480955a3cd8e460c994aa61da01a6258df238696863d34e478799999304c55a3a385163359fb223b856e15986825298c126d781fe081a286891987e32fc4666464c133a385661458cd61568682529856e3748cbe0828e463cd94ea6db95b60cd8c12808804a1038ec25d999468d3992664f98221ee903932fc0ea0cd94e9145c55a3a3856e7ec8cbe20b851653086828d29dc673b83aa08254c315ba34a6d045173a3856615b9c5e20ba0863cd9fb232f88e20d088ee53aa15e828a06607f820674ea35a1a0987e11c94c289a85168cf980e12fa35637c8e1a2b99ab62e1804680189c682f60875569dbe5a694e97ecc56e20b8e8e1598ce6848a16a7178b862a38ae6156849685350f72968b867ec8ae6821482f3a3856615689ca23c80fe81b9d967be8bf643d82322de882e7d3a16e7658bf623c8e8e1599bfe82b8a268bb616f3cda15e85ba1e74c2847e4c1614f3cda15e806a355727dc9e853a1e60fa9899879d89a12e9799853d89a12e9945727e14e64958f712f980d145c4b6608851663d591b48c94b15f3e1f25b782095a6d69a12557a30d0a0f229c81a68795763087923232d846a52c569b1248dbe00c801664681653b0dc9e8b697a25ba97625e1978e5a68ec15e8d7ce12f97a18b6c3fa66384be68062c3158833d8aedfce7fe8e258a8e27a158a0a58a1c00e0088165818c0922c3a06189fd70a0f996fd838cdee8388cd62cb8b2a8aa625b25e897e2cf60f31a7a0f1894d93a5e383f266a623b66897860fc9931889d6aa11a5fd766e9fd662661c31a6869e2198341802e00a870988e0fd9861870e00a100a37d810c3b289b55db1a6869e0d088e286455170479bba53cdc9238b54e757694e653c861e545551b047a04120bce8e23b8bf66c68cde546882d864c8667018c522ef886985ec12a085616b3379c065468215856e4123b48e2d848ccde2c68ce5636ca5636f8d2a38a4b9b63a83e6636417f0258b9a05f60f31a69f060d060cb86499b982bce8e6ff9efa2fd8dbe7df8d5238956ab31483425aa60a300da27d5a6d6ea5d8838a5e34c432898c4276b567b5a9967a0fc9699819c0320058165810c0620595be3086923223c9be1808e14a717833a335a1222a18a8a3214d73243a311123caba35c848e011601b12e84be607448f1238d017f4db5e0cd9f9b01a8209771c12a70187ce77183dd7c1c8e221a5dab006803e09c4f377c19daa3cd85d24b2862a3eb5f076599f057ddc02600382717d6cd7631c5f071749395783deea82c5dff8cb981a068a01977ec9c672c47c722a86a61f15dc73378cd623ca349659c6825294f371a08f3556fc3d257195af04c82dd3cdc5d24358f35166cdb20f186261669f753cdc5d24e195ae0a082ea7e79daa17493963cd851275d90963fd95be4cda04606f925a227937d56fe2924cd82820b88a0a81ca39e4e04f371748f3556bc2821749daa7e79bd610383d20f1868a156996680895ae56f5dab174936d72cca566dba3da6475caf2958949727d7420fe9835710c3d60f48a8a9075c2f8f69c2d6afd89a65283ea5e754eb53a974f5d3840688e574f5d383ee5d955af189863256b587f6af987d6e6c01608d9b996f8dfe62e15baf00c80160555abf67083ee64b5a6f004a15968bca8a2a39e0e0f7598b2c09f4d05ac16a0f4572701a8335556c4961248aaa00c83dd554c9fa2848e21553c3ee60d55333599be12e0caee2e055278cc845e0ba4dc73718cee39f5523))) (q (q (ReplayFast.packedGroup 6 0x26398456d4c38a6d456d714096d55aac69a5aa583b07e98394fec4e690846d316093f90d2c9c61b440cb3748349016c05a03240cf26580cd212ca72212581b8cb9819790c31a790473f29c873d256c5ee25645a319785a1097c65e313a0de0979ed92bacaea2df511f0a28652447616b2fd88e6848a2ed853ddca1345b2b23b9b29850c9c609a9cd613484de772613b2b08d361b3900d848c7963c286ba239825a7e95e631e29e61134c28270384d15aaca922ad96a9844c65e31381a27b65b0f7148e7d09bce826c3425f09b825e7ba60e31a6869e5d85bab6ea8549834c2826ae5ca336e8a5638d9b0a70e45a31689ca182ae0aa8c051cb0d088e287050872f091ca280908670e5e6321f9e611b4c2661b460af308a52d82ac25a0999ee9821c89a67a606b8a58f4d80dcc2690fa1e1570cc2625595c1808c25a8d1601b21a8341328cbd232860070c5831a1195ff36ce8c017fac34282a478303e98f28048b7a1e05fc77e28f4d7decc1640456ab5aa869e7de834170cca5a70c4b372698b3681a5fbf06f89f16d9c6526d95d073129d057ecca5a36e977638b8e2a2faa4a67fc5f573d0858d7d4dfc60f65f33197918e81c83427835f073828ea55a3cd7a1968e7b39e968e39f5c4b5fa9c4a64a5efb7d597e97b6ce7a39d89a27ef5ec719784717b0c98e6ad5ebb01884c205655af3209c0656b5e1f009827e7cc47831e0a419778ca9e7785c2331b8342708558f17b958d587c65e447558f17f958d585ca220b7560f28282dd582d60a587960a583960a2249615778caaa31e4aff0698afd419c1a64195d27308a2d5328c8b232841bb7ce81ba0115b6323881a68345ae30d39d267605acf3589acd63dc65a0ba40bb06580b95a3cdba3a944eb0ef84ea8954f4b1bb8f49160d68e4b993d6160943651b98f66b894727e7855a140946651da24a812927628f89ba36ca3c96b8d46e4f5855a4eb9b62519568f6b8946663d85025a358f751a9466160943622c8a3e51b89ba29f8fee3f8855a63d93ad6b8dae277892756b8de1e5199472160943651b9d9650688a68738fee3f8855a6b85e1f51c858250d946a51b855a15993ae4e08d66344a18a5195de30bd946574acb4e74a5dc7946821975fc8e28fd5d6315980b5730c9be25a5c9f2d38515726c0fe9155ae34eb856e6b85a6b8ef88fd310c8d26b9a19631058cf36889695a6cc9666a4fcb2d29cc1160c7a651994364f5858251a8fca72693ae63393fa17b946e26e82fe49d82fa4b9a3fe4d49c9e5a689da275a2fa69aa3796a9c5ee16a847e6a9867d5a6dc765a68a7d727c5ee6f8cffe6edcf6a8be4d9726e8a4236985b219f8f5a3d78f666fc8fe23fd8de23658c9a29f58cf72693ae3f29bb64b9946e6f894728e993520f1a0166335be37269be16eddf9e6ed9471726c55a4fe98e6726828a15693fa3f2865a8fa935256f85f20f1992d726d27615682fe4fe569b226969a5064fcb51d8fca4eba24a75d909a3da9c9a8be93f9726c58251a94763f293ae75d908e3f8946e26e98f53f2d47636c858251a855a4fe85fa51b89ba1579fea4c7458344585824fe8fca7279c9a19697529185c9f51d85824fe9c1751b911b8b9909a3da85fa8be4fcb16093fa7059c9a51b89ba91893ae4fe946e0a085ee445911a629935256f85ae0f1867e3d58f5e3d08fe21639dce11f8d064e0916a51c85e23f282ba15a82de4c7a1f20d398dd726c58263993f9705d3ae16093fa51d8db26fe908a3d182fa4b9a4620a0947636c93fa4eb85ee445911a629935219982e20aea379160c55a16094726f8d3ae6edd46e6d8d62e6335ae37b9931d160ce8e1609f9e15682828929ae219199c96b8d35256fa3e1160c58249d82f64b95aa769a8595665dec228b982b3a99bcd5d4d6fa60a511f81c9eea0ba4d3b45a8d2e34e8dba29d89e62fd8a5a5d4911e705898a3db9ae21e491ca28c82c60f44737069873563ddd8215b931d639c2fa4b958cf1599381629c8ee75c582b23ba0b603a9d7d607cbe678757a38328ffa7f5576321d83415c8c8e692c56cf0539d615a6dc72513568f0bd9275592cc4e1978e7556ec0fe5c854db439913e16c90f1530d03a4dc519712684a9464c31e0c484a945cc5c67b6503b7b193913d3cf4e069a0f2238828240482de0ba8c5228a8c827c194c240e94da140a14215b821a0aa896e0c483162ae8a960c7868635284aa46491966399171536c8e228a9f06530a0823148c8231286661579eba7f58cb280254c303aa1be083a14674e54b3086806208554ab83c80da08650f7820878e8a1504f31290113d3cf4e175501306988e221b901228a964940ec1a601182968bca0813d3c1a60a098cd32fe06685145173599ed1140ccbe145850215b8e8e159a14a8324ec386399b532fc516140856e3a385668528c3b6ee9fd52e1d80e13298952c8c9c6243a0be590467364d98860f999a5145c5021568e8e1a3856638985163398cd6238834219c8b2227e89fe295a07e) (ReplayFast.packedGroup 6 0x3be8eda55b96d63a08d3a4fd93f278e814628ea1d678f8fe67da9f5555be4b217493c6169866655b9e0a0ae859955be4b217483c60a095be19982820ba95f215a861655ba1f2638658392c85d250155e313b855692c85d2720a57e1b4940250193ee28e8b4a18b837a2f693f64fc81a61e38b4a71d862e3fb8ff22f6902e2f28c1621b88d65788d66559657f92c85d24d0653b359a4c13c8d40e4d093c68de86d28c292665018a3a79c89de42481e622788b62308f2210f93f64fc93ee305878e82e5f3736c85f23079e9a42290923d18f2293b843e0ae9f3547ec78e235a53a82096cd383cdba29e9b1a62b95be0f4813238391f9638c34e638657b28e888e5b9657715a93218cee33a75f87aa06a8c5203e9b1a6de846d95cc2fa4b4655f0bf926181ed49a50b9462812a079955d2fa0bd9289953dd7679c93b9118c46233654cb17e94c973aca0a73a654b21e9081951dc0e30a9cbd94fd25606f927194dc2fe49f653350984ee4a0652f0be92f929bca6e50165273058afd947c9da275a4ed946ddba87565170bf928193fe3fe92f64fb4bd82f64a164cb60d99d62489a01888c9aa88864c739882e50dec89a30883790e5dee62d580c24158f160e564c322f8b4a7b444ef13b9d91365cd6617c8d9592fc2fa4bc64b717c867d644d9124ff58af85f95be26898ad92cc56617864ab8a4889a51664a3069906626782e9805c3c68054a4734786d11efc6a629187bd926ce1668164973688db24f947bf1bb87bd537c2be4f14c335378c3183bdbe65004c6b31aa0ed883ddce15593b5881cb4a4e844c30eb84c1831d6ce205557f52693e218a92f1075c1d655f54cb18a862653254e32a2a0c530ccc3288195f130ccc325385e0f81c9e0d538e20e538649300292ed922c63677d648732ca1c1915cada5c481f25ba506f3688d6241b9c855cfc1ee5cf5957292a4a95cbd35e5268c26516442368e9a5a1089955465c01601c91955cad72a5cb52bb2a1a45514ec53a4ae647f0ba9749915ca9a30346b301586b190fc8ea0875f9707e9f9590dc06a0875a476eb82c95cbda525cb8726691642f0eb821d901e4065df64231408161906c1425df601b1a6869e8064e6f2b88e6d901d7ea07699a5900c11e72963fb5c2977e07b99a539bcf6e39b57bb54d9ac605857a77799b050fad8aa65483ea5e943830e098e9101c4065ee63c302882a615682b2920622f87ca22e712464b1928e758a2d87a5c2838e66a4b978f09709142db72021850910bc00e8a2435710b8b960d563f70479b1d39be38239b63db28c813232063d78f597098f0e3c266963d707797e98f2d27e0bf94017bdcdba7435ea70ac82a67f95e4b8d19cbd692ca0a90d43830e09879643c33a0cd8a8a7ed58df2819ea5600ca0a7bd57e71979749278c90227889050dccb3279283715d8cab61a79c225d8441b64399561069a5922ec8c622e57df02a8dd95cad7de692872a5ca441310498015f7c71e1c89731104d8de5f784125f958df10a841e6375803600990a1059951695e3ca69563d30db836a2a1800e0cf58af3b48e6d5ebda5662b84065eb63cb65583ee62b43830e097098f0c1e25fa63a31368d018bce2f2502632729ea3258e7de320bb4ad37018bb62ef8ad10d5cb120d5639b01d8086207450b142a49a7db5457515888e51e57631a697611b7c7121b75b530eba27930ecc3a8324ecb2be814b01aa399043c3ae6c840c7013810e0318eca0524fdf0ec8b890c2c30a3f79b518e6c3ae0cf639304a87cd8e3c2fa4bb638b0bf92518dfe1a284c565732d9ecd4aec53e26952ab4aa92b322d96552c2cc8e2c252ab4aa88b24ac52ab4ae88be4aa5eb72bd9eb541bd06e8e348fb1c488f9827c1028048b7a827473326b87318ded3420f193c56f9dbe650363078dea3064fa86064e6637b4f1940e187939d05cc1724fd635b8dea35a4cf85ee4ce637b4f19342185939d8c2e30a8dce37217c860e4fa63734cf85fa4d95f637d89a618d6c5f217f9399897e35a3068c1e4d34adf014a25e2b752b722a92b58d7d2ee4bc8b4a4b6635b524936630894618d4d54650963131278a318c2d3424f1862650362fb45e947d8bcd40634386d18bbce424a0503f2ef903d8b8ca8e2aa8c018b6cbba37362ab48287cd553d80e55398218a5ce32724a009891e24608762573cd85e533aca8e33a624b2719c2f6db9c2d891ccce6d162270a196cd87be246119619763a841264a517b0b39179863d8da1259a25725cc2622281727255c13194828270495de4475b0b34d9b0931dc0b69414c2b0d081a683c8c75121c2561219dc92f3c16e40543570d58bce30a424b0178249862c66664b493386f893154dc03654d555f0588a52557616f764825a6e360df2d580c20e5451b0d38519835dc3e6cb5d730d9a22552bd4ae7734f4b2288b4a3d2463f220863d1ceca4a1ce5b2b870a0d545cd6aa75c503b0539b292b3d17240e46b32b386b1606c6466065edb292a545390c9b23905847)) (q (ReplayFast.packedGroup 6 0x12345d32e69859120d6aa629443f16a9ba50c0c1be0d09ee905ee00e1f39b45051e4b2174814634e943a4209c82519848235d92ea05e8dba94193b209ea32a35789a24ffa21a3b696d65078732514417b4f693fe4ba85f63a08dba4d586620c083c63058c4a514817a10fa21a3c98eda3ad9ef25074d7715a814692c84824209d8e4d59cfe4ec93223a08d764f683c63838c71446c29a5494d3b92c81461749122120908236e8e8234e964a7779749420e4b205193da17493fe169948617e91fa51f448392c8146720946651f89b2174947a4f693fe16985564ec85ee120a57513bca5a6c6a41213b4efb1e388d682087160b182c201b804513bc3d60f4a27204c881e2a2801235c86e10c0c9a287a8e71072c5ea747a359051cefa0be830292c85d25d2a36278681ca05184ee4b684f24b89c824b98a3a4b4a1d63f98fee70092f28b992fa3a0a32a3579de65598b4280e41cb92c85d20c09c823be82fa4b98a3a26a92d25d281464bb90824b69c763f98fee3fc9c023f8902e4bca35e2f2a2e675a8c164be81ca4b3508392c92ee4b485d21698eda0a292ce17b95e24bc4efb92c85d20c08a6d13cca7258f87aa2389d7e06a89862808a2608594b259044ef92c85d22728eda765a06e03f9d4a8894303051a4b216983020bf8efa76384ee498928a15585fa13c925d13be4b272081463be9d8e0c082fe8cb84ee3c8908247491ce3f98fee7008fe24a4911a81e856a4cc52934e693e215a9ee64c2511b36ca2e644651d3068a0f228e9f2a44598a5473c9b68758a7e443887a45c511b26d946e4eea57a51650837f082ba068a0f213ba4b27209d8e94c942e4f290fe506941626e8db2629890a68a94113c8cc524044efb0c082fe05182823be918e8ff834249c909e49f9282587889a098856a47a8b8a4a489026774efb0c082fe3bea53242084ee498911a4a24efb92c9c820c082fe3be926249d927e4a2928228e85fa55b4efb92c9c820c081468cb91ce3be93c252494763c89499473d3de4f5939a3c893e13bee4b27208db23be8a3a7054efb92c85d28c185a64738efa4ed51cf26d88be86e96e635893b9420d4264f2911a50b4efb19f8f563d99c023fd9c764f79d765244303051a4b217493c60c0926672086d226a8a3a3be9d8e155940e8c1940636c8d62420889e22d93f61bf93f13bee4b2174830272086d228e89aa499814650088ca5018a7e3f98fee3fc9c023f8902e15a930e7339d823058efa5a3939d3bed3c65039be679c81be8c0a3050c0e4b217490f243e81468cb83027639c8213b9172629a33a4fb887a7ca8ef90c0e4b217481468cb939e06893c6720a3fe13b9fc21b4940e8c193ee28a82c228e8d6a0c04efb8fa85ea92c85d272084ee888a32e3be8a7e3f98fee7008fe24739e72575856a7b99555473e32e57c856a9584efb591960259495ee223a3191afcdb2952430392c85d272084ee88882827038db2420a1ba21e86be47491ce21a9cbe7619d39051e4b217481460be83024b492c60f18efa6388e82198a17e65258e392c92f24b492c617c9c824b989aa16992ee15592ce578c48215a92c13bed2d24b185f216992fa47e92f113cddb675d430305182fe92c9c8217485a60c084f249893d613b8a3a4f28efa73f96d68d6a51a4f44efb92c90ea43993e213b93ca72093d628e933e4fa8d627a09d7a4f444f305182fe0c0a4b20a095be3be8e8213ca3e249544f392c85d205182fe0c08efa73fa35a3a08dba72084ee5b595e226ea4b2169867e3d984f23fd9f2a29fa36a504a1d650c55e392c81460bf8efa0c082823a09cfe56f935e4ee83c615a9f5a4ca4efb169a3723be928a4a091fb76da2e53bee4b28dc83020a095be72085d213b8efa0f185568624efb30a93524d79366433934626a8a3a36c8d6242088a6223934a4d38a5a2fd81a67e291f90c0e4b272083024f7933e49893d613b93ca4f885566b8430392c828256f9c821748efa578925649d927e4a083c617c8a3a64b994a1969f06398925e64f994235983015d9ca3a93055e392c85d272084ee15595e28d685a65d989ba638946a4eb941a2d2a4e1638c9ba13b85a66389ae24ed867e3d78fe275a9d8b15a95456b8ca3a26e8b4a71d862e0de8fee3fc8bda3f8902e75a8bca4e9a5264ea58e326e84ee16994224e8848215a93115d9e4b272085a6522946e94c8a3a76e9c75578d35a4d4935e4d1933a3c8ca3a94e4efb0a08f22495927e3be92893c8e4b28dc828256f9c8217484ee3a88f228f8935a4d493664d18a3a55bcdb2358a1b93c8d48a526935e3bec3c67cd414792c85d20518a6d198ce8236e866242a4edb27280fe762414792c85d2720828256f81464d093c60f18eda3c88e8243c926634e81624fc81425d94edb051a4b217493421559c821b49402499939e8d69406232a2923f98fee3cc8fe26b89be90c0cc8e3249ed1051c5560b3a4b21749c8216984a607384ee578a57e96090f24f1a37a1b4939e8d683024fb8d66) (ReplayFast.packedGroup 6 0x36e8d7e295a4e6218885a6bea1d2049a4ba2508e3634a8dfa2b083d22f0429f5a3865a6cf904102bcd7e24389c6477828a1c380ae63d829d1e8db16250429f24389c64778d7e1c380ae35e8a760a7802235d8e729398a5636e9cd21e89b0a92e900e0b28d7286d87e21f48b2308397491e8c90e27191de35f870e0088a7635e8d7639ca4e645a8dba29582ca35c8bbe75b8b221e8a13a24389c64778d7e1c3802229d8dba35e8d760b2a4e645a8a5675b8e7e34a8d0314a8d012c8ca7636e8d72271890e295a06a1e49b3a4208e021579b722c8a07939ccdba2958d7a6c1a4e62718d7e73494d25898b9e3888d0663685a639c85ea6f3866229b9d464bc9cf215792c1751c2fa8be5ce70299d45636ca5638b98da7d1562727194d22b085d6636516b73485d609b466336e9cd29399e0245a90f2500962673fa5067398661780cdba734a4e635e947a73f8e82941866239c9122739c52a7a1516b35e828a45a85221969e1945adcd2939916a14a865a195a38e7a1866145ad6268e398d68f24ee736e8ee645a59ff0bf909d67dc2fa4dc551716d85c24f14d7f35f855a1754def0be940535fd5667fd956637b9b4637ba06a24389c60a29e0235f89a61c299f65598a5667f8de6545a00967fcdee24395662a68a566ad83de8024def81a890e271828a7808d7e269870a67d8aa62a88a5637b99fe4749ab6739893d67fe06a24389c60a29e0235f89a61c299f637b9566295890e535a00d67dd5662a18a56250900e096907267f880680399f683259ff2a98aa26d196ce6c356ab32699de67b8c9267c4c9b5aa8c9a32599fd5aad6aa678607b37e9b4581aca560a295dd3caca3e3ca60630fc9822248993180ed3de16d938967dca562438dea6ee99f57fadb1a0479bba0b29c925af8d717f4d95a89c97b567de2665355833674983224899f57f2c40a6815fc70fc992d348cd0e348938d7eadb467e2e27280253fb4fe89457d9c3367d6e14a4809f5701d96597cdc5ce16f936d40fc12a40f5bc76db88ee9508ce62dc9f4d6c3db466f1a009139c4e66c35dbf4dd938a2f2938d74acbd618b5cab4f9936e4e693ea92292d171adcaa18c9399599dc7684c94114abd33e4f2930a22f9d2918ad2a64ab9dd109ec4a64ee827a4f8461b18a93c218692f954cca5240352bf4f788b24f351ff4da91fe4e252b706a9fe94abd3b622f93a1469c8de46952ab4e695324f248bb22e92aa4ab92b64af566376f9c6a12552b34cd9e9a4db48bb4ac88ba59888ae5995f071eca2c540fd03e0f65eeb32699a9039c0e69055eb7333a4857a0e3ba3de5e1f49e925e4989e1e4965e73230a1cd78ee4fa520566f3588d0e59b9e2d2cbca1e76b8b2e8c9457b666857a6525c8b0d3839516ec47e16e9a25715d3e24e693e64fa863277d557f4f693e24e693ca4f793e63598a42930427b85892f2526957e09e8d6a715a54d574d49685895d2526590311f9902722584b6899c2a6125e1f58b928177fc55a4c15de77e79331777c5661569d8715b932a4c2932e4c0932258b930575fe1764f6462b18a861e4b3462718c86264ce5cab18c933a18993c1722d36258b935d18cdc8a18586324fa5c8b4cf861e4d95c5b2908515116c45a4db5c1737e868d6bdd1b26bd5bd321a886e1c09bd16f9c0f2082821e237a28d6e9c2f651e511326c9111574d2f257493b96e6d71e7d998993f0cd623688d0e3f055d309e86367ea9ca9572d47e4a082f64bc554b22688ca49c553f54f954a5748b525725b0f138a0d625157630d081aa5d85b0322fa02d6bac18e0855ae30d3a0dd5d8ca925d8516b3a0916a54e5a9f3a89a9d21fe55221f4c4315596e121fc9ca21f88e629486ba70d8c42204a51255758f3764825a03f88f28ab828286f89c670398d645ca16e61698f214c9615691c0fe76489ca0a09c0e15a826209585565859859592d64a13458e31778ea666e58a73b8a4a1616c0466e380b9611c1a691257df8688bc95e9c64678356470a096455aacc8e67956535778581585ca7a87c9616911564b0a08a7a0b09dca0b784960698a9e33e8d75591c2de8cf9b0158fcd7281f561f7f5951683256032389602267828e81a56030699c0e7f155f32969066261871557bc07680255eb2829c59578d00688b444b0d9844a6c34eb715ba3c13abc11a6914e0f3a097a5031c1d203149af26b8ead310c69e3ad487f2798e0d12fcc426ff424b12f82490a5e01a0a547bf21f87bd22ec1ce22e55d7051a2552c2cac62c250f743d842d446c65a4464373112837155bc4465f755677209df9555c1466ba521b0519219549c1466e149972659845176c14617652930519c89143c14614345e705185e5175c14617545df05185dd474c8067ad51cf2af96a9421c14688a4dd70518dd5420ca8a421478315787813c9c64677f4edb00c9b9902cdfca02c448b05184893adc34a8484e0f0d2a169097d6aa0974c432798c4135dc91a7874d3b0e2a0612e6c1467f4473354495e9123cab6))))) (q (q (q (ReplayFast.packedGroup 6 0x44e89ba0d0875e21e88e229f90a23fa917e7c2415f01083421a5869e2ab8a9205744d7010a4ea860415f2948731010c15e43e8042434863a44a83421a687aa47390a5010c4d6057912a1af858a1f4804200bc02e83c46bf1f4858a1e6912a0d086be7a591520bf90ae069a0f11afc7d244a858a0d0869e1af91ca82e871a343a4611c6d12a1c689ba870887a29f8fea6fca4da46e9aaa47047671839e2d1afc7d20d08c4a05784d608e8c16162912a1c68ab62a48d461a586be4529a8e1d9860e7c147d344a858a26e879a1f48c16206910a44ca37e328481b1f48c1644a858a26e879a1359246484a13222c8ff240b9cce3298bca4618b428ad91f11f4d12a16284d6057a0e21f4802e010c2fe42e402f0d0801e010803a00b81a600291651f4e0e2870815e1358ea62a4879a2ab8bfe1628ab635183422a887d206988de2df915e002950634391551f4c4d6057912a1c6858a3a98a921e68aae2ff8ab6351a46226ea1c221e8a7e3fa9bf23439eda6ab91be2f482fe42c458b1e6912a135922a492920e26a858a490a1323fa9bf229391c5162d12a162834283c81a6458479b44e834218e88d28708c161a68276135801e010803a00b914274d9112452471b1358a3a290922d18ec63a1afc4d6007804200e802e45091ee44e463b05784d63a984d62ad8a923519a0d057d12a213863a0578bd644c415f2ab84d618e8a923008ab63519a020578aae00e8abe135863a2a48c021af8e925d883da007919a051a2c280246bf2ad8a921358d462ab803a6ab919a05183de19e415f2ab8a92135863a300884e007803a057815629083421a58816233913a44c9d2a440415f18e803a007815e2ab8a921358c021e6463b2138a9213583420078aae010869a00e802e18e871a09d86bd1c6ca921358342007869e2ab803a1c6a1160f6881a05787d1206c3421a7871a82e8c1679a88da1a5801e452913a7c690a21d9881607c8cb25e7471b440855a160914a428885e438463b21383421a696fa47287aa30590d230a881a1568582452913a43090e224289aa1d9863a4a7966e8a7871a440481b57684d6206484f13591411d7c3421a7869a864875d1afc15e3038861135c6be430912a63084d51afc84e1af8582452893e007803a055912a15690e2428885a1a5869e21e88b627d910924fc3420078aae010869a00e8a9200b9066140a18230188638a0875d217c8c2216e2923f99c0275d90e91afd12a2138342007804200e802e452913a74d90fa35889ba28e82fe42881a630aa32e806a3061af90e9213c01e010803a00b90b674d912a43e8a3a213885744e89ba0d0869e1a682fe428906606996fa711887644c96664408c165f7484f42d91d91d0c74266e481b2ab8a9286087d3303875d1e8c9b684b479f10098991e6d0a244ca442442475f0078a925968d2653a47433c4979d1ccd0ee20488d2300467b66e994a0fd9a05198cdfa35346131e49b3a203460b18294c65648612561460b198860a581466353d860e53b465716a8d1e52b46234ad820917dc9ba8ac45233589cb9123c5ea8fa855a71a43eb3d58f663d08ff629f89da27585950f4e05619f429f290a3c508ecd9a3a6420f8149e7d04ec74a1d789a504bd48e1719389049d47a2f6943902be02602b98d20fd987102bc3e61009979029cd7a0a29cd202985221969c25029dcd235f9c82295890e27191de35e828a02ba3ee0a7865a04b80a67cb893e1579ce5029c29e1969cd25d2890e27191de02b8a569398d7e39c812e04c829e39881268d9813a403874235e828a8fb80a6083412f39c829e398865635e80ae74489c69398d7e36ea06a24391de29d8d722ef823a6e3a36604b879e04e8d022b0423b0a2825a14a82390a7cdba5978d7a29d80ae56a828a8fb9d12271a4e635f916a734a06a295890e477829e7289b0a708a0aa4039c3612380a61d0a3660f4885e2c843d381a8d7a29d80ae56a8dba9398d7e45a828a8fb829e6c29d125979c22123a36624389c64778a5640387420299ca282a9cd28748b210a7cdba5978d7e7208a5629d8c7a1cc85f502bce72271a4e635f866245a8dba734a06a7208a5624391de29d828a2ba80ae1c1829e0f48e6231b884e2158a3217d83ea08d87a10faca762438dba2958a32720825a7cba36604c9b166e2900e2a383ea41c45f77349c8235e8a760a289c62439ba90fadc82295881a3829566188867a5da879a22f93ca4b685f60fa479b4ba958a0fa467b3f49ac21c388be2d2867a69c470f4f285aa4dd46235da86220fa95164dc46231c388be57e959618894f91c3d5fe92394fd0f4ce7202ba4e624389c6477a06a35f87060f48dba2958a761c3825a0119b2a8d9879a28c813204e900e7aa9cd281a890e27191de02b87069398d7e39c83d21c3825a011a36629d8dba295879a28c813204e85d638c413b34d8d2a37e813a2b0470f39c80ae271a06a0f48a56720894224f855e2c58e0270689f21fba0790f4e06a24389c64778706) (ReplayFast.packedGroup 6 0x660434354c9da90c8c01e2e78b2a76b8ac233b8e290bcca868434273281a09106ec01e0c69f8102ec01e0a18026008800e02e9f8682d985a25e899a1c29d3a28286667dd8ee615c8aea89283bd06dc01e00e90d64e181b64da93364e393720be89ba35992ca0a09c0e24c938228e81ba1458a7e2d08fe63ff83be3e79c023da82720bc938a58088f223b937e4dd883a4de42f3007936a4dc938e0be92ca0a08d6617f90d66b3a4c219f93964dd85a627295ba8c8936e08c937e01f857a308a0b6398999265042730078b420ef9372435821e086a10a82981a682d937e432939609c938a3268ee267a42733a08ce506ec87a08681a64df889a223938a827937506dc03a15c415f67d92c9056e14a7d58335034c36a5f3a3d202aa28680287fa08640cb03f80fa5c9953e2e2995900ec0ca00e855a1408f364e2936a4cd936e15b83c64c08c72578938e89aa3d22d398b5032c03a15b990e3cd80ca89c9b4652e8209032cf3600e856e643850203f8b8a54f9fd100ec56e03280d22ea831a3cda3a6140938600ea14a29589c695a8c062498b8a54f9bba5ed40d3032a3a614093863cd856e00ea14a2438a562719fd65a2a00e37a8dfa82f96422019531032c56e3cda3a6140938600e80ca2719cb280240cb8e98eee4e1855a1408f3600e89c672c9b465af89c6295831a047a0be8a5816624980ca04789c60f79fea2a68c1235d40cb3468c5e0f7403b4e093964e293024e38a3a3589906930937e726937500bc55a159802e4f793b6522938a58b803a5239f9e524402f159855a03293e24db939a26e802e272856e4c28b4e76083264158f160e4834e4cf8eee0349261032c0ca159855a15b815a4ca938e85885b600e949a7e7864e179949681c8bd61249a1a8529b81056c56e03285660a0855a26e802e272815a764a04670a9772585815e12381b636c896a00e8b4e4c041b74e593323eb9b81057c2821569f9e1939d860ba9902116415b0328566156815a4969e1e00e92867e79289056c02e27280ca1598282056840e18583c656f994a1a1992d056c56e15696d20ae80d22d393025ff815e77940d35b48a2e282896e2328d6626e856e0a08a7a1459d5628e85825779c1a55781b65d340cb159855a4ee936a26e856e77f8b4e3cf93be7e793c236c9ade25a933a123a03e49781be03493a900edd764228f4618785b611f815e16382ba0f196d100bc01e15680ca00b856600e912e4f793b64e2a03a5e9861e75d847e09c935900ec01e00b80ca358855a05681ba437939a00e97a616d89da166933906ec01e35889ba15681ba93090fe4f297a61879d7616d847e4d1827342283c677a41bb0078e3a27689d605793ca439a43a5e99c69057c5b681d415b15980ca26e855a4da819a4db93762758fc900bc0ca38e82820b3855a159815e1608a3a066815a34793de4ed802e58b948d066d36a4db937636c861e47f415f2718266577834a86f82b615b8a5630288ba7ae890601a8e9246d415b26e8a3a347a09a4aa9fa24e840cb0a0855a032815a812949250ba4c228d8a3a594415b15982823f58a0a577858219382ea7e785e6005855a124845a353862a08f84aa15b9f59032c01e1568566032a04a4f093ea524914650b939616d847e5e99c7e930936641189da27583c616740cb0a09f9e1938fd617982ea81c8a0a1168492032a24a15b9dde55f95462e2832616d98b1032c27235384aa15b8335010d3ba4f89d76526403b007855a38e90de4e693b64e897a636c862686e402f00b803a26e9dce4119c0275d905a3fd85828a480420329262232889e4f793d26b988b64f340cb0a08e3a140848e15ba04676492ae4f7402f26e9dce4128fb61a887ae160803a2508d2a2958512010828212595de772802d010c9ba77390467009d764b4403b00e89ba773904a3ed823e586858100ec9ba77390467009d7609682664b4802f00789ba77390467009d7638e8d66144828243997a64cf9c6a3929e6e3058c2627593d294281ba21e9b29007c34229c804200b8a560078a66156803a43089c68b3403b00798c200b401f00e801e44e83421a690fa43090ea1bc90661af910a44a91021e88a3e3f99c028b98856452403b44e800a42882f243e401f00b913a007850245e869a0d0869e007819a1ea8c2a430401f00b89e6007803a05680ca057802e0518322380801e2a483466af4323010802e295869640340cb032815f05791ce56c415f2ab803a0f640cb007803a00b89e605680ca7ad8741032c01e00e802e279815a01095660c8402f16280ca135815e00b9139032c0ca135869a0d0869e06687aa30a913a7a590c1032c4d61a683421a7819a1ea8c2a073815e44e91d6032914d135ca9216286be1358aae2ff815e44c91424428bd23a986391afc042469834118ed13a2a88a922dfa1a66a8458b428912a0bf815e43e44d793a8041057d12a450855a44e89ba2ab8a9243884d60578c0e442858a44ca1323fb8fe29599d823ce90d9162ca42)) (q (ReplayFast.packedGroup 6 0xabc026179837e20881133cd83260fb40cb00a837e7178b8a03f8926566a1066e6402705f837e0328b8a03f8026044a43e6e8402700985660df80ca7179b46047817e6e783dd032c026159837e480817e0ab80ca0db80fe09183870e199a90dbc2ae032a28a0db8387622840267b436f0ab802648c855a0df8f820869b7a047817e09189ca23a9e521de42af009817e0df97b60ab92323e082090abc0fe091c37e551948a2d49425032dbba009c55a159817e0df815a5a2a00e80281120329b7a091a28a0e196223028dca00e89960db83760c9a3a60099686360849a26998760ab84ae60343870df8566056817e803a00a044968a03282468a2995a15688061fe80d27fb86721dd953e16d9609091c01e159802a156817e0df80d63ada23224696ce37240cb0df8566056817e803a00a03281136df9ba22e286fa20187fa8a640cb0df856605685d2615a00a803855a05f995a48c838686180fe0aa80ca5679862474980e15d97da62084ae0178af202581121a498768778cf60888d522478245180d9ee66a840a5e345df007a0c5161c3f664c40d35b780d105fc55a159817d101c58610145772e19879125c01e0aa9e4905fc502179837e7d9837e05f868e7f584967ac9d4d125dfd6832811e89c9bba0f7845247d417f140837e3a2868605f981a125a156539861a57489ba72a449733384966eea17a1f344970078cb2331868605f8e8a00a85020df968a803846a11c81fa95b80aa8a28a9a2a79f224ae849637396ce20287e62468a3208a84aa7cd939105fc37e07385de18080fe7ea8cc6333a41232c92267f4a00e174959e614838686198625f6989215d817d180e24648ca272331a009177e1f25b790060868cce80245bb17385c250245a74bd8bde4b7459f53295a2540459b36b96324a8458f60192c1162d6ae5b19681161c3c26af98ba48f8581135d7d65ef89225d1440765f982624899690feca5283e89490d0d5128c442bf0af98be5d7840a63442bf0af840669942bf10083fe5f442a363283fe5f0406715b82a2051882224b83420af9b6e01983fa160923a0b443fb27189450b4c3fa65182d224898210fec3fa6a043430a8856e14142a30a881463cd938a57382bf019868a68142a30fb82be0d082a20198146179a0661a29b866c58cfe3888a5632f954e133a3550fbc68a62642bf0d082a26d08aaa81995250a8c2a2019868a857989a0c9855a15ba1e50a8c2a20af83426d0811e05183ee25d89fa059a0be81f43ef179811e6d0a2726c6816281983ee3bb82c90fbc14658f43431a2806648d42bf0a88df217942a301985e61a295520fb83422438a563889c9227180220a882aa156856e9209b9a0af43430fb8066179868a554814669b83de7248a8a2a68e2227f9f760d082ae0a882aa15b855a9209f010fbc68a386868a0d0c56e0afc55a3914067007814600a8c0a372868a37d8e1e3858f3601982be2eaa1b29279b1a90487ce3018fbe6d680220048ae268b94d25e99a6e1a0856e1568376539985e661984e614a1e50afc55a1a2814615ba14a6af8dca15b9b7e051a14a1a08c0a65980661a2802a058a0668a1837667294e60a0981a951991909ec56e85240673028682529806616082be28f855a3cd868a00b827a6728d1e812861a4afa509019cc0a3858e1e37d868a372890e0d0894254e806624e8baa2e783ee0588ef279580fe15b86826df967e11c96724bf43ef3028e1e3858df61a2953a24e8baa0d083eb1a29abd0d0c84244942bf3028f361a2962205185a64f3855a12593a611f8342103a3a6512861e81d9a320af896e4b743434f3a4120fb93490b4e34e5db402b0d0802a43c403f29089ba41b402b00a913e435912243982fa42f8586162845a437895a44d402b13590d60fa91220d0803e00d913642f82fe4278f4e439802a451910e26e831a0c4a2e64258ff690391062fd85d6802402b00f801a00d831e00a8e8273f90e60b4847e66643eb43983ea44f9e1a0fa83422ac803e00680360c5831e00a85b2435858e11685de0b485ba10f847e398865e68798fe18090cd163de1a44890d6161858b4519e8244d458717b85fa451845a43744d70be91210fad0e643591360fa914617e83910fad12e43984d6295913644890d678685aa26e845a43785ee11f82fe4278282271867e3d783ea6c0889a43f984644344d7439912244d89ba135938a48882fa456845a4ed85ee19544d743585aa786845a16184d6445458700f801a00d802a17b82d1135cd1e116912226e834219f94ae94a8f5a2d28fb60a091aa7688991123c3c616b9961116cd7a0c5831e196829a15243ef0f199250e4c5aa47e436b0c6831280343430d0868a0d0836a3cd831a0c48392626994a12e83ee9269a0d0e4c31e666436b17983430c68312803a00a2a58ab20da8c0e20190d62aea0fa0d091910dac36a0c683121a19fd50dad0e643585b60c683120c7a00a0da994e61984ba705995d0dac31a0c4836a161a1650dac31e) (ReplayFast.packedGroup 3 0xabc01e3db42a30079c5105fc01e6b140470078ac100ec01e011402715b817e00985660ab833a00e932677f932a00b92c2359836e4cc86360a890626fd8e4a4bf89d6306a4c24c69c9a4c442a3009833a159803a77f932a0ab817e26e9326359802a42390963f88ff62739c7a84c85820a893110dbe3a64c2a0164bf433b0099ddd0abc0264c842a3249931505fc0261409ddd032d7ae0a884021029755009c0260db8f360c980ca159837e85283ed032c0261a282ae48d817e159855a00980661a280ca0df8b9a5c9833a2a1a56e5c798fa0e299f9126d8de8cd436f1798025))) (q (ReplayFast.packedGroup 2 0x635469b0079d791a5c01e76640db00780d909bc01e09b464f007a4d518ec01e7e446370079e3118ac01e79040cf00780cd189c01e7e9448b0078489186c01e9294617007920516dc01e8e045770079e9d140c01e82d44af007a0b10fbc01e7d2438b0079dad0dbc01e72f433b0079cf5) (ReplayFast.packedGroup 0 0x1bcc01e5b346bf007981d1a7c01e))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,18151616028681),(2,25807876639),(7,195),(9,98961),(10,92323),(11,32262930017),(14,11152187264132),(15,4477021455680053),(16,51337849976),(17,16661580728482),(22,6505733890464027142),(25,32265831101),(27,7297273896444549),(34,14320673301132),(38,8495335842613384),(41,34291952311),(43,17623910798500),(44,2272848033012354993814),(45,66975412),(46,313663918587980433162204680327),(49,2678965453724169),(50,8317830740121680),(51,8811233090017924),(52,3393122455552872081),(54,5957311072113801),(57,8177645701649031),(67,51726985),(68,17411981264937),(73,32265788000),(75,8882978629386813),(78,4439367422055885961),(81,96949),(82,59853449),(86,12943465468069),(87,13218340192820),(88,53551245),(90,4511425704497863851),(92,7261183392096783),(93,262153896110553747752500582968854),(94,25275996298),(95,8918308121844386),(102,2217218584489339697204),(109,612577598772349382525258804),(110,11770663865476),(112,3627906667493790854),(114,8989433307163711),(117,19095687185),(131,307644405050159782908419601),(139,14592735267477),(140,14867881879176),(142,17694791147200),(145,32264737321),(146,8054826624533),(147,8536936703509),(151,2365785407150001833119),(155,8989433312671906),(156,17280318675652),(157,17555867409094),(158,31860287653),(164,12599998097555),(165,3754289208930147460),(167,2292234779155800126),(168,17557215627426),(171,17556679805090),(175,17623910795404),(180,2254761082879944481365),(181,3500504126222574212),(183,21381065870),(184,25543128214),(185,25543128206),(186,25543126158),(187,13078081645710),(188,16524812590254),(192,6168419049741956),(193,10280715587439108),(194,3842322986454537),(195,7009926146103710212),(200,1211263790721767379663010),(202,11759150178276366),(205,24203315844),(206,7506731262612614),(207,30645766788),(208,4511883240116152499),(209,30648912516),(210,55941765),(213,1164166402237867499014),(214,10351222039006726),(216,6697079466695815),(218,49366668),(219,11152189101193),(220,32122949799),(221,15829951401606),(222,3982993913060911),(224,6626091433228329),(225,16248984389736),(226,17419776673954),(228,4476739052402229),(229,4262332937292817),(234,31320526473),(237,31320001161),(242,4511425704496542861),(244,1173121464749547049),(245,61430955),(246,31452649098),(247,61429386),(248,31855302282),(250,13288270809228),(251,8530729728561826),(254,2328657591087697848468),(257,620124466973760160198109269),(260,3429362083382720559),(262,2198916166027973785647),(264,2198916237634205415471),(267,37821063),(271,3429362619560783413),(274,617715976588561605152034466),(278,34273576607),(279,32122162831),(280,4349789523484171919),(288,8493544696790673),(289,24609373843),(290,2338024973927739910818),(291,9020141350450735),(292,24474904210),(293,6273971494655113),(294,620166959049050817000721036),(295,31588443803),(296,32528492178),(298,8597929985124405),(299,13078485605508),(303,4620604253796661410),(304,13766079092361),(308,3897947000168064145),(309,4620284494135470604),(313,7614488510817957),(314,1211263844517497750768776),(315,4566454199212137643),(316,32400826001),(320,13078485607044),(321,32932974757),(322,17418974482597),(323,16791892478100),(325,4264468891607095),(326,10911423350201897),(327,4277589541349825160),(328,13238067542403637),(334,7825802248416935),(339,32409246288),(349,1196884210842746260898970),(350,17616121395771),(351,3810949247288091113011),(352,55673428),(353,13491863062589),(354,16795923720277),(355,25813924904),(356,32935873173),(358,8458019004260928),(359,4582424599261642299),(360,4620673727434933407),(361,17344730028574),(365,8989295878951586),(366,33873230389),(372,12942122240038),(373,98493),(374,34291417277),(375,2180470021874776613510),(377,129213),(381,2292092597885238331),(384,16248984377448),(386,8950048045432378),(388,2171499380150898100378),(389,4565151208668742801),(390,4602590134453755554),(392,3158229659979681924),(393,3754080439561163908),(394,12048901414532),(395,4265088844609609),(396,34136948279),(397,11153935504516),(398,14384155665033),(399,4476813820862029),(400,1755833668441002243592),(402,9024756338229935),(403,8918513877609122),(405,1117616278674992819765),(408,17693851101364),(412,14318928742480),(414,34421700778),(421,8918308660563106),(422,16589219511953),(423,14662792461969),(426,31998188233),(427,11406618723912196),(428,22279225379337),(429,1034912703362023575055),(431,8531211309390498),(433,3027142627265470812689),(434,21247104135),(436,55617600),(437,16315023724741),(438,14595962014349),(439,15695472822345),(440,15696547383940),(441,31865277069),(444,7223948467313286),(447,16589230792351),(451,13768073445949),(453,8811239547181722),(461,8988604113436305),(462,4406377427796539),(463,4566455298993501326),(464,34409108620),(465,2273154983608525869206),(467,4439755275993715350),(470,16524806543015),(473,13449174320448047),(477,15970888681608),(480,2226731244092728627857),(487,34402785853),(488,47270107721),(491,23380216818244),(495,3877714062514761),(496,5984022775561750540),(497,5984763572326273548),(499,62215818),(511,4511953607518947994),(517,16245767637132),(520,25411275405),(523,4439649722876633737),(524,6169038598510728),(525,11759150178276422),(527,11759150178274318),(529,5916930096207273545),(530,2309813579994122501775),(537,16383207118022),(538,14321487285390),(539,16383207117966),(540,16383207115918),(541,16383071587470),(543,4349295636204831888),(574,14390073040969),(580,16317441463973),(585,14664815953041),(586,11969020535539732),(587,24203315861),(588,1968078747356604469382),(592,34021157524),(593,16796599290004),(594,16797136160916),(597,8192407150157),(598,4406370307436085),(600,22074144108621),(613,30914203287),(619,5912705703410438726),(631,2292092597885236783),(632,4331843912084823175),(636,16383207119502),(657,14584800116789),(667,50412608),(671,24202299093072),(672,539329297475363698656260),(691,33870086717),(692,4584082119786585259),(694,27953996297),(695,1080433397345789415942),(703,16383072353937),(706,12674016471191592),(711,17487962428086),(715,313806874611303352174091506820),(717,2272956331814239162006),(718,1025688344169342310921),(726,1108825958292836601350),(736,16524007526565),(738,32273436840),(739,8458015786717726),(741,7331287750703121),(742,13010573009550),(751,53304491),(754,12956179180864073),(755,11761420202711622),(770,33885903564),(772,17487963212982),(779,2183160955652041257),(780,17480564685887),(782,34421962916),(784,8950048985265297),(794,4439720709691367081),(797,17555861104815),(799,17487022103726),(800,32123737738),(807,6633563740605292617),(826,33886689996),(828,17351061129396),(837,4349789523479975567),(840,24192019029),(846,1034912703361480397316),(848,1607748180564536662731284),(851,33887201460),(853,8883330581113012),(854,11759150178275854),(860,8918855859934362),(866,50497644648),(868,13237654550507049),(869,1155105229335069224495),(874,8918235100058308),(877,10281334062729737),(881,17556413734078),(882,32274501324),(885,58556597),(886,7259960828305030),(891,25801310751),(899,4602589859456320674),(905,17626207213756),(911,13449172698825275),(912,8744182524478),(914,26267916753982),(923,620176450224264432103019170),(925,17626477223102),(926,8988952148672702),(927,17557085609150),(938,33885641449),(939,21247107213),(940,28506688165),(941,15283960237705),(942,32122949261),(944,16792828319860),(945,3699591021076489),(946,62212745),(947,207631),(948,65887403),(949,201493),(950,4511953607512106637),(951,204565),(952,17693180526783),(954,25854793257527),(956,4511425704498375309),(957,34426678943),(958,1182624552886484941225617),(962,28642218644),(963,3699591022661129),(965,217897),(966,1102436772675853519769238),(967,211759),(968,16589222919825),(969,6802631100274821),(970,4476745906692173),(971,41452090),(972,211767),(973,34007775796),(976,211771),(977,213819),(978,4265084945980945),(979,4348765596692325002),(980,7224499296082059),(984,1044117357796921472559),(986,222017),(989,201541),(990,13378667594151477),(991,207685),(992,22995357327),(993,7473132545280558),(994,189257),(995,217929),(996,219977),(997,8177645568496324),(998,213837),(999,211791),(1000,2292127780511710255),(1001,217935),(1002,8602973934139),(1003,50690622),(1005,213845),(1006,2256098984293591572),(1007,17557485093547),(1008,4477021458577493),(1009,64309897),(1011,7516303143849202714),(1012,24190681661),(1013,34276195994),(1014,17557084275375),(1015,32273436837),(1016,215929),(1021,220001),(1022,31855302285),(1024,24472538767),(1027,32806906564),(1028,16593392058001),(1029,11758256690334734),(1030,6415879905289354),(1032,15902170780814),(1035,217969),(1036,14527781246094),(1038,8495681051632267),(1039,4006951485453448335),(1043,17555867385489),(1044,2256100638004920892),(1048,26267915415087),(1049,14252498304657),(1050,12956179180851729),(1057,114357),(1066,17557486951614),(1074,13449173369913903),(1085,27971623559),(1094,17548072537759),(1095,6838367380127364),(1097,8600133716494996),(1116,8493750855220881),(1117,9058976347293836),(1118,50393631),(1120,3537200391620192784),(1122,17005708916366),(1123,34279874207),(1125,1154492870975979345218101),(1127,17551295594138),(1128,41759886),(1131,17556538482335),(1132,32677941928),(1140,31862131341),(1144,13288271072415),(1145,8606205913668),(1146,27017160837),(1152,24204103845),(1154,25546276491),(1157,32945055797),(1158,58038973),(1159,22992986767),(1164,15965241806889),(1165,34421688460),(1167,17624986626133),(1187,22590070824),(1188,17626208774837),(1193,4263986234944020),(1196,13452823030981172),(1197,6168417304649348),(1198,33885114060),(1278,4547242912362875540),(1301,16520352670281),(1320,25854794056247),(1322,2226585613083045338250),(1323,2183829662864013367),(1324,27955371141),(1325,13272833956532753),(1326,31855302287),(1327,16035036089990),(1328,17343125158452),(1330,6767377869733435),(1333,8812409392309419),(1334,33873282621),(1335,25786596891),(1336,32273978056),(1340,4620603911939643018),(1346,11759150178277958),(1347,24200643124),(1349,50362933),(1350,27425315465),(1351,14039614823044),(1352,2051487102957728377993),(1356,32805067460),(1357,42803341),(1359,8458017399951924),(1361,16519562064489),(1362,14175569232465),(1363,16240656590868),(1365,17419644021429),(1366,24474904235),(1367,8811377792983181),(1368,6633563740597686801),(1369,66431653),(1370,41756302),(1371,14179207291023),(1373,14521590422153),(1374,17693851636392),(1376,16314620021413),(1379,8456221539728951),(1383,13766481484425),(1385,8988453895183406),(1387,16447353732758),(1389,32930615461),(1390,31192879761),(1391,23398792854),(1392,4475091667943983),(1393,45700751),(1394,41492600),(1397,50690612),(1399,29583813765),(1401,23376050819604),(1402,17626207189147),(1403,16243074079365),(1404,4566453168409228433),(1405,8811378329081498),(1408,16589224230545),(1411,29703875726),(1412,33885903591),(1413,3897525613549665942),(1414,23380216818196),(1415,17626200897700),(1416,32677944012),(1418,2356327461936969899682),(1419,4406374602403381),(1421,22279223282185),(1422,49888910),(1424,4511425704498371204),(1425,936820893884306461102212),(1426,1021879335916472171833489),(1427,4476193597595150),(1429,16455824417484),(1430,31724754060),(1431,17557083487415),(1432,4620602808131479731),(1438,29979923596),(1442,29979923620),(1443,8988539551313567),(1446,8175708781978172),(1450,16386971770993),(1453,17692776320168),(1455,31733938340),(1456,1173569882257803485246),(1460,25945781294),(1461,17557486935697),(1464,8950049119483025),(1465,1173569424516829970999),(1472,8318657934755985),(1480,8495820638098089),(1481,24203315849),(1482,4186672297880359484),(1483,17482441617519),(1487,5005812439456777),(1490,50412688),(1492,4602165166627962513),(1494,16042559885449),(1497,4265433113078345),(1500,44124821),(1501,9024618896923324),(1512,17624045018276),(1513,6839054574894724),(1517,15968194599016),(1518,4566173758381432973),(1529,17549286530704),(1532,28096404105),(1536,16245767616140),(1540,24200636433),(1541,24200683572),(1542,13286391234193),(1546,4602555293816155807),(1548,8600956053803093),(1550,37558921),(1551,2273154701721228365991),(1552,16040145816205),(1553,14251951205521),(1554,4618313211499799572),(1563,32123737741),(1567,16243342526526),(1575,16040144767620),(1576,16034633436815),(1577,2374738492431379021457),(1579,17626457265823),(1581,15965778661437),(1582,8601302889474189),(1587,4477021457526846),(1591,17280317884556),(1592,33885880380),(1593,14589760940097),(1596,8494097942265489),(1603,12392904609957),(1604,13215378764384),(1607,17418833472196),(1621,13378667734673980),(1622,15968196184168),(1634,32930613901),(1637,8989364453469855),(1663,21915288129),(1672,1206512725327685582138511),(1674,2201175560589974042),(1675,30783137451),(1681,3627732330212834961),(1682,16245767637147),(1685,4258729339753898044),(1690,4331843912636899470),(1693,19493323295),(1694,17557486934716),(1695,4620072972751502383),(1696,8598475708082700),(1697,4204722221812357253),(1700,3983266372935182),(1701,2338025326462555755196),(1702,27702433451),(1703,4584117853912882256),(1705,4296968094116378),(1706,7984500742729),(1708,16524007542981),(1709,8811378329066123),(1710,3897878008632518801),(1711,34404386956),(1712,25199165),(1714,16868545252552),(1715,13449173781479983),(1716,25543124622),(1717,6597218146119605291),(1718,61429403),(1719,4476744293709359),(1720,5336524291745534481),(1722,14317177346187),(1723,27836912270),(1724,14247790450827),(1725,8636695164577960),(1727,17694120313023),(1731,16243072508036),(1732,64317093),(1733,32930621074),(1734,104107),(1735,22183746186),(1736,51728549),(1737,2272956331818542517910),(1738,4294759441364491396),(1739,27432946341),(1740,17626478013630),(1741,8953355325263022),(1742,8354875116201114),(1744,61429389),(1745,31724750988),(1746,26488164517),(1747,199463),(1748,31852927625),(1749,64311461),(1750,17209454072986),(1751,24203315853),(1752,8495816741830289),(1753,24607800986),(1754,17349582608037),(1755,51734693),(1756,32927468164),(1757,17349583166180),(1761,32527967890),(1764,8178677569393288),(1765,4511953607518925965),(1767,32273978024),(1768,16524545202344),(1769,32241630737),(1771,38609037),(1772,17694118477491),(1773,58133347387),(1774,62215821),(1775,16868545252520),(1776,4511425704483954829),(1777,2365533029099117038225),(1778,27419548298),(1779,17626477194911),(1780,2347067285604872574606),(1781,25543126155),(1782,4477021452532796),(1783,51422460987),(1784,47395929147),(1785,7084037223291013),(1786,25817284648),(1787,2898338761752727808538),(1788,213885),(1790,26267917779511),(1791,9024618900069052),(1792,211839),(1793,62740111),(1794,8460705126259886),(1795,21380014731),(1796,7507627441210527),(1799,13378666921755195),(1800,8988677133917858),(1802,24474904213),(1803,15147331840165),(1804,8915898636247692),(1806,16797136956052),(1807,16796599294612),(1808,24204891813),(1809,14252096437905),(1810,8386822673037359),(1811,34289608370),(1813,4584536213496558645),(1814,4406375551901751),(1815,31320002725),(1816,5912916810046411272),(1817,62740106),(1818,34139102271),(1819,3753621794744725045),(1820,14252499091089),(1821,24204447889481),(1822,13237654829449801),(1823,25854794588745),(1824,66431669),(1825,13237930111316021),(1826,4262332938867217),(1827,31853726340),(1828,65885834),(1829,2291985805800398353),(1831,2183724731851632169),(1833,14038137640073),(1835,17418832677012),(1837,4476742682307092),(1840,4476815299088958),(1841,32805067412),(1842,47270537),(1843,12956179180855337),(1845,32806906549),(1846,13378667592840757),(1847,31320001156),(1848,8989358008655519),(1850,16245362603660),(1851,16386692306598),(1852,2183831380850931753),(1854,4265429349732917),(1855,17557486923423),(1856,8918858820065980),(1857,17555867406990),(1858,5588619561847771670),(1859,9024618898758332),(1861,9024618900871373),(1862,2183725624265304617),(1863,17557486927023),(1864,11548799724179985),(1865,6020791612624900655),(1867,27425315460),(1868,19364385929),(1870,52242568),(1871,24184390205),(1872,27970867857),(1874,29038552712),(1876,8670227180917398),(1877,2183901755377496144),(1878,5912387943879447048),(1879,5984586550283639308),(1880,66975425),(1881,8386479753870990),(1882,25854790905911),(1884,1145039690876508902609570),(1885,51304494647),(1887,41492538),(1890,16519565472361),(1891,17557486919327),(1892,27019520145),(1893,32400052881),(1895,215881),(1897,17418838702235),(1900,25854794568233),(1901,51422460988),(1902,47395929148),(1903,6637756668874113588),(1904,11547633910583816),(1905,27955369608),(1906,23932512403),(1907,25854794051639),(1908,4263986241497620),(1909,28367202948),(1910,3500504125148569220),(1912,16731107859630),(1915,4477021460677180),(1916,61171877),(1917,4477021453319221),(1918,34013014181),(1921,55912072),(1922,49888922),(1923,6838848416464516),(1924,6363379435918087194),(1925,16383207119558),(1926,42810433),(1928,8949361646300724),(1929,4582425151189888142),(1930,15828877396617),(1933,12529940123279),(1934,33864360060),(1935,6677217972756),(1937,8988395661241998),(1939,32805062837),(1941,27417975428),(1942,16588827087505),(1943,17350254516970),(1944,22962928652814),(1945,7754883076790411),(1948,24206058492433),(1949,26267917808238),(1950,16317162541221),(1954,20036262538),(1955,16245767606917),(1956,44912271),(1957,16808968735),(1958,26267915417135),(1960,17557083483807),(1961,16042700678281),(1963,14038138165892),(1967,4566244398649936060),(1968,8811378313599627),(1969,8988393650863758),(1970,4406377430949941),(1971,16524814698700),(1972,4265431905122384),(1973,2217796243169519673480),(1974,13378667591008827),(1975,181071),(1976,28507736741),(1977,25854782762537),(1978,8175708781453884),(1979,2032968233056112547972),(1980,22967089928777),(1981,9024756740364988),(1982,8386822136166447),(1983,64825480),(1987,25924320133691),(1988,29035407495),(1989,16383207118025),(1990,19364911748),(1991,8918239394499204),(1992,33887211188),(1993,14183622296145),(1994,28507685469),(1995,21247109770),(1996,17546997218948),(1997,47249981),(1998,27824827531),(1999,8175701650066953),(2000,14179604701327),(2003,30648912525),(2004,8248834508279973),(2007,8988604248200390),(2008,4619862287038059068),(2010,18973568281092),(2011,32946890917),(2012,16866929109171),(2014,16589218718319),(2015,17626204326588),(2017,21381063303),(2018,16243075139725),(2019,1985003053085659662),(2021,14179603651209),(2022,11358212528261),(2023,34291942047),(2026,31724756132),(2027,4403303646150344340),(2028,1211282344353003178647202),(2029,31452649093),(2030,17479206497888),(2031,8388202045202079),(2032,23529862289),(2033,13079533877773),(2034,34421635597),(2035,31856872068),(2037,34409108644),(2038,26862453279),(2039,7332601490144943),(2040,33212944009),(2041,8213862748890262),(2044,2328621563323759043738),(2046,32930613892),(2047,64309909),(2048,16792829892724),(2049,25547327118),(2050,31724754084),(2051,25277581452),(2052,16588423123601),(2055,17626205091995),(2056,28635116691),(2058,8736113980983),(2059,3887010409665836392521),(2060,17062721079),(2061,2292126543291644975),(2062,32259498045),(2064,61164173),(2067,17349179185317),(2070,8811378326978195),(2071,6505733887642307588),(2072,3536813637321914893),(2073,53552781),(2075,32399237772),(2076,49888915),(2077,4472546357176858),(2079,32945055924),(2080,14321487258247),(2081,17620133003855),(2082,17618139438751),(2083,15969947823752),(2085,1173497366922792041531),(2088,53560973),(2089,31856872077),(2091,12955628208951855),(2094,16593392080073),(2096,17555863730335),(2098,34409105548),(2099,16314218419850),(2100,3897878008634878097),(2102,2051487103508289498246),(2105,4477021460683864),(2106,8493823476189841),(2107,8953350884220480),(2109,31853726345),(2110,17350255041204),(2111,17350253701299),(2112,31854513807),(2116,9024755113737873),(2118,16797136145029),(2119,31182898824),(2121,14045251968653),(2122,3735817413582200452),(2124,24204447887437),(2125,24202298040397),(2127,21380013195),(2128,3970675299255402129),(2129,14592727393421),(2130,31856873637),(2131,3897948100085229713),(2132,25855600667189),(2133,16243347245118),(2134,9024614859627691),(2135,16241731913778),(2136,24474873907),(2140,21231858705),(2143,62741675),(2145,6625946055496231),(2147,2365748391472712939570),(2149,6626366560434223),(2150,16524007557193),(2151,17416687291012),(2154,27425327757),(2155,16524545464485),(2156,16524537583269),(2159,28627772037),(2161,25952075406),(2162,24206058500176),(2163,24206058496073),(2165,24202299088457),(2166,27417975433),(2168,13449173906783279),(2171,2207815068129582718086),(2173,34560663617),(2174,14037734197265),(2175,34556985024),(2176,16447352950406),(2177,7049397632553526),(2178,10351839440555529),(2179,6781870543362646104),(2180,31989778062),(2181,30645766797),(2182,37782047),(2183,17350254516948),(2188,15829951401609),(2189,30645766793),(2190,13494295009348),(2191,2199312272033107221638),(2192,16036109831814),(2194,29583829157),(2195,17692776288423),(2196,15968196171880),(2198,16386434642598),(2199,8953350879502959),(2200,61164169),(2201,29979920524),(2203,31316855437),(2204,45700749),(2205,11980184308365),(2206,31853726349),(2207,12942114310664),(2209,53549703),(2210,8175715633625129),(2211,14179607584389),(2212,47270111824),(2213,4566244057062393994),(2216,31860279949),(2217,17626459618958),(2218,31859496607),(2222,9024610562558596),(2223,2217904083270107237518),(2224,15693992249988),(2226,2256100635178203156),(2228,8598481078889020),(2229,11759152459977801),(2230,17488635880619),(2231,4620072841106716719),(2232,33886691565),(2233,26267917517371),(2234,26267918565943),(2235,5075293753867280),(2236,17345812687424),(2237,2292092597885243945),(2239,26267917540414),(2240,24607800974),(2241,34141727807),(2242,34141723711),(2243,14114511200901),(2245,2292092596138572814),(2247,26267914632251),(2248,7085277404277908),(2249,1163698193149439382459524),(2251,24607800977),(2252,34288004767),(2256,16244152551492),(2257,23931201683),(2258,31602348200),(2260,16519562056264),(2262,25817603135),(2267,25303962918989),(2268,34136949311),(2269,12392500368516),(2270,25815449643),(2273,8878850631330320),(2274,11564224905768),(2275,16513910227521),(2276,62215823),(2277,4566455164511287461),(2278,8318657665518213),(2279,1792762621682010100868),(2280,8813030826404517),(2282,33738538646),(2283,6626366581143599),(2284,29583837332),(2285,7445971504156669466),(2287,4331843775197945998),(2291,51035544123),(2293,12938356226065),(2294,2310156276534587514027),(2295,4263986240721461),(2296,34404333103),(2297,29583829621),(2300,8388202044415633),(2301,22994559117),(2302,7331287482267665),(2303,34271477393),(2304,14041762306697),(2305,7331287751751697),(2306,14041762306692),(2307,24202298039885),(2308,62217387),(2310,12938072324113),(2311,30648912523),(2312,17418427662989),(2313,6697629893874318),(2314,8987161398162573),(2315,14316377285260),(2316,33887213268),(2317,14315835168901),(2321,4006810749039628455),(2323,31856872085),(2324,31859758735),(2325,27954057233),(2326,8918854247750298),(2327,30645766805),(2329,4620602260527876796),(2330,17623356334633),(2331,34273574542),(2332,32273420451),(2333,4349823607406954632),(2334,2217814681019461767318),(2335,13219680297102),(2336,2051487103507484191878),(2340,8457464685326960),(2341,66125435),(2346,12399071323275861),(2347,16524545215688),(2349,21998972466735),(2350,17557083483823),(2351,21237908033),(2352,4265433113081929),(2353,9059939213194382),(2354,8601230931712085),(2355,4620675245452675272),(2356,4273677879862145104),(2358,13378666917823035),(2359,8743630961723),(2360,2183407450398947383),(2363,11056285351697946),(2364,17611281731601),(2365,25854794043945),(2367,8984060284158529),(2368,25854790904373),(2369,17557084270255),(2370,4265433515735120),(2371,4406377435939408),(2372,8883743293020852),(2373,19358859841),(2375,21590415013423),(2376,15970888681617),(2379,17475986571841),(2381,16512031179329),(2383,5604229980380176),(2384,8495679036007052),(2389,17475991305313),(2390,16802415165),(2391,19352814138),(2393,13237930103434805),(2394,16317309628629),(2395,15829951401615),(2396,21231862330)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s32129,get4 s32129 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s32129 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x24f4793175879124fe39a12b47930c8808a0c48792778893e2c88e624d58b162ec9c062e1817e2cc8bc3865999d2ece17e5fa999e10799292e1dc061014b2366e8b176b093fd2b0d48295693fd24fcac224f44070c484065964ac30228ea51e4c32223581a61e39066820899e247893e3948e620bb8a0a1e4493f52093fe2b093d9247c78e235a0820c88a5a36e95f21e4c2c62c8461717e93d9126cafa6dd43231e4832224f85e20cecb7e66e432324f85d61e483222c5a2ba01d87410c8c08a0e4833a1268b161e481461858afa1d099ba05483221fe85ae82193d1185c14619e449b0ce879212681466b099b9126c7920ce849a24f85d5126dd3e66e433b24f93fe24f940e247833a296893e1e4808a0c49b6e126861605485d68ae461770c8616501433b24f940e0ce891f36c93c50cec93e5018b16296879202283122e1832e0cc861623581a627c878e419a08225e899a0c89af22474323419897a1e39c46235a082051831205383221bc833a3ac461726e940e0e4a0ee4fd9e7622690924258fa63fda29229f86d227486168b593ed0c8ca5a0c488d606989f21e3906682097020c8897a247c91e2c84b872969b224c38b8670ca27a5c04b87503839283b93f679d889a424902e7334b1724f85d62c58b8628b9fc12e1c7922968a7a38b96ca5354b1729687928568146710493f0228b160c4893e1e48c7e0e4a25e6824b170c4893e02288d6069878e419a0826f4956a18d8b16267960d24fc64623384063c947931e48b86022893e3a44b8715b8791224cb8651488925074b8722f889a50542930a486651e4c08a3a845772a6879215d48232969b220cf882209ca39518dc14e0b18f51022c8ee0228636053821518dc8ee0c4808a2e18636085828e0b7a27a6c89a490a3c8ee085814e0a34baf3a68cdd2e1c07601a8211139caee336428f55a94a9022c08a139880a23ba42e0a345df2cf80450a3c4e6022880a2be88ee88d821d022c4e629488ee0a388026c8808a3ac428f0a388ee06583122ba85dd0a3c4e628288ee6db88167d39b5e2a28aee0a38cd92cbcaea6d244e71398b2e0059c8e0b0891a06981a223b831229e9b220cf86122a18aee3368ce62ec85012cbc8ee0c481961bc818a90d8039139cb2e13988ee0ec8cd9139c18a065831213988ee2e18b2e2eb8a2a0a3c1a6068819623b83126db9bc620585de7d3828e2a182e22ecce623214baf23b880f6db880d2e1c18a0658bb22eb8b212dfcabe4f185be5024b2f23b8b2e829a4367f34b2f06281960c484e70cb84e52cace9a1d04b2329ea05a2c5c31200e86f20218811139caea00e433b0c4833a1399dc92bac4f61369dc92afc5ca16b93e516dc5b63354abb4b7943a2a4c2fa4fc43930e48a922a592ed2a4ca920e4d4024f794922ae83920518ea22af948e2b0c5b266e4abf5248a7251e927e2ae83924f7948a3a8a2e64238fe226e82fa4bb8abe341a20d2afc14657a8c412aec5fa4f743934e2948a52483924f74ab7199869d2a5c0262a54aaf73b84692a8d92a89ca4127109b452a5dba649f4947251899102cc0b250092ee2a4c02e51e40b32a494924bb80b219d8ea502cc28202c938a0518a7249fa3fe4d693de56f83c616b992902cd47a36e84a602ca53602edea219682828cba0720ba81a67789b861579a2102cc4a651e948a26e828244b86764ed8a7249f9c0e8ff958e4f7865651a890e271869e8348e5e0aa80b202e87992a4ce3a87d4a8f84f803929cc2fe51e4a6751a946e2d29419293d6965a883e65a149fb8a5811e80249f71f394f1279d6ea0fc96fd273c3f664b42d30b499ed264c976160493f6d581125dc9b2272b858224f89920cf8a8a2be9b4225d499324f81125dc9b2272b858200480761f389778b4a4ca1029a8125bc5660cd493f0448566056492f800a2d28189a810fac0264a342d30fd9939044c1460449b228529b5e0b4411300983ea044928d1a0d25e11f9261126db228529b5e126440705485010fac3ea264921a25b892e0519b5e7e7802a1a2855a25d868281c86f224f89ce38598ba2018405273dc6a61f4993908806525dc14600a800e10b8682140496f0fa981a058864681c868a051897625b9b866c58dbe74549770fa892e6068162486814600a88ce01c807a6d7868a38598ba101c406160496f0fa892e051802a23380726d7868a3cd954e85784b6626492f051802a89c9b422338a9a003896e47843eb05183ea6c8a14a0b4c92e56d920272b85820b4a4c90fac68a0fa896a48d496f3e0a1c60dd496b8aa8646904493f01c9e8a7c6811a468493b643815924ccbb6011401f0079dd9247c01e2cb490b007a14d0b5c01e0b548d3007a129233c01e5e948bb0079629218c01e591485f0079a45216c01e59248570078ef9112c01e112484f0079e0d210c01e5ee483b0078e6d206c01e38347d3007a3251eac01e8e7479b00789311d7c01e70445a300785a1134c01e1344733007911d1c6c01e850470b0079fb1) (ReplayFast.packedGroup 6 0x359939206693821ce936d066c32e05d938a580937e0a093864e389ba4e480ba00a840619d89c663ca1be21685724db94c20968da65b6801e0b5828e0ae9a2a4de41774e182ee496817622c88be226937a4dd9c724df4177066939602d82820bb925a703802a05d937e01b81a66118fea3fc82de55a93763ed902e2828a2228a836e1788856305937a21d9d3a1c1823e1e695e64e041770bb925a4db8a620ce933602e936a17f8c223069d9208f8d2a4de8a3e255817690389ba4e341771e28fe63ff8f323e78f6a542867e259895e05d4d2b03f802a23a89264e0837b26a8a3a8a4837a3fa8b423ed8d41306cc224dd85e218fd02640d8f9e3fd9d262749c75178cc8a76f419b0bb925a0ce933602e936a41890963fd806e066937d0cec0ba4da936e0ce939675d90963fd85e24df832e01bc282611938601b9375178c0ba0ce93960bb925a4e1819b306936e4da9d764258ff636c8c8a00a889a18fa2924de9382249819a4dd89d2178433b8ff832d02ec0ba0cbd25a0bbc2fe4e140bb0bb938a34a829a02e93964db85fa8cb82ea4cd81a63078c7e67140bb02d80ba0bbc02a10186760bb93962cc8e8231d93860bf832e49642ef4e1833a3548e3a0bb937e34a829a00a86768cb869e4db93368dc938214082e281c938e3a68db23e88a3a00385f64de86f221e8bf66004d5338e82ee4df8d2a35482fe496a32e4cda37269f4d5334a829a8ea8c160bb937e34a84063549a4210186764db94c236c9bfe18f9379354c5fa4db42ef4e1829a34a833a06982ee6b482c63d34d2b4e18d5235f8d2a4df4d7f17a865a19493964db8db24cd9bde8784d53196865235493764e1939619d936e36c93360e48c1e35f8d9a4df8c7e2269a9d366c65a1948d524dd93864e593364db86f6366937a4198339366ca3e22c89de4e34d7f35f937e237833935fc63e4de88ea0ce4d5319693964db8db2194933617a829a4e18d524df8d77309a1e242490963e98ff68b589d28754d534e5806e3f99c024ac839234ad6020ce406f7ce802a0bf87a2496937a06988d61e382de55aa08201b8039349dc0e55a80d903bc0ee1404c2b0c58c2915dca8a15d436336e8361346c0265b84cef01d8ced316c02666543d70f5a0092a9caa63164a4b2928fc133fccfe8b640ab0c580a924cc31a24c472f2208b561a989ba1bb872e28e9d9e3fb8a7d340c0266ae41cb072a30533bc4a64654cd7114a3d91e0c9ca1e04cbf2468ed91c2e25e0e446db05187091b5c6d67b886da6d14caf773925d328cdbe1a54c9b1a5838a38b4c8701e815531ee27e5bd417305c934131cd6965a883f65ae4c676c89c8e2054c5f5969b1e8024c5b2a78a8675c4c43596a44e8034c2b7d080a92ffd6865a884025ae41bb02781b92f7de964ca41e349a92524a0928a4a189be2d598cd074c1d25c481e25bc483b2f799e1074c1d220e4bd35c68bd25bd4bdf10098852f4c4025c24bb30d28d4d2c6c4a214344e72be84e502ac11602a8039141c50615b85d524ccb1a24c432f0a6865a3bda3321408ea656b832d2e6dc060854b8733f8dcd222d43649d88b62229669247ccb27a88e99078c1da5ba41d307881d120ed73e5fb460b32b8cc620e459f182859e53285f224794cd2ccc0b66f3453302aa0d911ac52e14a846911cc53211c454b35e8549221df2650e8886514453314c846d2c8c25a00e491f0be891d273c0fa188491f8869a7651f47ab6db881d1e4ca3e1879d76825908a22d9bf28f39299101c40605195d64dc45e338f8c1a4248fa68b5440719d85d50d8dcfe02e433b0bf9259074d7ee07497890cbccb257b965906dc32202283620ce8e52398a17e17581b6126982a8d6863506dc3220ce8e6202283620cba17e17585e239683122479de210181962e19fce05f80162cc9b860a0854a8d6999e54581b5101c3220ce8e6258e432f0d8a17e05183220ce8e620c484060cb850118dd99e27399c1101c3220ce8e620d887921019b220228afa1268dfa89e833e296891e846807e24b931e51386d251b93d651a93522268b4e16b8f61178c31201a85010cec322022833a1268a5a36e85d638a84fa178461b036a235178c5d666e85db545937216b936d0cec3620c8808a0ce814617885da296891e3889de22c09dfa354433b0c89ef60ce83620c88b862dfa2a68d69a410cec32239985d674383390d8c3620c88c5a319865e068808a0c48a7a1868afa126a14a70882a20cf8a5a122891600394d687b461b1868322316865e068831218d814e05487a918dc322197965a48283dd186c3620688b990d8c5d60c481a20c8865e3169ad2022861a12683626d09f9a0c88312068865e12b436359683621bc461b0c88dba2968c660c4863638c8b021868346662a39a6c6965918dc32236e8a5a19781a26b4831229e8afa05f85a22458dfa7138636124893f535a42518dc32236e8a5a19781a26b4831229e832e53586360d880391e4c3228ff87911eac7aa2828a2a0c8865e0688312)) (q (ReplayFast.packedGroup 6 0x70b86ce18c9c563eb8bf63a3819a27f496316a9bed165c2ce02c82fe4a0925e3598e72258926a71ea4c241189da2758f42498868216a8595258c2ce02c8ea60bf925e39c928226e84a60a089ca258a322498823e16a92a649d991e34194ad258c9ba12982824978e728c8926208f85aa4a992761ae867e258926d39cc5ee4984e3738d930d39bd4de4b54b230998b21152c65a1524e674f6948651f941e36c9cc1391d2ea22c92dd152c29a152468b1a285d538dd39e0d39341388c29e4e24b8f2e38e220029489388cb8e00294262d4932916ec5ba0ce4507141998a5964e1f3c398f9386db426d14457113845639e4e1718a9569383e51651f4e0b0bf925d028c09e02884667198475380c3120c6a00937cc7fa3024d9b0e7a23120ec83a66944bb12e9789360ce3238a86963a841e30bf81e1050d26605093f127fc2be6d080ad06bc2c606b82dd25cc9a291f41e34a181e24a248d34f8930a2d593c9208c076208474b01d8dad1acd9a25c299aa3c398e91a4d6765a883fe5a143d70f586772ed8b9e802452316f92610a4c09e00e41e30be924e1a48522497a2ea4238fe218182824278a423688dd219d8e3a1ac927609a89c615a82b64a081e203d89ba7738f0a5b98d06460926e21e9c3a1d288822808a0a49c82de7829fde0a488d11acd25e181a2ed1a4c556148c01e00f92810c3df0e148405f1a4805e1ac830e3dc414705183b76db856a6c841470ed84f6051477b59d96a210296b9051c3b613e8145162ccca86c41470ed858a051890e1b485ae4f5414705196a10eddcca25c89861de8aee1dc8d820ed83466a19c5d0edc07626189720ed9cde1de43b726189720ed876e0818162261897237c89fe6d79f4e2bb81061de49ff37c8d9a286898627f89722079fce913a14a01a9a861de4df3286898627f8972380881e2be8df2052877937cc1462be8df25a589122da9e79380cd9a1fe814623aa3f631c4df75a58df359d83f25a84d9b26189721dca2621db4d8301f9dd5325c38a5354c0f22c88ca49b480f50e814249e44c712e8c9666c83fe62444bb66983fe62140673608baa0198c0e2be880e37c8c0a3a28cce1a28cea12e8a5e899831a904a2da1f394d6004812a5a888ce0858d9912ec066302880e3608baa3038afa2bd8df22bc868a3b084ba793829d12ec4a668b8df613184ba6604df761d84b261e4df337c80661794df33608baa0198c0e2be8df125ac02678e40673608baa37d8c062b8a1b20198fbe20397b615b896a0098aa137dcd822ea83de37380122fb8dae3a38df3203a0c9373c56e0444d83360856e159a149366de3a16f9d7d360cd9a3604daf8b08345366cd9a1a2880e6af4d9b0518279360c80e8034d3b8a89fd5328c72a34e480f00981611f9c50e12a829d174dfce20343eb328868a80383ea37e87e617492ba7c8880a2018d2b09aa3b11f9cca20fa8dfa1598d4d174cca21a2968a8038a4e0fa8dfa17487e634a80260588d3254d86bd34acaf283e8cf26e58ce91f9c68a3288a4e803968a2828a2e0099bc21f988068ec47e7058a00d174c0261a2a00e32883ea37e9e5e2e88d52293968a6f0a00e37e8c0a2018d528eca21d173cd526ce9ff23018dea6e543eb15980260fa868a328a00e05887e62019bae3548a4e5a295328518d2a1738dea3ab8a310fac0261a28ca23a38cc615985ce15b83ea6568a4e5a2a28a8618eb617445431508d8135fcdea5904d53381880a3024d4380398ba34ae00e16086e68b44ca31a2a009228cca255288a2514494b7eb89491eacbbe0f887a9340c8be2319295173d8161739e39328d54a49e4c9b7248a31306da5630683f61009869306d9720f998c92a5ca9602c4aa3572928e2d38391257c162055880a0469ab637a9ff121dcafa917485b2d597151efcbaa813416b2ef8ed205a432f0cb9fd51e4c11e74c45e31fe81610a7c29e0bbd8120bb43e30f880127f3448f9049fa9101d9ba7f2979d0a7c48e4e1936a29e833a0bb81ce00a936e1018e8a3a3938e4e5939292589ba788861e75d9f360a7879242288c24de9bf24dd995621f8581101c33a0a0840682295be4dba3e24cd448f156833b00793710bbc01e0bb93710cbc67a82987410bbc026496419b2a681990a3dfd67d38741096ce2a3288e25066caaa326417716b83c62a840bb073816101bcbc61ef401f543801e4e580ba4da936e75d90963fd832e346806e28b937e4e390963fd908e3f8801e05d938a066938602e936a101867626e9dce3a6a40e3419d024de401f05d938a06693860cb80ba4da8a7a00a840619d8e824e4938e2908d664db94c217b8da61ce93820a089c68ff9602243869e63ca1be34093364df8e5e4dd825a6c9a1d600782d68eb8fe60aea3b5066d3864e389ba066832e02e936a101936e0a3939675d908e3f89dce34195ea346428f4db80ba4e3936a359819a4e1832e05d938a00a84065b5a11269e826e4df93364de9f2a220a50a3418e26904848d066c0ba4e3936a) (ReplayFast.packedGroup 6 0xef45b70448bb28028c4e38e8a9616d844266c81125fa81120df8c8a63a8357025835516dc1122ec8e02313897216d8e7525cce8a2ec8c4e25c8e7e28b82e65d249733a289712eccb9a14a406704480652e6c1127e2473b4c7932a4c2873a4cb4b930098e95017c9220174b875389b412d1caa251e4af30098acb51e94022a8c2fa02c4a9704499ad2a0c06a366839e2a1833d292c556007499352e821512ec11212e496f044968a2939bc1252c112047811a5a28a4e6e549470449fd5245c0263a945df0448916293831a2ea8045147c1122958d726d68dd670b96890f2c98a177420f2fd8076059811a083a0a6375816289e83122fb81462dea01204088f2867851e0f286fa0e249370448cce66e48cf70182191a3c1123a69fd50d0c1123a79fd50afc1123a99fd502bc11202b986e0af4017044a00a044852a0589bae005811e7a281561f9807a1a38342692974a6d986110d0c11214a811e2ff96be7a287e66eb81621fd88ce28b86121558341233c7f604780491a3e27214ac1126d140170449b460449b0e044868a047802600580721f9852a1a3468b044a00914ac52a184c4a22aa83dd175dab674c456f220895694245677b787a1066c19a4f6429301881160a4445370182ea11495ad044c5d615b8111123db1a6dba39a207811e8dd438f669969a66c434b1fb807a90242872bc827b2ea8c0108dd2e651982fa1b441874f885ae501418388193b5019ce82389404b6c68c99009c28601280261e4856e01280661a29b461599725001c1820018185012c56e0a1868a019827a6d18bd208d8e020d2848e19188ce012807201e86121f984aa14384022528e226d08b926e7838e0e1932a45b95422b28b4a2d1a4ca342a3422f68a81184c68a0a1827a0199b460479c921a2834a0a1827a0199b461238e02233807a01c9b1a6068bfe5af9b422aa81621848a0a159a3b281f44bf12f82190d2c27a0a1868a0199b461598936009811e08d834a7a284aa605434b15982861a280666d1811e009868a6d1928e2a5815605895ca2d3834a6bd838524dc02604782361a28e8e7a281560588bb21f9438f19d9b9e0e1838e6238c8e624427b019868a15b9b226d5977209e89922718945204c40a5ba480b64d83f666947df0fd98211a1c4fa66246630459f1a0658039158deea66942871a2806680286621588285198c56e056449f16f802d0fad9b668083f665142871a28066596a00a09ec07625b408364d83f25e240671a283ea019856609e890e294a24a271a56a803a2660a18e8e0208cf25354083019827a29483ea1a28566892a00e6c6828633388122719c3e02086868aa428709e89c60198a5295a83ea1a28566892a00e2eaa2660d2890e009836a1278c0228b81323a18dfa90489426a588ce2c8828615ba47a2a897b509ec5661988e0635383ea159827a1988a0a2e146630fa868a159827a8998692803866228b94d5198c0661a283ea159827a8039b1a89986921278a323a38cce9448b85127c68a0fa856680386928999b1a28c80b637a8e910fadbba0fa80266ee8066202849e1a2828254d86868a8856e15987de01c834a47a86621f98d4212a953e2e298b50fae2a20fa47df7c684ad160c0762be895d138c1320048a321f781462408dcd020ce8e020868a13888060099e3a572858224d826a3b08d120a745830208e8e3a285821a8868a15b9b221388bc60099e3a5728a4a479855a9559fb9138c0266c3422f138822d1f7c7de1fa87fe35c81467bb44df6679fc65e0449f08d84da09e82371a2823612784de6d1449f08d849e137cdfa137a0fd127c23633d831e1a2a00a5af8bfe04784de2e69b1a6d09c9212786112e6c2361378cf68199b85184ca8a28c85762948d4508dcb9a0198236184880a2948b871a28ec21a19e0a2e146132e6868a184a00e3478dea7588cfd347c68a2e68612803a2661a494d52e1c58200985665728d1e60546132e69bba01987fa20182361a2968a0fa8a4e1848fd66e58dea2e1423708d855a159849139cca0a5354dcf0479e652e6c5662e644031009a010d0db1a0d09b41100d89610099b52e6c68a802855a55649ff2e68cd91b3c06a7f345df261891617746334f685f24d545e706d965e0c844bf7018cd90bdc00a4b6419b0bf93c500bd3da009926200b8026498819a4f682f64f99f9e85c42f7066802649893da37485e60bda0c24b4420f2fd8065044c112179419b4f6855a4e693e226e820e06680664f3802649888b684d8fee3f885664dba56652893e63418e8e3738e25083c20e0099261083c02e4f6419b4f893ea4f6855a4e68d6a0099d7e08393e692586ce06685663419f36414420f4f880264f6855a75f92624fa939a35a90e62fd8e8e373a01e74384be82296d236793d218c889e083402f0bd802e4b446cf4f885824f98d0e009926226c93ea35893da156939a75fa50e390a0e621e889e18c8c167ef93d1066c55a4e693e226e90e6294802e271834a735900e233936e))) (q (q (ReplayFast.packedGroup 6 0x1a4c1121a44bff0448bfd131c1121314d830448d8142dc11259e47e704487e519dc11219d4c730448c7105dc11205d46d704486d52e5c1122e54bd30448bd1306c11230650b304497a1317c1123174c430448c410a3c1120a3432f044832d096c11209650af044a2b927dc11227d4a4f0448a4d27ec11227e492f044892d429c11288e50a30449f61137c112137483b044883925dc11225d46370448635420c112587464304486412cac1122ca493b0448939034c11203443870448385032c112032415b04481590dac1120da467b044867905ec11205e5073044966141bc1126c350630449849414c112863441b0448419410c11257a4cef0448ced108c1121085023044a289104c11210450070449c493f6c1129064fd7044a3d53f2c1128b44fc30449da51d0c1121d04fbf044a0c93b0c1123b0443f044843d3ebc1125964fa3044a01d3dcc1128eb426f044826d3dbc1128b744ab04484a93d8c11271b4f5b0449a793d4c1129194f4f044a3413cfc1128994f3b04496893cdc1125af4f2704497b53c4c1126564f0f044a1553bec1125dd4eef044a0013b9c1127df4edb0449ebd3adc1125ec4e2b0448e293abc11268f4e9f04499093a5c1125ea4e930449a4d3a3c1126684e330448e31389c1123894e2f0448e2d3a2c1126964e8704499b139dc1126874e6704498a9376c11260b4dcf0449a15371c1125a84daf04496a5366c1126674d730449a39351c1126844d43044969d34ec1126604d1f0449a51342c1125cc4d0304499a933fc11266d4cf304498e932fc11261e4c6b04499a52f0c1125df4bbb04497092ecc1126544b8f04499292b2c1125fa496b0449a5d204c11269847df04499151e7c1125cd477b0449a251d2c11269046b304486b260b46f35c683f65bf46b31f79835192c8125c646470448a962f686b1180d9e204499a6102978900bc1121de4027009802d156c112180402f0448aca380840619e9b422a28a9a2aa802e1bca1aa127cb9a1e79a0500bcb9a12781121d28aca19e840689c9b422ee8bb6192802e527855a4ef861e855864625a474b0448aca19e84066d08a8a1d24acb04480262b29bba1f3a0ca0048afa36b4acb044802634e8741257d7f60fd97e1252c112296838a1bc8d2e38a46f3044838a05f9d0d189c1122f083e71a2895e1898ca21fe88069488c6a2ec868a2fe894637e8dea3288cbe25787fa189894a1bc83e615a8b8d1bccaca1bc90f6224a4925224cbf421891a32f85cd2b2d12e44d912200288be4b6494b1fe867225298a62bf496f24682c2173467304486710f9c112694996e0f998c5252c8922b24627044868a2518dea2578bb231aa00e30e894a189856a2e2462737e815225b8dea201862532fd08608a8cbd189d086189825632fccbe143496f15aa471257cca22ec89461a28dea2fe8c6a29681121fe9086293867225b894a5d2895e74c81120a0856a47a8b8a31e995a1caa351328c1128034c9b1e3902131ac94614bc68a2fd852d30ec11280387fa8024bb30448bf6802452f2ec852e3a84c2b1c08c692f0c0267f54bb3009894514bc11214b8e867f5452f0448dba803a00a2528a4e14b894637e833a29d9b960b2811232f822a12a452f044a00e802880636e87fa2529a7a29685da2ec9bce37e8362044833a19ca00a803896e74c815612a98ba14b8382044829a2b2855e47a8d028b495712ecc112293a00a29d8dba8039b9617682c229684922ec896e044833a66e8dfa12a4bb30448a4e8028a7636ea00e6e582c200a87fa2528152198802a0db8219225e0720c580aa12b419b06692611add12267f90f1113d32251f941e2d58e650f2c3ca28c442b081a401107c11230e430b67a82a367687225c740c70e282a23a6404f322844e3138c3e31289720df8bc232e8cc2398830a61b81122a599aa669999e5df87b601397ea901841e63a9e2a5c2872a031441f10a9255013c1122a58ac65df99a655b8b7263a970a8fe804e328430b0448bc23988cc232e89723128c4e1138c8a2a5965a01d99aa6698ac61078c2a2dc8bb263a830a5c2441f044992a66799a60df97ea10792562e5839e63a86b622588c25694bc33138112101986e19e49733128c4e25c8bc21178b7204499ba63a970a32e9f3d2f0c112313844e2e68cc239897ea669999e2f098ea10a81e64954bc30448c4e30f999e5fa9e2a8808b9600892561078c8264a4b9b04499b925cc11266e8c4a30f8c4e1138cc239889721178b9a89d92fe2ecc1122f04b9b0448b728fe92512dcc1120279f96376965925cc112494a4062e5a27678aa3ae54a952e22799a516dc11286199a9113c1126d1844e2e643830448381113c1126d1a00a04785b62ff9c923f6844e5f98c4e0479c9292e8a7611d8e7e25f89a210ba481113c112313a00a6d1811e724a4ba00585b629d9e361139d1e39f897e557a4322ab45b70448a7614a8bb2313a00a04785b6111844e74780167248dc639f897e25c8b725578d4525cd83a) (ReplayFast.packedGroup 6 0x44541e300989ba38ea2e64258ff684c9412296832227d83e500fc02600f8d6250789ba43f94224f2942a4b6a2e64238fe2078833a0c3941a36382fe2958d0649a828257789424039c0e7c78b223f09f85078d3ca8b990963fd90fe5079c820a0941a0bfa29249a887a45c934616b83c656f8b8d00fc02638e941e37483d23a694224f292da17e85b2078874a3c8803e19946070d387dd163c02650594221638fe6181942e3fc902e35594265a38c161b1dcce15781c9163d41e35586c616394291b1d3ca8a4941a50989ba0bf926a8cb80a6157934650b95466b746077008e3e4f2458f0b383d2509447b0099bce7a88ea6247804d0f4d2da50783d211e93a200fd42e00f8a4911ec0260f4942e368941e26e8a4243f8dd214486065b98e4221e8d56078941a45c8ab50f4d41e43f858e50689c61b193a20bf926a4f2a3fe16c962e17b9346007826a15a890a072847a0f446c743f865a1a782fe49a458f4f28d0e50789ba43f94167b6907a41d82fe3fd8fe249aa40e8729dce5048d564e8865a5d4456f3f9856e52288f251f8fb244d82fa4bc9d9245c984663c823e217945a51b961a9038a3a3418d22510892a52586a23b6456f51f913684c94420be92f2249984692a946d0d8cb5223186c5072c026163914a4c882fe49483620729332431932a26e8d6215b908e4258fe23fd89624c986d61ce931a4cb8a42721a1d6007885e4c4496315b90963fd909240b908e3f8932226e914a0bf92520d892fe07293324318c1e84c8bca4c5931221789264c0a1524c7473b009914a4c882820bf925207293320d892fe1b5931a570931602295be0f946d745293220bf9252431869915bd14a072933235893220bf92520d892fe1839ace4328e4a4c99f7a4c6436300983624c1914a4c8858e0bfa32e4944363009914a4c8930a072933275d90960be92c23fd908e3f8908a3d18d6a17e8db243182fe4949fc228282ba28b932a25889ba773801e341871a4c7873a8a48e2a21e91723a841cb4c8914a07292fe0be92c28ffa389072c0261638026452932a07293264c883624c18d660bf92524c28d964cb857207293264c890c672091424c797664c4436300981ca45293220bf8ef64948ea608ec5560d841cb009914a4c890c64ca89ba08e826e3d68e824c7931615b930616382fe494930a072865600791424c486d61a999d915bc02673f858d08ec23a155914a4cb90c64ca930615b8d0e4c789c6341823a09a9c3e4c593220be92c24c282fe49491423ea931115bd14a4c88a4226e9dce4129bf2707930908ed32e4ca93224c0823a4c1962e4c2423b009914a43193022f792c24cb932a34485c602d93222908b321969ea22478c1608e89724c6975215b93152f7cbde452c0264c351438ff885d44ec7121e986a63d48e912f7cbde4cb51333318cca089512b31a8bba1c88e8d3adc7263ad511f0099341445c0266384f13018806a14a4ceb00994091f9c0264fb45b716d8cf11edc026328852a2ea86923cf836a281816a0f780123ef8dea7cc8e990e8ccce37c437719c8f121ca8c7902ac0aa8198ca102accea1ed8c0a33a84a21f98026328807202a8c0a4ae8b7e058a2860dd83a224d82191edd2ba328a0fa8a1856a0dd479f14a9b421a242273a4879e1c88969017cb8e2ee81ce3408a963368e8623c81fe6cb8aca3a3808e01587261ed837e6d79b56136977233f8d3a376822601747b78178b0918ec40a2e68cd2156852a23c9b2e3a387b60da943a44594121c98bba0be863a4b7511700993f21edc52a1e987b61eea0ea180511300993f129bc0261708a6d442c2fa51f510300985b927ccc9a6cd89f143ec8b222f94112c5c0260498b162a54d572249456508444f00993fe4f6844e1978652521a0324ec444f00982824f693fe49e9122782a07221382ea06f844e514948635593b2426856a098932247a941e51f94b67b9509b009833a124843d355c02628295de5198a2e941965e155855e51e8c160ce93222289d1a51f444f0098a0a57794660ae93fe11393b2155833a51f8d4f26c830d113c0264ff85fa36c8e3a6fe908a3d18962007856a09891ea113461700986164ff4d3f00993fe18593da8b9909a3da9ac219f43fb00991790a1c2860fe9b550a1cfbe328852a37e82850fec4fa0fe47ab0099749123c02634f8ea61d09b6a10143fb0099ffe6db9ffa00483fa1ea8a52353848e3a94d4f1f384051eadffe6db83fa7fe806a1e98d4e29687aa1038d560ec839a387d9da5c78e1e67e4d577ff9b6e0fe8d4e296848f37e848d0fec32e3eb8dfa8b883fa35550f700983120c683e543bc02650150eb00994011eec7ba1028e8d42cd0b212750e3107849d436c62605850d76c897726d58975434c95e2b250c30fc99411f5c7d66c68fad044c1127be438f044838d42fc1125ca45630448561386c11238644070448405202c11220243eb04483e937dc11237d4403044840142ec1128944e030448e010f5c1120f54c7b0448c79)) (q (ReplayFast.packedGroup 6 0x55842cf36e865e39f8d6e01b918e8ff89020918d5609b80ca81c80264e784a215a8f620ce426f0098246501803e01b90ea36e8a76196968e305826e4638d5610986ee0b3930e154835e81c9b661528a0a2889b163f08bc632790263e7883e05b893d0b3c02646384268cb92667338f8a748426f0098246447806e5a3865a0a6803e50190ea2d2823a499859a3d284261578b8a67788520ba4247009806e032803e163824651e826e0b393b20a6968e305823a49e88c641a90363e4830e18c93563d294520ba885266f430f463855e5149d2207242cf51e8b4a26f82cd09bc58e00f806e091947a2d2826e51989be06080ca17a865a1978e624ec935675a865641190560078f323c58f8e40ba0ae514844e50e8afe49e9ae20c3444f3598b4a26b856a2599d0a072424709b858e060806e091865a1978e622a8803e13b8fee3f8844d13bc8be0bf87a28a4927650d93522bf863e513444f00f8b4a26f9d6a4eb933a28e863e18b93aa2f682fe4e98afe497424703285ae163818201b803e0918b4a2a84247009818201b80ca00f844e36685f22a888be13ba2923fc902e091933a5a38c16329424701b81821138aa2463803e22f806e8ff8902091855e38244ef09b806e4d493ae463a3fe1578902091444f00f858e0f4c9be03282cf17b9d6a6ed905d09bc03e01b858e09b82ce0f4844e16888be295890e36e8a7613b8bca32a8c162f18e7e38c897e2688d3691e8d0113bc8be13b9029168ca5617a88be19f8f5e13bc9c680b444f0f4826e00f858e26f844e18c84ee196a4e24ec44ef0f4844e18c8d99113d122197869e11343d316b80c90b3c18201b8b4509bc58e060806e00f8b4a2d14183009806e36e80ca00f9bce09b8a564a482ce0ce90720f4858e16a881206090510f4c0264e790ea501847e2d29a3509bc026374826e01b80ca00f84ee1b58b4a29985a20f4943d168d12e36e8efa16884924d646d70b385ae20444ef009806e0b38dba0328a7600f90ea2d288121b590f617686da44784ee0f199751b5c03e3d491126a284331a986d10b3cdba3b9a4cd060c47e060406f0098dd201b826f0b3940501bdd8e0328e823d6819a3d4806e3a48f867638e82124419b3a08dba4a4802a09b406f06680ca00f843201b85ae1b444333d680ca16b911101bc5ae00985da00990f23a084323058c3e30d8c4a193842601b8e2510cc02643c9cfe4e786a6206806634187ae3ed904a3649be9066c02600f80ca3d68e82448826e3d493fe448826e3d6943a3a094661a985ae3a440cb009819a108858e00f80ca4f993da439a3fe4cf84324f4863e4f78f5a09b93ce4f5a3de1cb830e007463f2d2863e82b443308e939a3598dba43996d606993de468a4c22828a2228f88564f3442700993f5108c0264f140cb03293d90e5c0260728e360e540cb009803e26d8a4203293c64f7858e71d8b4a3fb8ff23f8902e75a939a5a38c162f240cb00980ca95793c5013ccb201340cb00993c6032858e17285fe196870e4e6842240493d1108c0263598a421b5803d032c5ca17f870e00f9b624f4888e163803e26fa1ca3ff8f6a3f98f9e17285fe1c3933e10884264f388ee022a41289c80c9109c6ee798950a10c867d108c6ee10888ee4f39e6254284321098bb11c3ca4200f8c1631293d222386ee8758fe63fa8f9e6fc950a8b593ce27a88ee0228de285f8bc630645ff17f865e163803e58e80263749ce2009870e290a1d60688fea6fc9cda0ce8fee3f88e0a7b9830d1c3c65e103963a06882fe94f45ff46393d2009858e00f85ca31385fe35e939a3578a421b5c88e7b285160ce856a23445ff1978a4246b8e7e4f48a0636780b68758fea6fc8dde6558d0673593d5163d47e945a3fe00f82ce4d782f651f89b64f885f216388be223948a4139459163d47e76ea1c90bdc5b24f842470728b8a0918d1d0b3d47e00f82fe44d94964a0a3fe4f8935e0b3945a08e93ba0bd948a3a08f5a09b944251b83d316b91390bdc2f627689ee71d9ede74942f7009888e0bd8fe6875a292275946e6a99c820ce42f73d08f9e74989ea93b42cf4f8a3fe4d785f236e913606991a22828a2221594426f887a100fc2f61f99426163942a0f4803e0b3941e0bd92da1f982fe4139269163c2ce00f82f64b69d8e4d18e824f2849362ba3e10b3c2ce508403f00f942d0bddfda1f942cf0b3926a1f982fe50742cf50980260bd803e50b82ce8ff93450b3c2ce50789ba1f986d600790fe32284920628196069858e4e885fe4f2870e19594ae5068d062c88941124c03e50ba46e1f982ce1b5801e4e893ca1c3956a11f849234e42cf00982ce00f87e650b8c8a50a83d2069941e3a9873a8a993464f28d964e8473b46b919e31b91891b5d41e00f942e36e90fe1b5889243e8a5a419898621546d75078c8a720855650693a228e8d667629ed10c3c56a072403f1f9803e50941e316f8a9500fd41e0bf926a009941e0be8e3a4b6803e0a08c8a7038ea24f281e250a85b2) (ReplayFast.packedGroup 6 0x6e4459b01b9749152c54a163db6e15a84a1152c45a14a44a31169b2212887ea14a44a36c8845a12884ef3cf852a1a487fd128c4a21169b2200987b65d244a31289b221168ca22848a1e281903e08544a31169aea6c8817a116c802201845a128903a13b9b2215244ef20184ee2a2856f2c1879d13bc4a2200880640e845a13b854b724868913bc02620184a2380880240e845a1fb808a13b8ce633680c63948c46724866e167863513bce0272480262d980c619e44a30ed880601e906d116c8061168bfe11ec90e0518eb1116c02620187e22008a323759b6e3cd4433444843200f444f00990f1105c0264b543e7009940d0f5c02678943d377480410ddc0fe00f433b00983390d8c3760c9c77600f42f70098ea61d084066da8fbd0b9cd7a0a69d51061c10600f4043061945a01090ee4d7913651f82fe0be92824bc81a60a091a261182ea4f88a0a2888a2e00f806e17a885652694421e88fe67009e9a8c79f7a5224247741806d061d0ee442818508ec88e7e34187010935e08e8c2252292f2209972e01b8c1651f8186009806e43b804244d82fe8cc928221798f21e0857108ed2f20bd82460b9947e01090ee4d791360c988ea51095c252693e217c9d92217823a08f9c2a3f4a1624188d460d7ce6239d432738390ed091c2460c99489091c2460b943270098c8a3a990ee52593e216c8b990bdc02651f90ee4bc88260108326522889a0d8835e5258ea60bd89690d8c02631f9a9d0d7d47e22682e643ba51643b804244d9d92217823a70a8fd28588dcd0c9d2f20b9947e0c9818651088820d793e23a090ee16b89690d7d47e0b98186510888201090ee4d794964f885f216c8d7225a8e623a2418729e91360c3946e51f835e0098f5a52590ee01091360bf9282764885e08f81863ee83390d7cf5a5258da64f8432743b92f20b980424d7949a18383268c793e10c9d0963fd9c0243b947e010935e52695c25108a7a0c9889e4a0947e29e90ee44d830e0a0946e26a856d0c9d1368a4946e0c3c92621f42e751f804243b935e00f806e22389b6526860e0b9a2d627a89d25b042e73e78fa63f9909287589d687840434f882e652590ee16c83264ee85ee0c39db6010430f43b93e20c993ba17b830e4bc82e652585b21978d990c9d0ee51f830e0c992f10c3d10a43b42e7009940651fa4be009947e0b9946e26a8a3a501830e0c9e32e945430f009828250193e244d93ba0bf92828ff8d1a70381a252682c20db8db25b9887a08642e7009940606193e272095660ce830e52685fa0b992f20c993ba81d82ba0bf9fc24a043271948e661578326072430f00994060bfa4fe4a042e70098ded091c026501947e23ca51505dc78e032df1600f40b7193825901bc02601b80ca00f80b605d81ca091858e26f8b560b98ac24ec85ee93842e7009806e091803e02d818203282e64ef85b217f8a428d6867e0bf8f664978ff6413a1d64ea42e7091858e05d81ca00f8b560f44247009817607280b6060806e00f8cea4e782ce29082462d58516230888e2299266109873644442cf00993fd05dc02602d806e032856a0ce824605d8cea4e7962e4ff4177009856a0ce80b6060824600f806e032802a06d82ce0bf92868ff81764d842cf2568a423de907a0bf8ff6497a1d61a693a906dd48225693b103bd0a233390bd02dc55603b806e06081b602d8b327a88cba34040ef009803e01b8182116824606d865a2d08b56072855202d8c762cc9ea211e891e33080ee0f590be1799b2d09bc6be0584247009858e50141b7009855616e41b3312a331060c02601b80ca00f81821638ea606c85b22b08ace536948e06d8ef64ef41b72d288be0bf85164a18a3628e871a51c418306081b301b9115060c06e33a85be032406f00982460b3911e00f8182501806e43a8a7606d92663d2842606c826e2ef82e62828a2205a42e736e82e6398873e8ef426f00981b2091806e43a82ce4478182501803e06d92663d28426166826e2d28dba29d830e0d78bc6931873e241a3be21c8a02286897a26787061c08e328369aca65b992210598090d7c026091806e43a940600f81b6166826e4e78d6626f8b4a755430f00981b2091806e43a82ce447940600f81b64998f4a109859a09b939e35989be2d282c20b1a4d20098a2a282803e26f8b4a3f08d06361905640b8ca6305886e8ef89e243d83e68e6803906cc02601b824643a940600f8b4a0b3826e06d911e4998f4a109859a0c3905640b8caa2f181b25718c5d0c3c02643a830e00f41b709182ce447826e01b81b6109802600f90ea5018b4a0d7905640ba0ad0d7c02600f90ea501830f3ba939d06dc026091940609b939e359803e01b90ea71f82460b381b64168ff60c341b70098afe06da17e0f9430f009803e44487a24ff42cf0098246501826e4e7803e26f806e43a8b4a46384261bb82ce0729d6a4158f8e8ff836249942cf00982464638426501826e4e78d6601b90ea00fa3fe49982ce3059c7e415902e)))) (q (q (q (ReplayFast.packedGroup 6 0x8180fe474803e2e283f90c5c06e12f41c3070a27a00787aa4688aca54781e66ee8c3a31a41c389e81ca60e81c2408405733f8e8e0158dda3f284ce09442a731a81f62ee419b89e819a07281c38938381066e27a070400789e8cc6001819a07e81c340881c9066c0060458cc689e801e06681f63718dae2ee8062027959e27281ca16d83160a9a48254887320708539066ccce31a400732c8cc63338c6a3409bba2b281e60078e8620a8c8a2e390066b5901e3b3819a00143fb31a8d021c78e8d03bd13203b43c73238d010e4ce8e16199d50d4c77642f803d0c3c8f200f42e72d9804509ac00a105425f55a8a8d066c00a010413b109889a0b340a71bd803d013c5f21168f0d007c01e19392624a285fa9378041007c7aa498804e00a927a427806e04e8dba272804200780a61669bce49d8c1606688a230382e66bb8c62315848a0519c0614b419b00aa2923fc902e1b1401f04e804e00a864e49e806e497819a193925e0a0802a49e8042097801e15b85aa1a0859670a8779097dc8215a92760728a3a727419b01b89ca0a08dba29d88a230386aa1bd8a5a114862605189a61c58e6a35b8e5a41082c2426856a142413b4a18522445804f193927a427806e29d92620d492760669286010852226e830e49b825e013813a93690768cc839104ec28201089c22438a76341a3867359e4e09a8a0a0ad9e0a3978139097d09e29d830e49b80420669286270890e0f1a386097855615a925649781ca91186050f1c9ba193a4da41d8ef60e4cfe232b435349883523a09d8e12492550d4d26249e806e4a18522369864e42782820109eda8b2907e08f8f6a47a9f3292d9255032c87a22a80c90c7c34e33c402b04b927d005c06e00a801614d844e4504017005812d00ac12e00a831e437914100ac02a04b835219785ea005839243991410e4c39207285ae19f8f563d98f1e3d08ff601089ba0fe83c60d3a51e10d843a29f816e20a9d0644391410fed0ce450439344891410d4c12e0c7c536005de5a005a01100ac12e00a812e11383f900aca761c481ce8ff9e0a0a09d9227280fe1288a220ba85320e483fa0c783120c6802a16490e643390de10f8e6619084fe3ab8e9e0d383522b743fb782a3fe14098f2450a30e1e085350e4de0a0b19d920a090aa3d68e821149e5a5dc9bca6af412f0e4912e04b947a43a854e52293de2a883fa6cc92ee35e806e81c93b64509099153d0ea51e8392153865e8e3454f43a947a153a03a0be86b9153d12e0e4854e4bb885e01b454f15390e904bc6ca4bb90ea0e4806e44b914204b86b91b2c3fa01046bb02c8b99153c2fa51e41db5e7854e07697f91adcb560b4402700986b50d0c0260d040c700980c51a3c0261a342bf00982bd147c026147469f0098e6d19bc02638d4597009859519ac0262ae46670098a91115c02611546570098d81050c026050464f009926505cc02605c45db00985d918dc0268bc46330098b7d18bc0262b0460b009951517fc02664445f30098c3117bc0268de45e7009a30516ec0268c2459f0098e79166c0265a3459300994d9163c0263b84573009a1fd002c026002456f009a321152c0266bf4537009857113bc0264e744bf0098ea111ec026199445b0098669112c3160c480cf48c83be072408700980862fd8806005844a28b8a162888e722ca408700980161128a2e033980214a88e66db8b0602186e25558e9a10140cf11283b615283b611280161fb847a12f845a2828a2e01e80ce1a2856e13b8f0e0728c8a14d81fa3e0838229b8e22009855630c456f12095bd152c68a0469c6514dc3b611280161fb84be1168a0a28b807a03384ee33680263c3868a2858a22282816a1e78c3211d8a9a3c644ef009868a28b8a2a2858a222828cd619a8cda1e78a9a14d874512fc44a11e83b604687ee116801628b8a0a009868a01e80ce03e84be0868b7a701989e2eb879a27189fa1649f1111ec44a0468c85057c0263a640173d6844a2858a22282845a0579b2211e852a1a287ee0469ada2a68c36336975a8d286ba90c801605a80260728a2e3d6a5062df838289084821b2447b116815e6c8844a2018be66b68ca1116ce022018369057cf5a1168a8a2aa8be630d972211e806e057447b1168c362f9844a5c8847a009859911ec8ee600a042336415f010815e15a8d49057c0265d2840200292f64ba8d1215a815d116c45a2fc856d116c44a6b6845a1d0880619e445b1129ada11688061a29b6e11e8c4e398863615484a3009a35911ec44a6b6845a201868a6db87ee2828cda5c88b663ac804634c9cd5116cfae328860a32c9b6e1fa844a28284f6052839a13684fa71386be896859e70e8eb1112c02611684a21528af62f98bf61638cb20da84ee6db847a0318e9a395844a1378aa6154a359112ce56393a4121129ced13bc026116854a163836a32c8bf62f98af612884ee32880c63a6a4120d98e5673b447b0099b6e11e8dd61ff458f152858e10745a304a9c91167e25a) (ReplayFast.packedGroup 6 0x3a18b12882835a103851240642272b98cbe12984b67dc8d39031c7120e08a9632f8ad62f4805204980d2017868a0d28e8e0478e020589e8a03381ca1e988e63c28b762da86ae2e680c63df8f061e792160c1415b283908617440d301782a600740c7031839a245405f2a58026056812e15880d2233805e049415b009812605680860bc8226438819a00f42f3009815a0218126001a0120bc415b009812605683363378cda2de80050cdc3361a2802623343370568026049819a7969b21066c352804a26d009c02623b88f2056c126066815a07dd0e286a8679066c07a6cb81f5017e0421a2402704981fe2a58e0200988ea272a286819812e0108bda00292de0a480721344027049803e01780261fb8439009c05e00f812e0099b2e10e405f049819a2e18689009c68a2a58126408805e3ae80262e642f344a803d066e042049415b00f845a10e803d049c19a0568a962ee83360bc803e0f18406049a54218e8cd23ad8e95049c15a10183362a5819a04b8bd604998de0a1839a2e494820568a962f582f201b92f60be8ce90e6ca5a38c41270568a96066812e2f683c60bc88f6049820a06984350bcc19a087819a23c812e06688de23c8336056852a3eb8a960e882f224e9c5e103805e1d686450bcc3a206688de23c8336056852a3eb8a960ec839a01786462ed840e0f682f290743a30568a962f6819a23a852a3eb83a250d820a701805e0ec83bd10dc6664b743bf05690d614a43a30568a962f68bd606688f223a833614a89c2123991e51143370568a963eb819a0cd83c623c875604b805e70182090cdc15a14a9b2e3ac8a520219b6e0a19cd5056c3a232883c60569582056803e0ef8439056c20a0e883c606688f23288afa23a8dca59587120ef81ce2ee8336328839a95b855605643bf0f183a2328819a33284360ef8a9a0ec8b81114c1a20b6a332111c4a213744370f18cca0e88fde32843c708781990d1cafa2ea83de535801242183450efcae233288ea30143a38e482090c5ca5a7248e31050c2fe050419b2ee843600740e7239803d009c02604b8dc636b802600183be01d80e62a583a21fe8d5235f40e73408bba00981ce2f6805e03987ee3b18e8d039c0060ef81fe86a8f724d2858e119405f0f18e85009c0e60c5802633088ee00183be333a1aa01740270c5819a0ef8025066c0e60078fd60c580767ab87ee066443b2ee8452340443707a8bc10c5c0e6333843600f8bba333855a1c983163a344372a5855a2b18c8a1c488f2007831633c8b0e2d7900a3dd8bba3f696363a343170ed8529039c316039821d0dccf3e28c43373408cf22e38e862ce8bc1039c352021821a00183be0d49b2e7b889c21df899e039a11e04587990c5c3520078b9607ba126021835107bcbba31a81ee2f042b314aa452328427f25f899a91d420b082811107ec8321118113075801d034cc6a3248e85001c02602c800638081ca0c5827e03481fa08180d60a4836e0448e8632ea20216da2763dc41133058cda52f81110a4c28209740d300981ca00180b20a482b20cd80d10dbd3564b182fa44743376c8a06623b8351034c026072831600180b20a482b26dc827e89d8e020cd9b225dc8556793835274e8fca034804207f886200292e50acc00602c8026072a26e0a4c68a4088cd210d427f009827e89b9b220a4820603f83fa00f429300981ca0c5827e0cf8a866c8833689b80b20d481fe33088ee155a28686aa23d09fc026072831602c80061a2811e05988ee0a4843602c800607280260c5868a047816623b829232e80866928e022ff8f3613c81fa0dc84760db827e0ac84967f99bb220b43732c99fe220b42931a285b60dc8cd9009c7aa0a08a7a009806207280b20018e0210e9ca6122829255d959e81c89ca239845e3408cba7f987521d89e161f48b7239787320578c123b6445f56788e638082922d08cda118845e7e585b62cb8f95122c282072801e09780e200f848a3348d02124cb56010448b31a81e62b24027072801e02c802601e807212282821ea448b47a803e03080422d58d0a116ccd244a40271ea80260a0815610ec022045825d10dc38262882190c5c0b20018f1201d90220e0868a33498a252c41f774b8689066cbba3a381f631a88e6334803e1c98d0102cc0b206687aa00982820c584360458b8a2729e8a0ad44373f5801d0c5c282018843609780e20c5443701881160a49576567a0721d4876a15287d102cc19a007843a6e980b1066c1ca04b84360668b4204b81ca001a4726e7804200284be4458dba1168e32341957a2b982ae16785ea73c8415116c00a4ba89ba28d8a5a29592de39192e684d8fee1458fe24b3a50215582ed066cb8a03fa26e0728006066898212f91160e08b264469bbe95b8fc20b7419b0a081ca37191b2001868a0e098a206682ea1518e5e2c7419b29e983e0a6a32e2cd40070018199114c7263a3443b07284373408b4e01041c374b81663548c0a3ce8a4e37a9ab5001c06200181c2)) (q (ReplayFast.packedGroup 6 0x8c84f648f93d508cdbba25140d329680d220e804a1a2842a0098339034ca562969ee286a867a0e48dfe0fa80ae0818026000833a16b84f61ac89224f540af20299e1019c20623c8cd200086f200f819a0b4401702b836a0058e820198e12101401728d8a5602b8042034801629f8fe6700978a0108a5629688f200f823202294768b993d508cd44a8b993cd022de3e6aa823e3418089005c0ae010801600292e9019ce8201997c632d8819005c0423228d3e5219cfe00540af02b979e2968e062c540af04b8a5608c80ae639423304b8a562968a3628291a27f0816e069823250d91064d29432308964e08e944a00f914203f824108cc12e2f682324d49a92513423304b8bda8a48fea3fc8f9a40b87c61f2a36e00f878a1c280fe443914209040af8a48ff240b8fea3e68a5a28d82fa19a8bda1f187ca32a803e1e28b4256e92e1022ca56296808a381852a7b88975022cfbe7b884d5017d48202b9362022948e017944622c8a3e33a82fe00782fa4bd913e4f982be01b8c5a45082ca03f89ca4ef833a4408232517847e2e6843e308835d0afd49e07ac9de01040af022948e017944622c8a3e33a82fe00782fa4bda32e8ff949e4f985e617d8041017c08a33a82fa4bd82fe00780ae8ff8abe01740af0228cea0be92f60bf801e07a945e0b28afe06988d62e4832227c80ad07ac08a4d8948e07a803e18f804107ac08a523889a33a93620bf801e0be92f644f80fe764892623a823e0de9471022ccea0bf801e0be92f644f869a51782f223b808a12081ea223803e03f885e0af41eb19c81ea20e42f333a82fa4bd913e0bf801e1a6945e5118a3e22082f200f806e26d949e57093628cb93be92596e50bcccea0be92f644f82fe007869a517944622088f263ca06e45c99ea1e0800621791010b2c06e0a098450afd102000426f3458fad094c3fe6204027170802508ac1ce1ea417f272803d02acca21a280aa60e800205f8be218c417f1a28ca202a983a09481fe19c800206a8aaa2ac8a9a04b817e18c40ab1a28a8a2a685de09b8a762e886762aa8ab23289ec602a894635485ce6ad82ca08a82bd02ac67611b8aaa2ac8a9a1a286be2f880a909bc2521a28ba619d8aaa2ac8a9a09b82f204ba3f21a2834219c817f05f88850bcc2f21a2426f1a2826e0bccbe21a3426f1a28ba22aa8ab22a6826e2518ca21a28dfa354865509bcca237c868908ac17e81940ab08a80aa1a241c30708945094c68a32882522aa8a9a21082bd094caaa2ac8a9a09b422b19d8ca208a983a11c422b19d846a11c825208a4243176800108acca2045868a2e8800217690861438242246822a6e59bc9094c68a000863237e8945090c0722ac81164ad9e89013c12e0028e45012c68a14a811e0128bd25fc9d32013824233680fe03ea34a1e742430908689013c52a0128bd21a2811e74c97f204b804e5aa824319d8e19089cb4a010404f14a804a2f4868a0479d325fc883a60e951a090852a1a2804a2f497f25469a4a14a868a0128bd25468bfe0138226296a429090c12e1d888923269ab1012c0be000804a18c404f245849d012c0be1a2852a0478e0289c9c66012855609081620948cde3a09172013425302f852a1a2811e090816601e8f4e058804a23c803e1c98386334849d090c0be1a2804a1e78a9a2a29b1a2ff8e02421808625285766928f4e36a8cd200f87260e1404b012822712f849d012c79e2aa8a9a2a2852a1a2a2720479c9238088ba012839a6f2a066184850d012c49e1e7852a1a2811e7248bfe4218dfe012822615a9b9d089c79e2a28aaa2a6852a1a2a27238088ba0479c6603390021108e7e268868a14a811e0ba9f2e7bf422326181468af41eb3fe8991066c7260e4412712481c903bc72a1c7973a0fd9705034c9ba26c9465031c49200f409b6738726677405f2e48b99014c1ea00740030498052000807a2018af61b98162828816674b811a04880920179dc5024cc0a372838a147405f24d8051000c1260148b9a000a0a615a8005016cd5225b866208687fa37ca2860598dea7b0825d000c126014805e2e680060248dfa00083521fea06658881c201c805a1548b19016c33a6e184a9015c55e15a8cee0bb400301481266ee80520178b9a0248dfa37a8126354805a0018c7a2938f3a1898dca3bca4ae0df81ce1c480023af8ed60158cbd024c05e445408f01d9dc6059405f016805204980ee00f88f2026819a80483525ad90e1016c01e0a980521788125014c05e0078fd6049805201d805e7c640531a281260148eba3a180d2017834a32f811e2f48a967a29e923768aca023809210e8386408805a2c24093017812610b80522f48f362ff80d20078b26024837e0308996890803e14f874d024c0520e981c9014c126034805e1a2834a0478bd20e08cf2031803e10e81627a287f6024a3b233c8dda0898051024cdda32f84021338053376809232f80521a28a9636d8efe3c09b4e3b782527da82423f28d3a0888ae633d8932) (ReplayFast.packedGroup 6 0x53802e38080160169c9200c8e2e09080da1768005016c02600b80161a285066db8e3209c85da081800100cc0260548016246802e05383167fe8f3605a8e16724824200b80260058e2e00c829e29b80fa0014033005802e0098e2e03e85da02c402f009803205387ce00c802600b80576d4862500cc02600b80620599d2e6d480163ce8a4e6ad8dea251402f00980326ee802d00cd0f6828402f009802e47480320158bf605980764388cc63338361015c02600b91d200f80561fe830a00b803e04b805618980422d2802605480161fe815a8298bfa4748dfa01684f6010800a62e92e68109831015c12e00c802e00080260598dca01d803e010a4ae2d298b500cc026004814e00c81c2009814e00c9dc6046811604880168298afa421a1ae59582226ce40337718026053802e474803e0058bee33380420a399da0028d2a00c92e61a9866900cc0260468116468402f009802e20186e601e8af6828816674b81220469dc623c809100bc0266ee802e00980323708dbe37a89460c483ee89e403300b802681080160098f3a293894618996423bc8dfa3319d9258880260159ba100bc0261dd87fa23c8dca823844a6ee802e37a838a2be894500bc0261fe801600b8146032402f00980163ce8a4e5908ef247a402703b8fae00b8106005802629e803238c8b0257d836a04c82c2487861a082403300980ee3eb8a2e7f08ed1009c0ee3eb81060da8016060802638c9c92004803218889ce89880fe07280c615640272c09b5615a81fe0bb8042087802609a418355980163b48e326d5856a7fea07e7ed40ef041818208d81da2fd88ea23580ee2be81fe082a28e09241db08d81820418afa005965607688f20518c0686c8dc22e990b628c824e0af810288d42bf08282da11482a316e84dd093cafa6f9824b7f3856a0cf41db08d81820418afa00f9b2e08e8cce86c81fe00090a62798726076423b904874108dc1062be81fe08741db2bea1b230194e242e41830608106076874237e956608e88766c8823508ec56a3109b6e08dc92e08d41ff03ea235076c1062be836a1f3801200c814a18841830418afa0da801629e81a28cb82160828a82898806a88d9f323498322263899e26896562cf8c9611b41071a48f3e14a8ca200594d637a908103bc1820c840cb01da0a64219641023c01638c838a0cc85d9022c5ae000407f916878e40c405344488b60b3404f0238e8d005ca5a00580ca0138106280807e3eb887a27f8216014812d01fc0ca29680160228a567b8804e01f81060dd8a5a03281f6022a1aa0058a567b8804e01f80420eb81ca1ad800501fc87a000877600f81da86a80ee0b4404f04180ca2958a5a0229ee2005a262013803e01f81db000808e1c88649023d78610299d501fe26221e808d013c08a0418a562969ee20058a0201fa01204b80422219c46013407f022a2620008aee0328a562969ee20058dd289b833e101807e37f897607f94365e187b25e441070328a56296808a005887a0078162041a2629154107007822e00f816221e9ee227287761db81061bd90d622240cb2958a5a02280162808e0638480ca007816208b803e0079ee221e874286c81da338a0ba2de887648f8889076c74270181d908bc8c222b9439032c08a3818016032822e0eb874221ea392084422f0228e060328afa083de7a1d040cb0228afa3818a562969ee20058a0201da27a79580ca083803e0eb82a1032c87a04b9ece21b8885022c01621e8a5a280808a14a849e380868a058a0668a1951a047803a0868bd201e8f4e01487222bc9d9600f408b381841d014c88670181a60328669005c01604f805214a8a562968016014808a04f8a0a374840608e8dfe05082027b8822e1ee91a219a422f7b8822e2a5423b005813e014840637f8a562969ee23748002102822f68081fe08b998e12c84f60ce41ff1029a026759836132824e0ce84da663414300781422034053005813e38181fe01482333b28fbd07fce06005813e2958a5a7b88fbd014c016381813e3ef8016381808a04f8a5a67680521628741014c016381808a04f8a5a1d0971e67ea1b21c9803e23c8051022c232005813e1804017296808a00581fe02b808a00581fe08cce0667a41ff296816228281fe46840af20ea1aa02b40170228a5a058801609a8041022c23208e8a56296852a7b89786092812e180801628d82be1b491120b3808a8a4803e3fa88de3e69d5e10942bf2f69111092ca5608c823a18088f20058a5a10c423b08c8a562968e065f187423ef858a7b8a1b22be97ca5ef88f200f872605296ed08cd79e0058a562968e0637f852a180979a7b88232241823a5e1824a0af80d25c942bf5e189ca7b580d2717424b27281060ec9ed508ece065e442332958a5a381852a7b88dfe5e68c8a010979214a97860348a4638840172958a5a00581622f0979e1708e0637f833a14a97925e69ee25e180d313684f65de824a5d040170058a560348e0638486e62e685c216b833a))) (q (q (ReplayFast.packedGroup 6 0x4f441ff07f8421080c0d603a8282058825d07fd0e64f681c64e6a5720a280d603a8486097814a00e41d305f81920ad41c703e80424f682fe3598f2e07190e6271828214493da002805e07481c24cf81da00c82b615a9e06099936e7b2887a066814a0568039076c51207296160c741d301793da26e85e64fa81d277b9df6282a3e60ce41c74f6a5720718041074c28278282de0588479071c1c607481d7002805d074d3da4f589aa34394ad070c65e07041cf0648199071c51212885ea4f682820bf81c305882e900ac02a29c90e906ac0a621a40e307380e1069c1ce23e41570738155068c1ce071401f087801d067c216007419b086801d031c0c600741970c3801d02dc0b600741930dd801d063c8ee007418b238801d060c202007416b081801d059c1aa0074163068801d056c1960074153067801d053c1a6007414b062801d051c14e00740d7035801d03ac0ea0074143064801d04dc18e00740af02b860104cc00a0bd40a300880a104bc57a2e6412b1f687d5048c6f2000411b33e8541044c00a169410f002a21d042c00a09e41070028499040c00a79740ff0028c0103ec00a18c40f70028c0903cc00a58440ef0028ea9038c712042403f1df803d036c77200f40d3236803d032c6c200f40c703c803d030cb7a00f40b7040803d02ccb6200f409b2db803d023c76200f4083038803d01fc0f600f406f1728001013cc8a24540472458ef500cc0fa007402f1588a95009c1d2005c212007400b009802e00c852a043802e00c8fae005800a6c6881d002c02600b803214a814a00b803214a8b02013800a01b804605080d25e4406f00b80320099cca14a40475e68cfe1029a0100cc03204780260029d3100cc02600b8f12002868a00c816205583b61e58daa130403300b8c7200c8026002801615c804636e85d5011c4be00cc02e0098e260058e2e3708fc61e7402f009802e08c806e2ea83de04c80129049b1a011802e0da8026002801637a807e1b38afa0cf8346421803226289122fd8c2a138407f1a4837100cc13200486ce0cf839e421803101bc02e3288afa0528025016c08231a405733190e1011c02e009a2623288f3e1a48ae20da80165359ea60e2402f009800a1e4802601580b5009c026016802e009800a6ee90d900bc026328800a00780c205e4027026802e01f8026002801636e828638c8bea1ea806e05183122be82ae29d8002176828227289a61bea3a2011402f01f8026000800a007808e86c89e62b6802e02c808e01f802686c8df60058afa3018ba637a9ece00288fe69a80c67a8918e212844502cc0b2023807e009a1b237d80162be8c062e9802e37a9ece00280c623f9a6a06f884a0a840c700287a902cc08e01f802686c8002279800a2b6801d023c08e026c02e00984bd023c01601f8fae023812a7248e327ff80260319efe115408f01f800a044407f002816201d802e009800a02390860268dea1fe81567c68582046807e0518d565ac409b03280021bc8076002801e0779f1a257408f0c480028299f4e6d7998a2a1808d00bc00a00ba3f600b8026002801e005809a86c8e2e724812a93c409b00b8026002801e005828693c85a238a402f1d0867a89e807642b8312002833219e81621fe88062fa894a0c28a9e00f802e1dd402702c800a03681628fd80da02c809a00080161bc80261a18e31036c09a000804a182829d009ce0236f8dc200982d228983b636a819a00f40cb002a3f5031c52a0058fae3b48e320f68aaa5599f6d02cc0160268fae002801e02c8e3272480c304a81d502cc09a14a800213e85d9026c00a0078bf602690e23318cce02d8ca2074a102033409b2fb8bf6000800a00780160c4809a02ca0a60a79fce6db85c200480c221e8cce595881a0cba4f20f8a102724840e3878e2a01082ce0f98d063ca40c36db806502cc09a2fd80b233380665599ee102dc00a05840b32fd800a058831200580b21a5809a02d800a007801608e874293c836604a9c9213a40b70c4801602c86960268bee2fd800a0079b2202d877609f86fa5958b3e1d09e9293c40b7026800a007803e07280420308859026c3122fb80163319df2026a27a08340b32a78d2e096409b2f88cc62d980b5019c77600f806602c809a5c440b31c7872a5c340671dd806600f40933a382525e1406767797161c899d100ccafa2eaa1b204d8cb20f2402f2bb83ee0cf40272bb82e689b400b009802e024868a002820600085da13d802600b8092002820600080b21a2807600c8c7200585da421964237991260198dba12f406700c802e024868a7b8800a02c8066009400b009802e024868a01d8032059811a8198e0202b80420029d4200f82d619a88a64ba40b300c802e07d8025024c02e0098032546a1aa016c00201285d900cc02e009814e00c804a024802602c88ee04b88ea00f802e00c804a01680020108b4a81082d102cc02e00c804a009856a208409313e8315016c02e00c804a009820603e882100cc026) (ReplayFast.packedGroup 6 0xa83260618082000807e0a2822a0a4983a2058c66328862a52e403707580c2021802a00883fa16f80e900ac05601280c200d800a017800203a81f200a85b20018bc1015c04a071800207c81e65e7983a5fe404b002804a057802267a404b00080c208a804a3bd808e8cc404b07183aa00080c2008828a08a8036072804a7cc806a0159e8d012c022000804a63b40c3030800200280220b388ca01399e9030c00a0138b9a02cc00a2af40370ee800a0178b42008800215a855e0ce80423448d8a4168ff600d824e79c82ce17182a500dc042002805e2d080de17184ee0b39c5a098800100ac2ce00d80020a08a7a002802222788c210980b203d80a605f80c205d815e16e8ad25b2802a04b811a26940fb0bf935500ac27a00a40f7088802903cc23200a40ef0658029039c1b200a40870218029038cc8a04c40df3229115033c24600a40570158029032c4e600a40c732280f5030c6fe00a40b773f802902ace8200a409b3348029025ccce00a40933308029023ccba00a407732c8029019cc4a00a404b0df866e0bf825900dc22a000401300481a1008c0221fa87f20128d2a0088036024806601d80aa0234077002805e019806e00880362be863601d8cce042810e3bb407700887ea00d809210380021e9a4f21d080ca8408cca38740670088eca00880363ef8cce04c404b008800a017803609086ce0ce8c3a3ef8baa33381023b08d12010402300d852a0719cca07180360028406017809221e800203a812a026802a03980863309cea2078a5214aa2621568f1203e8a96002805e03a809a3eb83c20da840e01281ba01d80220f380e20df839e2ab85ea02591a201940972b1800a01782fe2b28cf23a194660258b5a6f6835501dc3de00e8a8a037a235012c52a095a3466c4897651982fe1b4403700087fa00d811e5fc8156090807601240371fe800230e807600d8156048811607790d100dc7fa3c48035026cbd60784093071809a01a8091026cc3a5fca41214a409300d8132000822a0a0809208e8405024ccce56f8fad00dc002055983a00d40030028001023c1fa0334003000818e03e9115019c0ea36982ce1a79e12873402f01a8039005c09e052a07200e4003023800200b81360218016205917602482ca019401742c8742101809a52e8015026c03289882bd023c02e04c40271b28415000c02e04d800202188160098ca252e819d009c00200b80862058be62fc8136009874245d80c606580b6319402752e829e7d44003002805e00b813600a8002009808e0e38176172828e5e599f20fc84c60999941023c13600b800200980f270281062e7821a32881420f6402700b881614a8fae08d9b22701829d000c02a002805e2f580022058fae1808a96023802670185ca03f400300a800a0178ae203b810a05d8ca2898800201b828e430979500bc02e04e8146030809a885805609a414704e802e002805e04d802a2f5814667880ee05d8225051c13a04d802a084800a0178bd600b814603f8c8203b85ee64f4213002805e01b85ca02d8211089c00a0178c6a67985ca0a3413b04e80fa31a413b00b813a089819a898805600c8269089d83a071413b00a800a0178bd600b813a1728a962b880f2866413b09f802900bc13a00a800a0178bd600b826e201822667b426f00b80fa0fe413b021806600c813a019402f00b808606580b604ec2be03e800500bc02e2018192019402f00a80fa00b41370ab813604e81c660e813205e826e0b2c03283d42af010813a03e81c60b282ae00c81c90b2c13a067803200182bf339a0f643842af002802a245a469036c17e06480d904ec2ae02aa26207140ff0b388be05d813902acae201580fe04280a90abc2ae0af804a0ee82410afc3b20abc2ae89b826b01285da09a42af2059b2214a409312e80921c78f25032c10a1d040c703180ca0c942ab1c1815221a40b302c80290a8de0600e429f02d80150a3d11e30884250a2c44e0bf912107ec1fa328403700d8012008829208a428702781a109fc8be0b340d3034802909ec2ce66f99ca230889e32e817610942776a6a0ce3eb424b2ef8249098c8ca0b3401b00d801a87e836906bc28206b817e09d9d4a0ad826287e830208242770a081ae01f808287e884e097803a2ba82b109cc6ca4ba426b00190e1099cafa042425b4d5834e4ec42530538199093c0c200a424b7018865062c18a00a42375aa8cda00a423302980d27d742230298275087e2fe010421b1e381a9085c1628c041c305881c21979e4503ad3da08580e9011c1b201142170bf8421084c0062e640eb03a81c5065c1960c9420f0658029081cd6228f9cb673e823e07441ff3148029071c0fa00040eb108820607f936e00c81ca06480d603a80be4f681c64e6828a0aa80422d5820e4f4888e7708c2e3e393d64159cc6341a4f5083d0e608392d27a581d5083c14e09742074f693ce06480d603a90e626d8a3e2298a7e3f98f9e10881c64e6828a0be92d2097816e0539e62)) (q (ReplayFast.packedGroup 6 0x8f83d1008c0ea0008016008911e00791120b38a3e00381ea0f94023010800200380160f98d6207f801e00280d244482ce1e88fee3f88a3e26d801203a81be82585e67599db2072401f00080160148005006cdb203a400b00399ea002815d005c02a003800a18b815e2e6400f0108002005801203a82820068006007865a02d80468cc8ef60ba9bd60178092003828687e85b207b401f000801a0018022009822e06982fe00780aa67a4027002802500ac2fe001402700680060bf801a005801203a805e16c817e0a081b64ec9356388856a0764023005801203a82820068a760018066033802205f80d202980f20928a1a28a800a14c89a6782805e39785b23db80f9008c01a001800a0bf801f00580ea006800606d93b24d58e2215a9c8a072401b002805e000801e01684ee00480420b389ba4448006005805284d8fee3f8a5663888fe63cc8a3e298911e29d80ea05f801a12880d2029806603380f215a824a2868786072a44619b841a146969215f401f000805a13b80420b389ba4448006005805284d8fee3f8a566388856a0e5401b000805a13b80420b389ba4448006005805284d8fee3f8a5663888d663f98f9e3cc81721099016259856a19b84a21494017001822a0068282005401b19780060b182c2000801a02e81c605e80a200b401719782e1004c22a001c002004801e00f800600580aa010805e17f9e9629092de26e80be06480321e888a60728fee2d59d9e7189ed1005cb9a02c8011001c01203a800616c81d5001cb9a00080ea007803600f8a7600480aa01785b20058e5639880060da80220ac8182027814a0b6806a032827600e891a28c8a5e064a0222c889c61b793f9008c03e03a801e02a801201785b2001836a06780963c48029001c032001401700080ea004801e02a805e16c803e005a1da01884ae225831a8018412433401700f801e0da802201a801612b402314a8ca22ea807648281c20f6401f0078272000801e50e9486008816e004814e05894524d5878a1838c2608790923e9832a798887a0848081008c01e521801e004802218580268c080ea80a93b100fc04a004402700080124488026514861650e9356002805e368a03608382120674027062805606780620a5806e0b78a2a0aa402309c801f000802219a8002007802200f9432512828200982ea03a85ea36c80720858d764d240730008022007828203a910600483d60808089007c002008803e50c944a441801205b807a0528162056934a1838c26087908a42490963ed8fa63fd8282021801e2c881d22238d59007c0020a09f2a50da1d626a820e06481d2007823e01c892a00e86a209580ee0938535021c0020a0910600480ea0218b2250d85560108d4e3884087074a316010407b000802210d403f000802200f814e19a403f0628022067819a018803d01bc296097403f000910619a802b0358291008c01228f802a008818a00f819a0be92fa009803222981ca8bd804100fc02a004a52e004802a0088166062836e786803e1e88fe6700806d00fc0020548142029819205f80da007803e01e82a2610406f01080121d981d5008c02a00880120be92e100ac02228f801200a81628c080ea01b946200993aa36c88a626d96e501bc16255a818a01581fe06780628849b2900ac06e00a818a053805601880861e88fe6700828246880d60ba8a2a0a485ea21b9146305821d021c14e009402b01b8022443946200a8026045815a0a081d201c8b2200e944e0958e22081804100ac0224d39462229802901bc02228f806e053934e51880ea02188a607a40870838083064801d01bc022067818a518819e062934e21e802b28f81ea03a40232208a3e008816e020820e064801e04f802a29f89ba010402b020888228f8fe63fa8f9e3e690161f086ea1a880d9008c8821e2882628f801200989b61e886ee3f98fea3fb8f9e7008f9a3f89d9e20d802a02187c21f286a21a98bc601b816a02b808e0a091a20ba80ea0ae80c20178fc23e88042341809a8b99dce51d93c272086520089365030cda616c8d4268a40af0be8011023c002044406f26d806d021c0261e88fee76789b6220813e01bc20a02f80320499d5900ac9b6067813e021402708381cd004c0020b3802600a84264448a3e004813e01089ba9038fe63fa8f9e3e687c21a8806e0218192036819a1ba8bcd01bc01205a81c5009c026113806e0a0814e015803608083d5021c7a23fb9d9e3fa8f9a3f98f9e2298a3e1e280827bc87ca05b8c162f1819a2118235004c002444800a01782ce004820e3ea80e9004c0020b3911200780122298191020c566798406f010802603a829a01683e6085911e0b380024448a3e277802a229814e0b78a2a21e81a9016c0020098ef68cc80e60b3809201d802a02b4057062825100ac00200a404b002806e017403705380cd00ad1122208425008ce2210e910216a80aa1098c260f94013000800a01684ba1ef8601003c00e004400300d80220308086) (ReplayFast.packedGroup 2 0x109800613b8d6a1e2801e29a82ce1b28a3e105801a03a9d76187908a424a0963e9894e2548fce40582ba05b91a1001c016003800a44785ba000800e00583e6008842630991120019c9625582cd002c002005844e00487320a68022007800a00182ce069807e1d781ae05f82b61b48e22))))) (ReplayFast.packedGroup 1 0x1d6374800e002800600081f5001c0e2001400f00080c6001400b01380070008016444800e0f98022))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check1 : (runProg 6 (evenMask 217) (after0,get4 after0 0) part1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  have zu := m.upC
  have zp := m.poolC
  have zl := m.lowC
  have zb := m.bitC
  let f := assign z
  dsimp only
  have Z18:=zl 0 0 [1,2,4,8,16,32] (by decide)
  have Z34:=zl 0 1 [1,2,4,8,16,32] (by decide)
  have Z35:=m.sepC 1 (by decide)
  have Z87:=zl 1 1 [3,5,9,17,33] (by decide)
  have Z139:=zl 2 1 [3,6,10,18,34] (by decide)
  have Z141:=m.sepC 3 (by decide)
  have Z160:=zu 3 0 [7,19,35] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z172:=zu 3 1 [2,7,11] (by decide)
  have Z173:=zu 3 1 [2,7,19] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z178:=zu 3 1 [1,7,11] (by decide)
  have Z179:=zu 3 1 [1,7,19] (by decide)
  have Z180:=zu 3 1 [1,7,35] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z184:=zu 3 1 [7,11,19] (by decide)
  have Z185:=zu 3 1 [7,11,35] (by decide)
  have Z186:=zu 3 1 [7,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z190:=zl 3 1 [2,1,7,19,35] (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z266:=zu 5 0 [1,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z277:=zu 5 1 [4,7,37] (by decide)
  have Z286:=zu 5 1 [7,1,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z315:=zu 6 0 [4,14,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z324:=zl 6 0 [7,4,14,22,38] (by decide)
  have Z325:=zl 6 0 [7,2,14,22,38] (by decide)
  have Z328:=zu 6 1 [7,4,14] (by decide)
  have Z329:=zu 6 1 [7,4,22] (by decide)
  have Z330:=zu 6 1 [7,4,38] (by decide)
  have Z331:=zu 6 1 [7,2,14] (by decide)
  have Z332:=zu 6 1 [7,2,22] (by decide)
  have Z333:=zu 6 1 [7,2,38] (by decide)
  have Z334:=zu 6 1 [7,14,22] (by decide)
  have Z335:=zu 6 1 [7,14,38] (by decide)
  have Z336:=zu 6 1 [7,22,38] (by decide)
  have Z340:=zu 6 1 [4,14,22] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z343:=zu 6 1 [2,14,22] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z346:=zu 6 1 [14,22,38] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
  have Z353:=m.sepC 7 (by decide)
  have Z354:=zu 7 0 [6,5,3] (by decide)
  have Z355:=zu 7 0 [6,5,15] (by decide)
  have Z357:=zu 7 0 [6,5,39] (by decide)
  have Z358:=zu 7 0 [6,3,15] (by decide)
  have Z360:=zu 7 0 [6,3,39] (by decide)
  have Z362:=zu 7 0 [6,15,39] (by decide)
  have Z364:=zu 7 0 [5,3,15] (by decide)
  have Z366:=zu 7 0 [5,3,39] (by decide)
  have Z368:=zu 7 0 [5,15,39] (by decide)
  have Z371:=zu 7 0 [3,15,39] (by decide)
  have Z380:=zu 7 1 [6,5,3] (by decide)
  have Z383:=zu 7 1 [6,5,39] (by decide)
  have Z386:=zu 7 1 [6,3,39] (by decide)
  have Z392:=zu 7 1 [5,3,39] (by decide)
  have Z400:=zl 7 1 [6,5,3,15,23] (by decide)
  have Z401:=zl 7 1 [6,5,3,15,39] (by decide)
  have Z402:=zl 7 1 [6,5,3,23,39] (by decide)
  have Z403:=zl 7 1 [6,5,15,23,39] (by decide)
  have Z404:=zl 7 1 [6,3,15,23,39] (by decide)
  have Z405:=zl 7 1 [5,3,15,23,39] (by decide)
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
  have Z481:=zl 9 0 [8,11,13,1,41] (by decide)
  have Z483:=zl 9 0 [8,11,1,25,41] (by decide)
  have Z484:=zl 9 0 [8,13,1,25,41] (by decide)
  have Z485:=zl 9 0 [11,13,1,25,41] (by decide)
  have Z488:=zu 9 1 [8,11,25] (by decide)
  have Z489:=zu 9 1 [8,11,41] (by decide)
  have Z495:=zu 9 1 [8,25,41] (by decide)
  have Z499:=zu 9 1 [11,1,25] (by decide)
  have Z500:=zu 9 1 [11,1,41] (by decide)
  have Z501:=zu 9 1 [11,25,41] (by decide)
  have Z505:=zu 9 1 [1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z542:=zu 10 1 [11,8,42] (by decide)
  have Z545:=zu 10 1 [11,14,42] (by decide)
  have Z547:=zu 10 1 [11,2,42] (by decide)
  have Z548:=zu 10 1 [11,26,42] (by decide)
  have Z594:=zu 11 1 [10,9,27] (by decide)
  have Z599:=zu 11 1 [10,3,27] (by decide)
  have Z605:=zu 11 1 [9,3,27] (by decide)
  have Z607:=zu 11 1 [9,27,43] (by decide)
  have Z611:=zu 11 1 [3,27,43] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z729:=zu 14 0 [15,10,6] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z786:=zu 15 0 [14,7,47] (by decide)
  have Z787:=zu 15 0 [14,31,47] (by decide)
  have Z797:=zu 15 0 [7,31,47] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z894:=zu 17 0 [19,21,25] (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z930:=zl 17 1 [16,19,21,25,1] (by decide)
  have Z931:=zl 17 1 [16,19,21,25,49] (by decide)
  have Z932:=zl 17 1 [16,19,21,1,49] (by decide)
  have Z933:=zl 17 1 [16,19,25,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z941:=zu 18 0 [19,22,26] (by decide)
  have Z953:=zu 18 0 [22,26,2] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z967:=zu 18 1 [19,22,26] (by decide)
  have Z968:=zu 18 1 [19,22,2] (by decide)
  have Z969:=zu 18 1 [19,22,50] (by decide)
  have Z983:=zl 18 1 [19,16,22,26,2] (by decide)
  have Z984:=zl 18 1 [19,16,22,26,50] (by decide)
  have Z985:=zl 18 1 [19,16,22,2,50] (by decide)
  have Z986:=zl 18 1 [19,16,26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z989:=m.sepC 19 (by decide)
  have Z992:=zu 19 0 [18,17,3] (by decide)
  have Z993:=zu 19 0 [18,17,51] (by decide)
  have Z999:=zu 19 0 [18,3,51] (by decide)
  have Z1005:=zu 19 0 [17,3,51] (by decide)
  have Z1011:=zl 19 0 [18,17,23,27,51] (by decide)
  have Z1014:=zl 19 0 [18,23,27,3,51] (by decide)
  have Z1017:=zu 19 1 [18,17,27] (by decide)
  have Z1018:=zu 19 1 [18,17,3] (by decide)
  have Z1023:=zu 19 1 [18,27,3] (by decide)
  have Z1024:=zu 19 1 [18,27,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1029:=zu 19 1 [17,27,3] (by decide)
  have Z1030:=zu 19 1 [17,27,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1035:=zu 19 1 [27,3,51] (by decide)
  have Z1038:=zl 19 1 [18,17,23,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
  have Z1084:=zu 20 1 [22,4,52] (by decide)
  have Z1089:=zl 20 1 [21,22,16,28,4] (by decide)
  have Z1090:=zl 20 1 [21,22,16,28,52] (by decide)
  have Z1091:=zl 20 1 [21,22,16,4,52] (by decide)
  have Z1093:=zl 20 1 [21,16,28,4,52] (by decide)
  have Z1094:=zl 20 1 [22,16,28,4,52] (by decide)
  have Z1100:=zu 21 0 [20,17,29] (by decide)
  have Z1101:=zu 21 0 [20,17,5] (by decide)
  have Z1102:=zu 21 0 [20,17,53] (by decide)
  have Z1103:=zu 21 0 [20,29,5] (by decide)
  have Z1104:=zu 21 0 [20,29,53] (by decide)
  have Z1105:=zu 21 0 [20,5,53] (by decide)
  have Z1112:=zu 21 0 [17,29,5] (by decide)
  have Z1113:=zu 21 0 [17,29,53] (by decide)
  have Z1114:=zu 21 0 [17,5,53] (by decide)
  have Z1115:=zu 21 0 [29,5,53] (by decide)
  have Z1148:=m.sepC 22 (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1169:=zl 22 0 [23,20,18,30,6] (by decide)
  have Z1170:=zl 22 0 [23,20,18,30,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1185:=zu 22 1 [20,18,30] (by decide)
  have Z1186:=zu 22 1 [20,18,6] (by decide)
  have Z1187:=zu 22 1 [20,18,54] (by decide)
  have Z1188:=zu 22 1 [20,30,6] (by decide)
  have Z1189:=zu 22 1 [20,30,54] (by decide)
  have Z1190:=zu 22 1 [20,6,54] (by decide)
  have Z1191:=zu 22 1 [18,30,6] (by decide)
  have Z1193:=zu 22 1 [18,6,54] (by decide)
  have Z1194:=zu 22 1 [30,6,54] (by decide)
  have Z1195:=zl 22 1 [23,20,18,30,6] (by decide)
  have Z1196:=zl 22 1 [23,20,18,30,54] (by decide)
  have Z1197:=zl 22 1 [23,20,18,6,54] (by decide)
  have Z1198:=zl 22 1 [23,20,30,6,54] (by decide)
  have Z1199:=zl 22 1 [23,18,30,6,54] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1266:=zu 24 0 [26,28,8] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1296:=zu 24 1 [26,8,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1329:=zl 25 0 [24,27,29,17,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1335:=zu 25 1 [24,27,17] (by decide)
  have Z1337:=zu 25 1 [24,27,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1344:=zu 25 1 [27,29,17] (by decide)
  have Z1345:=zu 25 1 [27,29,9] (by decide)
  have Z1346:=zu 25 1 [27,29,57] (by decide)
  have Z1347:=zu 25 1 [27,17,9] (by decide)
  have Z1348:=zu 25 1 [27,17,57] (by decide)
  have Z1349:=zu 25 1 [27,9,57] (by decide)
  have Z1350:=zu 25 1 [29,17,9] (by decide)
  have Z1351:=zu 25 1 [29,17,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1358:=zl 25 1 [24,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1385:=zl 26 0 [27,30,18,10,58] (by decide)
  have Z1387:=zu 26 1 [27,24,30] (by decide)
  have Z1388:=zu 26 1 [27,24,18] (by decide)
  have Z1391:=zu 26 1 [27,30,18] (by decide)
  have Z1393:=zu 26 1 [27,30,58] (by decide)
  have Z1394:=zu 26 1 [27,18,10] (by decide)
  have Z1395:=zu 26 1 [27,18,58] (by decide)
  have Z1399:=zu 26 1 [24,30,58] (by decide)
  have Z1404:=zu 26 1 [30,18,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1440:=zu 27 1 [26,25,31] (by decide)
  have Z1441:=zu 27 1 [26,25,19] (by decide)
  have Z1442:=zu 27 1 [26,25,11] (by decide)
  have Z1445:=zu 27 1 [26,31,11] (by decide)
  have Z1447:=zu 27 1 [26,19,11] (by decide)
  have Z1450:=zu 27 1 [25,31,19] (by decide)
  have Z1451:=zu 27 1 [25,31,11] (by decide)
  have Z1453:=zu 27 1 [25,19,11] (by decide)
  have Z1456:=zu 27 1 [31,19,11] (by decide)
  have Z1461:=zl 27 1 [26,25,31,19,59] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1472:=zu 28 0 [29,24,12] (by decide)
  have Z1473:=zu 28 0 [29,24,60] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1484:=zu 28 0 [24,20,60] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1492:=zl 28 0 [30,24,20,12,60] (by decide)
  have Z1519:=m.sepC 29 (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1558:=zu 29 1 [31,25,61] (by decide)
  have Z1566:=zl 29 1 [28,31,25,21,13] (by decide)
  have Z1567:=zl 29 1 [28,31,25,21,61] (by decide)
  have Z1568:=zl 29 1 [28,31,25,13,61] (by decide)
  have Z1569:=zl 29 1 [28,31,21,13,61] (by decide)
  have Z1570:=zl 29 1 [28,25,21,13,61] (by decide)
  have Z1572:=m.sepC 30 (by decide)
  have Z1573:=zu 30 0 [31,28,26] (by decide)
  have Z1574:=zu 30 0 [31,28,22] (by decide)
  have Z1575:=zu 30 0 [31,28,14] (by decide)
  have Z1576:=zu 30 0 [31,28,62] (by decide)
  have Z1577:=zu 30 0 [31,26,22] (by decide)
  have Z1578:=zu 30 0 [31,26,14] (by decide)
  have Z1579:=zu 30 0 [31,26,62] (by decide)
  have Z1580:=zu 30 0 [31,22,14] (by decide)
  have Z1581:=zu 30 0 [31,22,62] (by decide)
  have Z1582:=zu 30 0 [31,14,62] (by decide)
  have Z1583:=zu 30 0 [28,26,22] (by decide)
  have Z1584:=zu 30 0 [28,26,14] (by decide)
  have Z1585:=zu 30 0 [28,26,62] (by decide)
  have Z1586:=zu 30 0 [28,22,14] (by decide)
  have Z1587:=zu 30 0 [28,22,62] (by decide)
  have Z1588:=zu 30 0 [28,14,62] (by decide)
  have Z1589:=zu 30 0 [26,22,14] (by decide)
  have Z1590:=zu 30 0 [26,22,62] (by decide)
  have Z1591:=zu 30 0 [26,14,62] (by decide)
  have Z1592:=zu 30 0 [22,14,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1606:=zu 30 1 [31,22,14] (by decide)
  have Z1607:=zu 30 1 [31,22,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1615:=zu 30 1 [26,22,14] (by decide)
  have Z1616:=zu 30 1 [26,22,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1618:=zu 30 1 [22,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1621:=zl 30 1 [31,28,26,14,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1652:=zu 31 1 [30,29,27] (by decide)
  have Z1658:=zu 31 1 [30,27,63] (by decide)
  have Z1664:=zu 31 1 [29,27,63] (by decide)
  have Z1675:=zl 31 1 [30,29,23,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1749:=zu 33 0 [37,41,1] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1769:=zu 33 1 [35,37,49] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
  have Z1772:=zu 33 1 [35,41,1] (by decide)
  have Z1774:=zu 33 1 [37,41,49] (by decide)
  have Z1775:=zu 33 1 [37,41,1] (by decide)
  have Z1778:=zl 33 1 [32,35,37,41,49] (by decide)
  have Z1779:=zl 33 1 [32,35,37,41,1] (by decide)
  have Z1780:=zl 33 1 [32,35,37,49,1] (by decide)
  have Z1781:=zl 33 1 [32,35,41,49,1] (by decide)
  have Z1782:=zl 33 1 [32,37,41,49,1] (by decide)
  have Z1784:=m.sepC 34 (by decide)
  have Z1833:=zl 34 1 [35,32,38,50,2] (by decide)
  have Z1837:=m.sepC 35 (by decide)
  have Z1838:=zu 35 0 [34,33,39] (by decide)
  have Z1843:=zu 35 0 [34,39,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1858:=zl 35 0 [34,33,39,43,51] (by decide)
  have Z1859:=zl 35 0 [34,33,39,43,3] (by decide)
  have Z1861:=zl 35 0 [34,33,43,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1867:=zu 35 1 [34,33,3] (by decide)
  have Z1869:=zu 35 1 [34,39,51] (by decide)
  have Z1873:=zu 35 1 [34,51,3] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1878:=zu 35 1 [33,43,3] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1880:=zu 35 1 [39,43,51] (by decide)
  have Z1883:=zu 35 1 [43,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1890:=m.sepC 36 (by decide)
  have Z1939:=zl 36 1 [37,38,32,52,4] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1944:=zu 37 0 [36,39,33] (by decide)
  have Z1949:=zu 37 0 [36,33,53] (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1959:=zu 37 0 [39,53,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1964:=zl 37 0 [36,39,33,45,53] (by decide)
  have Z1965:=zl 37 0 [36,39,33,45,5] (by decide)
  have Z1966:=zl 37 0 [36,39,33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1969:=zl 37 0 [39,33,45,53,5] (by decide)
  have Z1970:=zu 37 1 [36,39,33] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1981:=zu 37 1 [39,33,53] (by decide)
  have Z1982:=zu 37 1 [39,33,5] (by decide)
  have Z1983:=zu 37 1 [39,45,53] (by decide)
  have Z1984:=zu 37 1 [39,45,5] (by decide)
  have Z1985:=zu 37 1 [39,53,5] (by decide)
  have Z1986:=zu 37 1 [33,45,53] (by decide)
  have Z1987:=zu 37 1 [33,45,5] (by decide)
  have Z1988:=zu 37 1 [33,53,5] (by decide)
  have Z1989:=zu 37 1 [45,53,5] (by decide)
  have Z1990:=zl 37 1 [36,39,33,45,53] (by decide)
  have Z1991:=zl 37 1 [36,39,33,45,5] (by decide)
  have Z1992:=zl 37 1 [36,39,33,53,5] (by decide)
  have Z1993:=zl 37 1 [36,39,45,53,5] (by decide)
  have Z1994:=zl 37 1 [36,33,45,53,5] (by decide)
  have Z1995:=zl 37 1 [39,33,45,53,5] (by decide)
  have Z1996:=m.sepC 38 (by decide)
  have Z2006:=zu 38 0 [39,54,6] (by decide)
  have Z2009:=zu 38 0 [36,34,6] (by decide)
  have Z2012:=zu 38 0 [36,54,6] (by decide)
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
  have Z2034:=zu 38 1 [36,34,54] (by decide)
  have Z2035:=zu 38 1 [36,34,6] (by decide)
  have Z2038:=zu 38 1 [36,54,6] (by decide)
  have Z2041:=zu 38 1 [34,54,6] (by decide)
  have Z2043:=zl 38 1 [39,36,34,46,54] (by decide)
  have Z2044:=zl 38 1 [39,36,34,46,6] (by decide)
  have Z2046:=zl 38 1 [39,36,46,54,6] (by decide)
  have Z2047:=zl 38 1 [39,34,46,54,6] (by decide)
  have Z2048:=zl 38 1 [36,34,46,54,6] (by decide)
  have Z2049:=m.sepC 39 (by decide)
  have Z2050:=zu 39 0 [38,37,35] (by decide)
  have Z2051:=zu 39 0 [38,37,47] (by decide)
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2054:=zu 39 0 [38,35,47] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2057:=zu 39 0 [38,47,55] (by decide)
  have Z2058:=zu 39 0 [38,47,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2060:=zu 39 0 [37,35,47] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2063:=zu 39 0 [37,47,55] (by decide)
  have Z2064:=zu 39 0 [37,47,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2066:=zu 39 0 [35,47,55] (by decide)
  have Z2067:=zu 39 0 [35,47,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2069:=zu 39 0 [47,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2079:=zu 39 1 [38,37,7] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2082:=zu 39 1 [38,35,7] (by decide)
  have Z2085:=zu 39 1 [38,55,7] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2088:=zu 39 1 [37,35,7] (by decide)
  have Z2091:=zu 39 1 [37,55,7] (by decide)
  have Z2094:=zu 39 1 [35,55,7] (by decide)
  have Z2096:=zl 39 1 [38,37,35,47,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2199:=zu 41 1 [45,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2272:=zu 43 1 [42,41,11] (by decide)
  have Z2277:=zu 43 1 [42,35,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2329:=m.sepC 45 (by decide)
  have Z2381:=zl 45 1 [47,41,37,61,13] (by decide)
  have Z2456:=zl 47 0 [46,45,43,39,63] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  intro h14 h16 h22 h24 h64 h76 h78 h88 h92 h93 h112 h124
  have u14 := negOk (f:=f) (i:=14) (fun eq => h14 ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mp eq))
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u24 := negOk (f:=f) (i:=24) (fun eq => h24 ((cell (p:=z) (x:=23) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u12 := (R u76 (m.sepC 11 (by decide)) 76)
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u28 := (R u92 (m.sepC 27 (by decide)) 92)
  have u43 := (m.pinC 42 0 (by decide))
  have u107 := (m.pinC 42 1 (by decide))
  have u45 := (m.pinC 44 0 (by decide))
  have u109 := (m.pinC 44 1 (by decide))
  have u49 := (m.pinC 48 0 (by decide))
  have u113 := (m.pinC 48 1 (by decide))
  have bk1 := C4Bank424224423x1 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u1 (@R f) m.upC
  have bk43 := C4Bank424224423x43 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u43 (@R f) m.upC
  have bk45 := C4Bank424224423x45 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u45 (@R f) m.upC
  have bk49 := C4Bank424224423x49 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u49 (@R f) m.upC
  have bk65 := C4Bank424224423x65 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u65 (@R f) m.upC
  have bk107 := C4Bank424224423x107 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u107 (@R f) m.upC
  have bk109 := C4Bank424224423x109 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u109 (@R f) m.upC
  have bk113 := C4Bank424224423x113 (Valid f) (fun x s ns => neg (slot x s) ||| lits (fun y => neg (slot y s)) ns) u113 (@R f) m.upC
  have good : Claims4 f s32129 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(zb 48 1 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u22 Z1113 22),(R (R (zp true [13,31,55] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1987,(zp false [6,29,30] [] 0 0 (by decide)),Z1987,Z1987⟩,(R (zl 53 1 [52,55,49,61,21] (by decide)) u86 86)⟩,⟨⟨Z186,(R (R (zp true [13,35] [32] 0 1 (by decide)) u14 14) u78 78),Z186,Z186⟩,⟨Z1350,(zp true [14,31,62] [] 0 0 (by decide)),Z1350,Z1350⟩,⟨(R Z2100 u112 112),(zp false [18,24,30] [] 0 0 (by decide)),(R Z2100 u112 112),(R Z2100 u112 112)⟩,(zl 56 1 [57,58,60,40,24] (by decide))⟩,⟨⟨Z386,(zp true [37,41] [32] 0 1 (by decide)),Z386,Z386⟩,⟨Z1578,(R (R (zp true [28,31,59] [] 0 0 (by decide)) u93 93) u124 124),Z1578,Z1578⟩,⟨bk109.1.2.2.2.1,(R (R (zp false [23,53,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,(zu 61 1 [63,57,29] (by decide))⟩,⟨⟨(R u16 (R (R Z798 u12 12) u14 14) 16),(R (R (zp true [13,19,25] [] 0 0 (by decide)) u14 14) u78 78),(R u16 (R (R Z798 u12 12) u14 14) 16),(R u16 (R (R Z798 u12 12) u14 14) 16)⟩,⟨bk107.1.1.2.2.2.2,(zp false [3,20,29] [] 0 0 (by decide)),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,bk113.1.2.2.2.2.2,(zb 17 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(m.conC 2 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨Z1185,(R (R (R (zp true [13,37,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1185,Z1185⟩,⟨Z2021,(zp false [9,24,57] [] 0 0 (by decide)),Z2021,Z2021⟩,(zu 54 1 [55,50,38] (by decide))⟩,⟨⟨(R u22 Z263 22),(R (R (zp true [13,61] [32] 0 1 (by decide)) u14 14) u78 78),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1399,(zp true [19,25,41] [] 0 0 (by decide)),Z1399,Z1399⟩,⟨Z2204,(R (R (zp false [20,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z2204,Z2204⟩,(zu 57 1 [49,41,25] (by decide))⟩,⟨⟨(R (R Z480 u12 12) u14 14),(R (zp true [55,59] [32] 0 1 (by decide)) u124 124),(R (R Z480 u12 12) u14 14),(R (R Z480 u12 12) u14 14)⟩,⟨Z1605,(zp true [31,38,55] [] 0 0 (by decide)),Z1605,Z1605⟩,⟨bk45.2.2.1.1.2.2,(R (zp false [29,30,63] [] 0 0 (by decide)) u64 64),bk45.2.2.1.1.2.2,bk45.2.2.1.1.2.2⟩,(R (zl 62 0 [63,60,58,46,30] (by decide)) u64 64)⟩,⟨⟨Z933,(R (R (zp true [13,22,31] [] 0 0 (by decide)) u14 14) u78 78),Z933,Z933⟩,⟨Z1864,(R (R (zp false [5,9,23] [] 0 0 (by decide)) u24 24) u88 88),Z1864,Z1864⟩,(m.sepC 51 (by decide)),(zb 28 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 62 0 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1266,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1266,Z1266⟩,⟨Z2051,(R (R (zp false [17,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2051,Z2051⟩,(zl 54 1 [55,50,62,38,22] (by decide))⟩,⟨⟨Z324,(zp true [19,55] [32] 0 1 (by decide)),Z324,Z324⟩,⟨Z1473,(zp true [22,26,62] [] 0 0 (by decide)),Z1473,Z1473⟩,⟨bk107.1.2.2.2.1.1,(R (R (zp false [23,24,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,(R (zl 58 1 [59,56,62,50,26] (by decide)) u124 124)⟩,⟨⟨(R u107 (R u76 Z545 76) 107),(R (R (R (zp true [7,13,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u107 (R u76 Z545 76) 107),(R u107 (R u76 Z545 76) 107)⟩,⟨(R u92 Z1652 92),(R (R (zp false [9,23] [40] 1 0 (by decide)) u24 24) u88 88),(R u92 Z1652 92),(R u92 Z1652 92)⟩,⟨(R u49 Z2505 49),(zp false [33,39,51] [] 0 0 (by decide)),(R u49 Z2505 49),(R u49 Z2505 49)⟩,(zu 63 1 [62,61,55] (by decide))⟩,⟨⟨Z992,(R (R (zp true [13,25,41] [] 0 0 (by decide)) u14 14) u78 78),Z992,Z992⟩,⟨Z1889,(R (R (zp false [5,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z1889,Z1889⟩,(R (zl 51 1 [50,49,55,59,19] (by decide)) u124 124),(zb 33 5 (by decide))⟩⟩,⟨⟨⟨Z160,(R (R (zp true [13,14] [32] 0 1 (by decide)) u14 14) u78 78),Z160,Z160⟩,⟨Z1324,(zp true [14,22,26] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨Z2067,(zp false [17,33,57] [] 0 0 (by decide)),Z2067,Z2067⟩,(zu 55 1 [54,63,39] (by decide))⟩,⟨⟨Z348,(R (zp true [28,41] [32] 0 1 (by decide)) u93 93),Z348,Z348⟩,⟨(R u22 Z1530 22),(zp true [25,31,35] [] 0 0 (by decide)),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨bk107.2.1.2.1.2.1,(R (R (zp false [23,30,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,bk109.2.2.2.1.1⟩,⟨⟨bk109.1.1.1.2.1,(R (R (zp true [13,14,19] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1770,(R (R (zp false [23,54] [46] 0 1 (by decide)) u24 24) u88 88),Z1770,Z1770⟩,(R u113 (zl 48 1 [49,50,52,56,32,16] (by decide)) 113),(zb 3 4 (by decide))⟩,⟨⟨Z1042,(R (R (zp true [13,26,62] [] 0 0 (by decide)) u14 14) u78 78),Z1042,Z1042⟩,⟨Z1965,(zp false [5,39,53] [] 0 0 (by decide)),Z1965,Z1965⟩,(zl 52 1 [53,54,60,36,20] (by decide)),(zb 42 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 51 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1159,(R (R (zp true [13,35,37] [] 0 0 (by decide)) u14 14) u78 78),Z1159,Z1159⟩,⟨Z1991,(zp false [9,17,24] [] 0 0 (by decide)),Z1991,Z1991⟩,(R (zl 53 1 [55,49,61,37,21] (by decide)) u86 86)⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [13,38] [32] 0 1 (by decide)) u14 14) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1360,(zp true [14,41,61] [] 0 0 (by decide)),Z1360,Z1360⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(zp false [18,29,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,(zu 57 0 [59,61,25] (by decide))⟩,⟨⟨(R Z402 u88 88),(zp true [37,61] [32] 0 1 (by decide)),(R Z402 u88 88),(R Z402 u88 88)⟩,⟨Z1582,(R (zp true [28,35,55] [] 0 0 (by decide)) u93 93),Z1582,Z1582⟩,⟨bk109.2.1.1.2.2.2,(zp false [24,29,30] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,(zu 61 1 [57,53,45] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(R (R (zp true [13,19,35] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1837,(R (R (zp false [3,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z1837,Z1837⟩,bk49.2.1.1.1.2.1,(zb 18 5 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(m.conC 8 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1189,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1189,Z1189⟩,⟨Z2032,(R (zp false [9,57,63] [] 0 0 (by decide)) u64 64),Z2032,Z2032⟩,(zu 54 1 [55,38,22] (by decide))⟩,⟨⟨Z286,(zp true [14,37] [32] 0 1 (by decide)),Z286,Z286⟩,⟨(R u92 Z1441 92),(zp true [19,26,62] [] 0 0 (by decide)),(R u92 Z1441 92),(R u92 Z1441 92)⟩,⟨bk43.1.2.2.2.1.2,(zp false [20,29,30] [] 0 0 (by decide)),bk43.1.2.2.2.1.2,bk43.1.2.2.2.1.2⟩,(R (zl 57 1 [56,59,49,41,25] (by decide)) u124 124)⟩,⟨⟨(R (R Z485 u12 12) u14 14),(R (R (zp true [7,13,19] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z485 u12 12) u14 14),(R (R Z485 u12 12) u14 14)⟩,⟨Z1615,(R (zp true [31,59,62] [] 0 0 (by decide)) u124 124),Z1615,Z1615⟩,⟨bk109.2.1.2.2.1,(zp false [29,39,51] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,(zu 62 1 [63,60,54] (by decide))⟩,⟨⟨Z953,(R (R (zp true [13,22,41] [] 0 0 (by decide)) u14 14) u78 78),Z953,Z953⟩,⟨Z1873,(zp false [5,17,29] [] 0 0 (by decide)),Z1873,Z1873⟩,(zu 51 0 [55,35,19] (by decide)),(m.conC 5 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 62 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨(R Z1301 u93 93),(R (R (zp true [13,55,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨Z2055,(R (R (zp false [17,23,54] [] 0 0 (by decide)) u24 24) u88 88),Z2055,Z2055⟩,(zu 55 0 [54,53,39] (by decide))⟩,⟨⟨Z330,(zp true [25,26] [16] 1 0 (by decide)),Z330,Z330⟩,⟨Z1488,(R (zp true [22,28,62] [] 0 0 (by decide)) u93 93),Z1488,Z1488⟩,⟨bk107.2.1.1.1.2.2,(R (R (zp false [23,24,54] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,(R (zl 59 0 [58,57,51,43,27] (by decide)) u28 28)⟩,⟨⟨bk107.1.1.2.1.2.1,(zp true [7,19,35] [] 0 0 (by decide)),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp false [18,39] [40] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.1.1.1.1.2.2,(zp false [39,51,54] [] 0 0 (by decide)),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,(R (R (zl 63 1 [62,61,59,55,47] (by decide)) u112 112) u124 124)⟩,⟨⟨(R (R Z1011 u24 24) u28 28),(R (R (zp true [13,25,61] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨bk109.1.1.2.2.1,(R (R (zp false [5,23,53] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,(m.sepC 52 (by decide)),(zb 35 4 (by decide))⟩⟩,⟨⟨⟨(R Z167 u12 12),(R (R (zp true [13,22] [32] 0 1 (by decide)) u14 14) u78 78),(R Z167 u12 12),(R Z167 u12 12)⟩,⟨(R Z1329 u28 28),(zp true [14,25,38] [] 0 0 (by decide)),(R Z1329 u28 28),(R Z1329 u28 28)⟩,⟨Z2078,(R (zp false [17,53,63] [] 0 0 (by decide)) u64 64),Z2078,Z2078⟩,(zu 55 1 [51,63,39] (by decide))⟩,⟨⟨Z354,(zp true [31,55] [32] 0 1 (by decide)),Z354,Z354⟩,⟨Z1558,(R (zp true [25,55,59] [] 0 0 (by decide)) u124 124),Z1558,Z1558⟩,⟨bk45.1.2.2.2.1,(R (R (zp false [23,33,51] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.1,bk45.1.2.2.2.1⟩,(m.sepC 61 (by decide))⟩,⟨⟨(R u16 Z729 16),(R (R (R (zp true [13,14,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨Z1775,(zp false [24,30] [40] 0 0 (by decide)),Z1775,Z1775⟩,bk49.1.2.2.1.2.2,(zb 9 0 (by decide))⟩,⟨⟨(R (R Z1089 u86 86) u93 93),(R (R (R (zp true [13,28,38] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R (R Z1089 u86 86) u93 93),(R (R Z1089 u86 86) u93 93)⟩,⟨Z1970,(R (zp false [5,53,63] [] 0 0 (by decide)) u64 64),Z1970,Z1970⟩,(zu 53 0 [55,61,37] (by decide)),(zb 42 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 54 5 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1163,(R (R (zp true [13,35,55] [] 0 0 (by decide)) u14 14) u78 78),Z1163,Z1163⟩,⟨Z1995,(R (R (zp false [9,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1995,Z1995⟩,(zu 54 0 [55,38,22] (by decide))⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u14 14) u78 78) u112 112),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨(R Z1383 u28 28),(zp true [19,22,26] [] 0 0 (by decide)),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2175,(zp false [18,39,51] [] 0 0 (by decide)),Z2175,Z2175⟩,(zu 57 0 [61,41,25] (by decide))⟩,⟨⟨Z406,(zp true [41,55] [16] 1 0 (by decide)),Z406,Z406⟩,⟨Z1586,(R (R (zp true [28,47,62] [] 0 0 (by decide)) u93 93) u112 112),Z1586,Z1586⟩,⟨bk109.1.2.1.2.2.1,(zp false [24,29,57] [] 0 0 (by decide)),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,(zl 61 1 [60,63,57,53,45] (by decide))⟩,⟨⟨Z883,(R (R (R (zp true [13,19,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z883,Z883⟩,⟨Z1850,(zp false [3,24,29] [] 0 0 (by decide)),Z1850,Z1850⟩,bk113.2.1.2.1.2.1,(zb 22 3 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(m.conC 0 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨Z1194,(R (R (zp true [13,38,62] [] 0 0 (by decide)) u14 14) u78 78),Z1194,Z1194⟩,⟨Z2041,(R (R (zp false [17,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2041,Z2041⟩,(zu 54 1 [50,62,38] (by decide))⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (zp true [14,59] [32] 0 1 (by decide)) u124 124),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u92 Z1450 92),(zp true [19,31,41] [] 0 0 (by decide)),(R u92 Z1450 92),(R u92 Z1450 92)⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [20,29,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,bk43.2.2.2.2.1.2⟩,⟨⟨(R u76 Z499 76),(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u76 Z499 76),(R u76 Z499 76)⟩,⟨(R Z1619 u93 93),(R (zp true [35,47,55] [] 0 0 (by decide)) u112 112),(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.2 45),(R (zp false [29,51,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.2 45),(R u45 bk43.2.2.1.2.1.2 45)⟩,(zu 62 1 [63,54,30] (by decide))⟩,⟨⟨Z968,(R (R (zp true [13,22,61] [] 0 0 (by decide)) u14 14) u78 78),Z968,Z968⟩,⟨Z1879,(R (R (zp false [5,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z1879,Z1879⟩,(zu 51 1 [50,55,35] (by decide)),(zb 31 3 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.1,(R (R (zp true [7,13] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.1.2.1.1,bk65.2.1.2.1.1⟩,⟨(R Z1306 u93 93),(zp true [14,19,22] [] 0 0 (by decide)),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨Z2059,(zp false [17,24,57] [] 0 0 (by decide)),Z2059,Z2059⟩,(R (R (zl 55 0 [54,53,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨Z334,(R (zp true [25,59] [32] 0 1 (by decide)) u124 124),Z334,Z334⟩,⟨Z1492,(zp true [22,31,62] [] 0 0 (by decide)),Z1492,Z1492⟩,⟨bk107.2.1.1.2.1.2,(R (R (zp false [23,29,33] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,bk45.2.2.2.2.1.1⟩,⟨⟨(R u92 (R u76 Z594 76) 92),(R (zp true [7,31,47] [] 0 0 (by decide)) u112 112),(R u92 (R u76 Z594 76) 92),(R u92 (R u76 Z594 76) 92)⟩,⟨Z1731,(R (R (zp false [23,29] [40] 1 0 (by decide)) u24 24) u88 88),Z1731,Z1731⟩,⟨bk113.1.1.2.1.2.1,(R (zp false [51,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,(R (R (zl 63 1 [62,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨(R u92 Z1023 92),(R (R (zp true [13,26,35] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1023 92),(R u92 Z1023 92)⟩,⟨Z1939,(zp false [5,24,53] [] 0 0 (by decide)),Z1939,Z1939⟩,bk113.2.2.1.1.2.2,(zb 38 2 (by decide))⟩⟩,⟨⟨⟨(R u76 Z176 76),(R (R (zp true [13,26] [32] 0 1 (by decide)) u14 14) u78 78),(R u76 Z176 76),(R u76 Z176 76)⟩,⟨Z1341,(zp true [14,26,31] [] 0 0 (by decide)),Z1341,Z1341⟩,⟨Z2085,(zp false [18,20,30] [] 0 0 (by decide)),Z2085,Z2085⟩,(R (zl 55 1 [54,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨Z360,(zp true [35,41] [32] 0 1 (by decide)),Z360,Z360⟩,⟨(R (R (R Z1569 u78 78) u86 86) u93 93),(zp true [26,31,37] [] 0 0 (by decide)),(R (R (R Z1569 u78 78) u86 86) u93 93),(R (R (R Z1569 u78 78) u86 86) u93 93)⟩,⟨bk45.1.2.2.1.2.1,(R (R (zp false [23,39,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.2.1,bk45.1.2.2.1.2.1⟩,(R (zl 61 0 [60,63,53,45,29] (by decide)) u64 64)⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [13,14,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1781,(R (zp false [53,63] [46] 0 1 (by decide)) u64 64),Z1781,Z1781⟩,bk113.1.2.2.1.1,(zb 9 4 (by decide))⟩,⟨⟨(R Z1094 u93 93),(R (R (R (R (zp true [13,28,59] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u124 124),(R Z1094 u93 93),(R Z1094 u93 93)⟩,⟨Z1976,(R (R (zp false [6,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1976,Z1976⟩,(zu 53 1 [52,55,61] (by decide)),(m.conC 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(m.conC 9 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1168,(R (R (zp true [13,37,38] [] 0 0 (by decide)) u14 14) u78 78),Z1168,Z1168⟩,⟨Z2012,(R (R (zp false [9,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2012,Z2012⟩,(zl 54 0 [52,50,62,38,22] (by decide))⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [13,55] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R u92 Z1391 92),(zp true [19,22,62] [] 0 0 (by decide)),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2199,(R (R (zp false [20,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z2199,Z2199⟩,(zu 57 1 [56,41,25] (by decide))⟩,⟨⟨bk65.2.2.2.1.2.1,(zp true [41,62] [32] 0 1 (by decide)),bk65.2.2.2.1.2.1,bk65.2.2.2.1.2.1⟩,⟨Z1590,(R (zp true [31,35,47] [] 0 0 (by decide)) u112 112),Z1590,Z1590⟩,⟨(R u109 Z2328 109),(R (zp false [24,30,63] [] 0 0 (by decide)) u64 64),(R u109 Z2328 109),(R u109 Z2328 109)⟩,(zl 61 1 [60,57,53,45,29] (by decide))⟩,⟨⟨Z924,(R (R (zp true [13,19,62] [] 0 0 (by decide)) u14 14) u78 78),Z924,Z924⟩,⟨Z1859,(zp false [3,29,51] [] 0 0 (by decide)),Z1859,Z1859⟩,bk113.2.1.1.1.2.2,(zb 26 0 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(m.conC 7 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨(R Z1198 u88 88),(R (R (zp true [13,41,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2047,(R (zp false [17,20,63] [] 0 0 (by decide)) u64 64),Z2047,Z2047⟩,(zl 54 1 [55,52,50,62,38] (by decide))⟩,⟨⟨Z310,(zp true [19,25] [16] 1 0 (by decide)),Z310,Z310⟩,⟨(R (R u92 Z1461 92) u124 124),(zp true [19,35,41] [] 0 0 (by decide)),(R (R u92 Z1461 92) u124 124),(R (R u92 Z1461 92) u124 124)⟩,⟨bk107.1.2.2.2.2.1,(zp false [20,39,53] [] 0 0 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,bk107.2.2.1.2.2.2⟩,⟨⟨(R Z510 u78 78),(R (R (zp true [7,13,38] [] 0 0 (by decide)) u14 14) u78 78),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1624 u93 93),(R (R (zp false [3,23] [46] 0 1 (by decide)) u24 24) u88 88),(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(zp false [30,39,51] [] 0 0 (by decide)),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,(zl 62 1 [63,60,58,46,30] (by decide))⟩,⟨⟨Z985,(R (R (zp true [13,25,31] [] 0 0 (by decide)) u14 14) u78 78),Z985,Z985⟩,⟨Z1885,(zp false [5,20,39] [] 0 0 (by decide)),Z1885,Z1885⟩,(zu 51 1 [49,55,19] (by decide)),(zb 33 0 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(zp true [7,55] [32] 0 1 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1314,(R (zp true [14,19,47] [] 0 0 (by decide)) u112 112),Z1314,Z1314⟩,⟨Z2063,(zp false [17,29,51] [] 0 0 (by decide)),Z2063,Z2063⟩,(zu 55 1 [54,53,63] (by decide))⟩,⟨⟨Z341,(zp true [26,37] [32] 0 1 (by decide)),Z341,Z341⟩,⟨Z1523,(zp true [25,26,38] [] 0 0 (by decide)),Z1523,Z1523⟩,⟨bk43.2.1.2.2.1.1,(R (R (zp false [23,29,54] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,bk45.2.2.2.2.1.2⟩,⟨⟨(R u92 (R u76 Z611 76) 92),(zp true [7,35,55] [] 0 0 (by decide)),(R u92 (R u76 Z611 76) 92),(R u92 (R u76 Z611 76) 92)⟩,⟨Z1755,(R (R (zp false [23,39] [40] 1 0 (by decide)) u24 24) u88 88),Z1755,Z1755⟩,⟨bk113.1.1.2.2.2.1,(R (zp false [54,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,(m.conC 4 (by decide))⟩,⟨⟨(R u92 Z1030 92),(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u92 Z1030 92),(R u92 Z1030 92)⟩,⟨Z1955,(zp false [5,29,51] [] 0 0 (by decide)),Z1955,Z1955⟩,bk113.2.2.1.2.2.2,(zb 41 0 (by decide))⟩⟩,⟨⟨⟨Z180,(R (R (zp true [13,31] [16] 1 0 (by decide)) u14 14) u78 78),Z180,Z180⟩,⟨(R u92 Z1346 92),(R (R (zp true [14,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨Z2094,(R (R (zp false [18,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2094,Z2094⟩,bk113.2.2.2.2.1.1⟩,⟨⟨(R u16 Z368 16),(zp true [35,61] [32] 0 1 (by decide)),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1574,(zp true [26,31,62] [] 0 0 (by decide)),Z1574,Z1574⟩,⟨bk45.2.1.1.2.2.2,(R (R (zp false [23,51,54] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,(zu 61 1 [60,57,29] (by decide))⟩,⟨⟨(R u16 Z785 16),(R (R (R (zp true [13,14,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨bk43.1.1.2.2.1.2,(R (R (zp false [3,6,23] [] 0 0 (by decide)) u24 24) u88 88),bk43.1.1.2.2.1.2,bk43.1.1.2.2.1.2⟩,bk113.1.2.2.2.2.1,(zb 14 4 (by decide))⟩,⟨⟨(R u22 Z1103 22),(R (R (zp true [13,31,37] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1983,(R (R (zp false [6,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z1983,Z1983⟩,(zu 53 1 [55,49,37] (by decide)),(zb 47 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 48 4 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u22 Z1114 22),(R (R (R (zp true [13,31,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1988,(R (zp false [6,29,63] [] 0 0 (by decide)) u64 64),Z1988,Z1988⟩,(R (zl 53 1 [52,55,49,37,21] (by decide)) u86 86)⟩,⟨⟨(R u76 Z187 76),(R (R (zp true [13,37] [16] 1 0 (by decide)) u14 14) u78 78),(R u76 Z187 76),(R u76 Z187 76)⟩,⟨Z1351,(zp true [14,35,55] [] 0 0 (by decide)),Z1351,Z1351⟩,⟨(R Z2101 u112 112),(R (zp false [18,24,63] [] 0 0 (by decide)) u64 64),(R Z2101 u112 112),(R Z2101 u112 112)⟩,(m.sepC 57 (by decide))⟩,⟨⟨Z392,(R (zp true [37,47] [32] 0 1 (by decide)) u112 112),Z392,Z392⟩,⟨Z1579,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1579,Z1579⟩,⟨bk109.2.1.1.1.1,(R (R (R (zp false [23,53,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,(zu 61 1 [63,53,45] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (R (zp true [13,19,26] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨bk107.1.1.2.2.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,bk113.1.2.1.2.1,(zb 17 4 (by decide))⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 59 0 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1186,(R (R (zp true [13,37,61] [] 0 0 (by decide)) u14 14) u78 78),Z1186,Z1186⟩,⟨Z2022,(zp false [9,29,57] [] 0 0 (by decide)),Z2022,Z2022⟩,(zu 54 1 [55,50,22] (by decide))⟩,⟨⟨(R u22 Z266 22),(R (R (zp true [13,62] [16] 1 0 (by decide)) u14 14) u78 78),(R u22 Z266 22),(R u22 Z266 22)⟩,⟨Z1404,(zp true [19,25,55] [] 0 0 (by decide)),Z1404,Z1404⟩,⟨Z2205,(R (R (zp false [20,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2205,Z2205⟩,(R (zl 57 1 [56,59,61,49,41] (by decide)) u124 124)⟩,⟨⟨(R (R Z481 u12 12) u14 14),(zp true [55,61] [32] 0 1 (by decide)),(R (R Z481 u12 12) u14 14),(R (R Z481 u12 12) u14 14)⟩,⟨Z1606,(R (zp true [31,38,59] [] 0 0 (by decide)) u124 124),Z1606,Z1606⟩,⟨bk45.2.1.2.2.1,(zp false [29,33,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,(R (zl 62 0 [63,60,54,46,30] (by decide)) u64 64)⟩,⟨⟨(R Z934 u86 86),(R (R (zp true [13,22,35] [] 0 0 (by decide)) u14 14) u78 78),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨Z1866,(R (zp false [5,9,63] [] 0 0 (by decide)) u64 64),Z1866,Z1866⟩,(zu 51 0 [50,55,59] (by decide)),(zb 28 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 6 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1283,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1283,Z1283⟩,⟨Z2052,(R (R (zp false [17,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2052,Z2052⟩,(zl 54 1 [52,50,62,38,22] (by decide))⟩,⟨⟨Z325,(zp true [19,61] [32] 0 1 (by decide)),Z325,Z325⟩,⟨Z1477,(R (zp true [22,28,31] [] 0 0 (by decide)) u93 93),Z1477,Z1477⟩,⟨bk107.1.2.2.1.2.1,(R (R (zp false [23,24,30] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,(R (zl 59 0 [58,57,63,51,43] (by decide)) u64 64)⟩,⟨⟨(R u107 (R u76 Z547 76) 107),(R (R (zp true [7,13,61] [] 0 0 (by decide)) u14 14) u78 78),(R u107 (R u76 Z547 76) 107),(R u107 (R u76 Z547 76) 107)⟩,⟨(R u92 Z1658 92),(R (R (zp false [17,23] [40] 1 0 (by decide)) u24 24) u88 88),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨bk113.1.1.1.2.1,(R (zp false [33,39,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,(zu 63 1 [62,61,31] (by decide))⟩,⟨⟨Z993,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z993,Z993⟩,⟨Z1890,(R (R (zp false [5,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z1890,Z1890⟩,(R (zl 51 1 [50,49,59,35,19] (by decide)) u124 124),(zb 35 0 (by decide))⟩⟩,⟨⟨⟨Z164,(R (R (zp true [13,19] [16] 1 0 (by decide)) u14 14) u78 78),Z164,Z164⟩,⟨Z1325,(R (zp true [14,22,28] [] 0 0 (by decide)) u93 93),Z1325,Z1325⟩,⟨Z2068,(zp false [17,39,51] [] 0 0 (by decide)),Z2068,Z2068⟩,(zu 55 1 [53,51,63] (by decide))⟩,⟨⟨Z349,(R (R (zp true [28,59] [32] 0 1 (by decide)) u93 93) u124 124),Z349,Z349⟩,⟨Z1532,(zp true [25,35,55] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨(R u107 (R u76 Z2272 76) 107),(R (R (zp false [23,30,54] [] 0 0 (by decide)) u24 24) u88 88),(R u107 (R u76 Z2272 76) 107),(R u107 (R u76 Z2272 76) 107)⟩,bk109.2.2.2.2.2.2⟩,⟨⟨bk109.1.1.1.1.2,(R (R (zp true [13,14,22] [] 0 0 (by decide)) u14 14) u78 78),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1771,(R (R (zp false [23,57] [40] 1 0 (by decide)) u24 24) u88 88),Z1771,Z1771⟩,bk49.1.2.1.2.2.2,(zb 3 5 (by decide))⟩,⟨⟨(R u22 Z1044 22),(R (R (R (zp true [13,28,31] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1966,(R (zp false [5,39,63] [] 0 0 (by decide)) u64 64),Z1966,Z1966⟩,(m.sepC 53 (by decide)),(zb 42 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 54 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1160,(R (R (zp true [13,35,38] [] 0 0 (by decide)) u14 14) u78 78),Z1160,Z1160⟩,⟨Z1992,(zp false [9,17,29] [] 0 0 (by decide)),Z1992,Z1992⟩,(m.sepC 54 (by decide))⟩,⟨⟨bk65.2.2.1.2.1.2,(R (R (zp true [13,41] [16] 1 0 (by decide)) u14 14) u78 78),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1371,(R (zp true [14,47,62] [] 0 0 (by decide)) u112 112),Z1371,Z1371⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [18,29,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,(zu 57 0 [59,49,41] (by decide))⟩,⟨⟨(R (R Z403 u80 80) u88 88),(zp true [37,62] [32] 0 1 (by decide)),(R (R Z403 u80 80) u88 88),(R (R Z403 u80 80) u88 88)⟩,⟨Z1583,(R (R (zp true [28,38,47] [] 0 0 (by decide)) u93 93) u112 112),Z1583,Z1583⟩,⟨bk109.2.1.1.1.2,(zp false [24,29,39] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,(zu 61 1 [57,53,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(R (R (zp true [13,19,37] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1838,(R (R (zp false [3,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z1838,Z1838⟩,bk49.2.1.1.1.1,(zb 19 3 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 59 3 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1190,(R (R (zp true [13,38,55] [] 0 0 (by decide)) u14 14) u78 78),Z1190,Z1190⟩,⟨Z2034,(zp false [17,18,20] [] 0 0 (by decide)),Z2034,Z2034⟩,(zu 54 1 [52,62,38] (by decide))⟩,⟨⟨(R (R Z294 u78 78) u86 86),(zp true [14,41] [32] 0 1 (by decide)),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u92 (R u76 Z1442 76) 92),(R (zp true [19,28,31] [] 0 0 (by decide)) u93 93),(R u92 (R u76 Z1442 76) 92),(R u92 (R u76 Z1442 76) 92)⟩,⟨bk43.2.1.1.1.1,(zp false [20,29,39] [] 0 0 (by decide)),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,(zl 57 1 [56,61,49,41,25] (by decide))⟩,⟨⟨(R u76 Z488 76),(R (R (zp true [7,13,22] [] 0 0 (by decide)) u14 14) u78 78),(R u76 Z488 76),(R u76 Z488 76)⟩,⟨Z1616,(R (zp true [35,37,47] [] 0 0 (by decide)) u112 112),Z1616,Z1616⟩,⟨bk109.2.1.2.2.2.1,(zp false [29,39,53] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,(zu 62 1 [63,60,30] (by decide))⟩,⟨⟨Z959,(R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z959,Z959⟩,⟨Z1875,(zp false [5,17,39] [] 0 0 (by decide)),Z1875,Z1875⟩,(zu 51 0 [59,35,19] (by decide)),(zb 31 0 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(zb 62 4 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨(R Z1302 u93 93),(R (R (R (zp true [13,59,61] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨Z2056,(R (R (zp false [17,23,57] [] 0 0 (by decide)) u24 24) u88 88),Z2056,Z2056⟩,(zu 55 0 [54,51,39] (by decide))⟩,⟨⟨Z331,(R (zp true [25,28] [16] 1 0 (by decide)) u93 93),Z331,Z331⟩,⟨Z1489,(zp true [22,31,35] [] 0 0 (by decide)),Z1489,Z1489⟩,⟨bk107.2.1.1.1.2.1,(R (R (zp false [23,24,57] [] 0 0 (by decide)) u24 24) u88 88),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,(R (R (zl 59 0 [58,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,19,47] [] 0 0 (by decide)) u112 112),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp false [20,23] [40] 1 0 (by decide)) u24 24) u88 88),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [39,51,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,(R (zl 63 1 [62,61,59,55,31] (by decide)) u124 124)⟩,⟨⟨(R (R Z1014 u24 24) u28 28),(R (R (zp true [13,25,62] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨bk109.1.1.2.1.2,(R (R (zp false [5,23,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,bk49.2.2.1.1.2.2,(zb 37 0 (by decide))⟩⟩,⟨⟨⟨(R u76 Z172 76),(R (R (zp true [13,25] [16] 1 0 (by decide)) u14 14) u78 78),(R u76 Z172 76),(R u76 Z172 76)⟩,⟨(R Z1330 u28 28),(R (zp true [14,25,47] [] 0 0 (by decide)) u112 112),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨Z2079,(R (zp false [17,57,63] [] 0 0 (by decide)) u64 64),Z2079,Z2079⟩,(R (zl 55 1 [54,53,51,63,23] (by decide)) u88 88)⟩,⟨⟨(R u16 Z355 16),(zp true [31,61] [32] 0 1 (by decide)),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R (R (R Z1566 u78 78) u86 86) u93 93),(R (zp true [26,28,31] [] 0 0 (by decide)) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93),(R (R (R Z1566 u78 78) u86 86) u93 93)⟩,⟨bk45.2.1.1.1.1,(R (R (zp false [23,33,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,(zu 61 0 [57,53,29] (by decide))⟩,⟨⟨Z750,(R (R (zp true [13,14,31] [] 0 0 (by decide)) u14 14) u78 78),Z750,Z750⟩,⟨Z1778,(R (zp false [24,63] [40] 0 0 (by decide)) u64 64),Z1778,Z1778⟩,bk49.1.2.2.1.2.1,(zb 9 1 (by decide))⟩,⟨⟨(R (R Z1090 u86 86) u93 93),(R (R (R (zp true [13,28,41] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R (R Z1090 u86 86) u93 93),(R (R Z1090 u86 86) u93 93)⟩,⟨Z1972,(R (zp false [5,57,63] [] 0 0 (by decide)) u64 64),Z1972,Z1972⟩,(R u22 (zu 53 0 [55,61,21] (by decide)) 22),(zb 44 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 55 0 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1164,(R (R (R (zp true [13,35,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1164,Z1164⟩,⟨Z1996,(R (zp false [9,20,63] [] 0 0 (by decide)) u64 64),Z1996,Z1996⟩,(zu 54 0 [62,38,22] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.1,(R (R (R (zp true [13,47] [32] 0 0 (by decide)) u14 14) u78 78) u112 112),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1385 u28 28),(R (zp true [19,22,28] [] 0 0 (by decide)) u93 93),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2176,(R (R (zp false [20,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2176,Z2176⟩,(zl 57 0 [56,61,49,41,25] (by decide))⟩,⟨⟨bk1.2.2.2.2.1.2,(zp true [41,55] [32] 0 1 (by decide)),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨Z1587,(zp true [31,35,37] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨bk109.1.2.1.2.1,(R (zp false [24,29,63] [] 0 0 (by decide)) u64 64),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,(zl 61 1 [60,63,57,53,29] (by decide))⟩,⟨⟨(R u22 Z894 22),(R (R (zp true [13,19,55] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1853,(zp false [3,29,30] [] 0 0 (by decide)),Z1853,Z1853⟩,bk113.2.1.2.1.1,(zb 22 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(m.conC 1 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1195 u88 88),(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2043,(zp false [17,20,29] [] 0 0 (by decide)),Z2043,Z2043⟩,(zu 54 1 [50,62,22] (by decide))⟩,⟨⟨(R (R Z298 u78 78) u86 86),(zp true [14,61] [16] 1 0 (by decide)),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u92 (R u76 Z1451 76) 92),(R (zp true [19,31,47] [] 0 0 (by decide)) u112 112),(R u92 (R u76 Z1451 76) 92),(R u92 (R u76 Z1451 76) 92)⟩,⟨bk43.1.2.1.2.2.1,(R (zp false [20,30,63] [] 0 0 (by decide)) u64 64),bk43.1.2.1.2.2.1,bk43.1.2.1.2.2.1⟩,bk43.2.2.2.1.2.1⟩,⟨⟨(R u76 Z500 76),(R (R (zp true [7,13,31] [] 0 0 (by decide)) u14 14) u78 78),(R u76 Z500 76),(R u76 Z500 76)⟩,⟨(R Z1620 u93 93),(R (zp true [37,47,55] [] 0 0 (by decide)) u112 112),(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(R (zp false [29,53,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,(zu 62 1 [60,54,30] (by decide))⟩,⟨⟨Z969,(R (R (zp true [13,22,62] [] 0 0 (by decide)) u14 14) u78 78),Z969,Z969⟩,⟨Z1880,(R (R (zp false [5,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z1880,Z1880⟩,(zu 51 1 [50,55,19] (by decide)),(zb 31 4 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zp true [7,14] [32] 0 1 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1307,(zp true [14,19,25] [] 0 0 (by decide)),Z1307,Z1307⟩,⟨Z2060,(R (zp false [17,24,63] [] 0 0 (by decide)) u64 64),Z2060,Z2060⟩,(R (R (zl 55 0 [54,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨Z335,(zp true [25,61] [32] 0 1 (by decide)),Z335,Z335⟩,⟨Z1519,(R (zp true [22,38,47] [] 0 0 (by decide)) u112 112),Z1519,Z1519⟩,⟨(R u107 Z2241 107),(R (R (zp false [23,29,39] [] 0 0 (by decide)) u24 24) u88 88),(R u107 Z2241 107),(R u107 Z2241 107)⟩,bk45.2.2.2.1.1⟩,⟨⟨(R u92 (R u76 Z599 76) 92),(zp true [7,31,55] [] 0 0 (by decide)),(R u92 (R u76 Z599 76) 92),(R u92 (R u76 Z599 76) 92)⟩,⟨Z1742,(R (R (zp false [23,29] [46] 0 1 (by decide)) u24 24) u88 88),Z1742,Z1742⟩,⟨bk113.1.1.2.1.1,(R (zp false [51,54,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,(R (R (zl 63 1 [61,59,55,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨(R u92 Z1024 92),(R (R (zp true [13,26,37] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1024 92),(R u92 Z1024 92)⟩,⟨Z1943,(zp false [5,29,30] [] 0 0 (by decide)),Z1943,Z1943⟩,bk113.2.2.1.1.2.1,(zb 38 3 (by decide))⟩⟩,⟨⟨⟨Z177,(R (R (R (zp true [13,28] [16] 1 0 (by decide)) u14 14) u78 78) u93 93),Z177,Z177⟩,⟨Z1342,(R (zp true [14,26,47] [] 0 0 (by decide)) u112 112),Z1342,Z1342⟩,⟨Z2087,(R (zp false [18,20,63] [] 0 0 (by decide)) u64 64),Z2087,Z2087⟩,(R (zl 55 1 [53,51,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R u16 Z362 16),(R (zp true [35,47] [32] 0 1 (by decide)) u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R (R (R Z1570 u78 78) u86 86) u93 93),(zp true [26,31,41] [] 0 0 (by decide)),(R (R (R Z1570 u78 78) u86 86) u93 93),(R (R (R Z1570 u78 78) u86 86) u93 93)⟩,⟨bk45.1.2.1.2.2.2,(R (R (zp false [23,39,54] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.2.2,bk45.1.2.1.2.2.2⟩,(zu 61 1 [60,63,57] (by decide))⟩,⟨⟨(R Z774 u80 80),(R (R (zp true [13,14,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1782,(R (zp false [57,63] [46] 0 1 (by decide)) u64 64),Z1782,Z1782⟩,bk113.1.2.2.1.2.1,(zb 14 0 (by decide))⟩,⟨⟨(R u22 Z1100 22),(R (R (R (zp true [13,28,61] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1979,(zp false [6,20,29] [] 0 0 (by decide)),Z1979,Z1979⟩,(zu 53 1 [52,55,37] (by decide)),(zb 47 0 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 55 4 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z1169 u24 24),(R (R (zp true [13,37,41] [] 0 0 (by decide)) u14 14) u78 78),(R Z1169 u24 24),(R Z1169 u24 24)⟩,⟨Z2017,(R (R (zp false [9,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2017,Z2017⟩,(zu 54 1 [55,52,62] (by decide))⟩,⟨⟨bk65.2.2.1.1.1,(R (R (R (zp true [13,59] [16] 1 0 (by decide)) u14 14) u78 78) u124 124),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R u92 Z1393 92),(zp true [19,25,26] [] 0 0 (by decide)),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2201,(R (R (zp false [20,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2201,Z2201⟩,(zu 57 1 [61,49,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [47,55] [32] 0 1 (by decide)) u112 112),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨Z1591,(zp true [31,35,55] [] 0 0 (by decide)),Z1591,Z1591⟩,⟨Z2329,(R (zp false [24,51,63] [] 0 0 (by decide)) u64 64),Z2329,Z2329⟩,(zl 61 1 [63,57,53,45,29] (by decide))⟩,⟨⟨(R Z930 u86 86),(R (R (zp true [13,22,25] [] 0 0 (by decide)) u14 14) u78 78),(R Z930 u86 86),(R Z930 u86 86)⟩,⟨Z1861,(R (zp false [3,29,63] [] 0 0 (by decide)) u64 64),Z1861,Z1861⟩,bk113.2.1.1.2.2.2,(zb 26 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 61 2 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨(R Z1199 u88 88),(R (R (zp true [13,41,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2048,(R (R (zp false [17,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2048,Z2048⟩,(zl 54 1 [55,52,50,62,22] (by decide))⟩,⟨⟨Z315,(zp true [19,31] [16] 1 0 (by decide)),Z315,Z315⟩,⟨Z1468,(R (zp true [19,35,47] [] 0 0 (by decide)) u112 112),Z1468,Z1468⟩,⟨bk107.1.2.2.2.2.2,(R (zp false [20,51,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,bk107.2.2.2.2.2.2⟩,⟨⟨Z512,(R (R (zp true [7,13,41] [] 0 0 (by decide)) u14 14) u78 78),Z512,Z512⟩,⟨Z1625,(R (R (zp false [5,23] [40] 1 0 (by decide)) u24 24) u88 88),Z1625,Z1625⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [30,51,57] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,(zl 62 1 [63,60,54,46,30] (by decide))⟩,⟨⟨Z986,(R (R (zp true [13,25,35] [] 0 0 (by decide)) u14 14) u78 78),Z986,Z986⟩,⟨Z1886,(zp false [5,20,53] [] 0 0 (by decide)),Z1886,Z1886⟩,(zu 51 1 [49,35,19] (by decide)),(zb 33 1 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(R (zp true [7,59] [32] 0 1 (by decide)) u124 124),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1315,(zp true [14,19,55] [] 0 0 (by decide)),Z1315,Z1315⟩,⟨Z2064,(zp false [17,29,53] [] 0 0 (by decide)),Z2064,Z2064⟩,(zu 55 1 [54,53,39] (by decide))⟩,⟨⟨Z343,(zp true [26,41] [32] 0 1 (by decide)),Z343,Z343⟩,⟨(R u22 Z1524 22),(R (zp true [25,26,47] [] 0 0 (by decide)) u112 112),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk43.2.1.2.2.2.1,(R (R (zp false [23,29,57] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.2.2.1,bk43.2.1.2.2.2.1⟩,bk45.2.2.1.2.2.1⟩,⟨⟨(R (R u76 Z613 76) u80 80),(R (zp true [7,37,47] [] 0 0 (by decide)) u112 112),(R (R u76 Z613 76) u80 80),(R (R u76 Z613 76) u80 80)⟩,⟨Z1756,(R (R (zp false [23,51] [46] 0 1 (by decide)) u24 24) u88 88),Z1756,Z1756⟩,bk113.1.2.1.1.2.2,(m.conC 10 (by decide))⟩,⟨⟨Z1031,(R (R (zp true [13,26,55] [] 0 0 (by decide)) u14 14) u78 78),Z1031,Z1031⟩,⟨Z1959,(zp false [5,29,53] [] 0 0 (by decide)),Z1959,Z1959⟩,bk113.2.2.1.2.2.1,(zb 41 1 (by decide))⟩⟩,⟨⟨⟨(R u76 Z182 76),(R (R (zp true [13,31] [32] 0 0 (by decide)) u14 14) u78 78),(R u76 Z182 76),(R u76 Z182 76)⟩,⟨(R u92 Z1347 92),(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R Z2096 u112 112),(R (R (zp false [18,23,53] [] 0 0 (by decide)) u24 24) u88 88),(R Z2096 u112 112),(R Z2096 u112 112)⟩,bk113.2.2.2.1.2.1⟩,⟨⟨(R u16 Z371 16),(zp true [35,62] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1575,(R (zp true [26,47,62] [] 0 0 (by decide)) u112 112),Z1575,Z1575⟩,⟨(R u45 Z2312 45),(R (R (zp false [23,51,57] [] 0 0 (by decide)) u24 24) u88 88),(R u45 Z2312 45),(R u45 Z2312 45)⟩,(zu 61 1 [60,53,29] (by decide))⟩,⟨⟨(R u16 Z786 16),(R (R (zp true [13,14,61] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨bk107.1.1.2.1.2.2,(R (R (zp false [3,17,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,bk113.1.2.2.2.1,(zb 14 5 (by decide))⟩,⟨⟨(R u22 Z1104 22),(R (R (zp true [13,31,38] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1984,(R (R (zp false [6,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1984,Z1984⟩,(zu 53 1 [55,61,37] (by decide)),(zb 47 4 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),(zb 51 1 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u22 Z1115 22),(R (R (zp true [13,31,61] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1989,(zp false [6,39,51] [] 0 0 (by decide)),Z1989,Z1989⟩,(R (zl 53 1 [52,55,61,37,21] (by decide)) u86 86)⟩,⟨⟨Z190,(R (R (zp true [13,37] [32] 0 1 (by decide)) u14 14) u78 78),Z190,Z190⟩,⟨Z1353,(R (zp true [14,35,59] [] 0 0 (by decide)) u124 124),Z1353,Z1353⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [18,29,30] [] 0 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,(zu 57 0 [56,59,41] (by decide))⟩,⟨⟨(R (R Z400 u80 80) u88 88),(zp true [37,55] [32] 0 1 (by decide)),(R (R Z400 u80 80) u88 88),(R (R Z400 u80 80) u88 88)⟩,⟨Z1580,(R (zp true [28,35,38] [] 0 0 (by decide)) u93 93),Z1580,Z1580⟩,⟨bk109.1.2.2.1.2,(R (R (R (zp false [23,54,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,(zu 61 1 [63,53,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(R (R (R (zp true [13,19,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨bk107.1.2.1.1.1,(R (R (zp false [3,23,29] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.1.1,bk107.1.2.1.1.1⟩,bk49.2.1.2.1.2.1,(zb 18 0 (by decide))⟩⟩,⟨⟨⟨Z35,(zb 59 1 (by decide)),Z35,Z35⟩,⟨Z1187,(R (R (zp true [13,37,62] [] 0 0 (by decide)) u14 14) u78 78),Z1187,Z1187⟩,⟨Z2026,(R (zp false [9,29,63] [] 0 0 (by decide)) u64 64),Z2026,Z2026⟩,(zu 54 1 [55,62,38] (by decide))⟩,⟨⟨(R Z269 u14 14),(R (R (zp true [13,62] [32] 0 1 (by decide)) u14 14) u78 78),(R Z269 u14 14),(R Z269 u14 14)⟩,⟨Z1412,(R (zp true [19,25,59] [] 0 0 (by decide)) u124 124),Z1412,Z1412⟩,⟨Z2206,(R (R (R (zp false [20,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2206,Z2206⟩,(R (zl 57 1 [56,59,61,49,25] (by decide)) u124 124)⟩,⟨⟨(R Z483 u12 12),(R (zp true [59,61] [32] 0 1 (by decide)) u124 124),(R Z483 u12 12),(R Z483 u12 12)⟩,⟨Z1607,(R (zp true [31,41,47] [] 0 0 (by decide)) u112 112),Z1607,Z1607⟩,⟨bk45.2.1.2.2.2.1,(zp false [29,33,51] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,(R (zl 62 0 [63,58,54,46,30] (by decide)) u64 64)⟩,⟨⟨Z936,(R (R (zp true [13,22,37] [] 0 0 (by decide)) u14 14) u78 78),Z936,Z936⟩,⟨Z1867,(zp false [5,17,20] [] 0 0 (by decide)),Z1867,Z1867⟩,(zu 51 0 [55,59,35] (by decide)),(zb 28 2 (by decide))⟩⟩,⟨⟨⟨Z87,(zb 62 1 (by decide)),Z87,Z87⟩,⟨Z1284,(R (R (R (zp true [13,55,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1284,Z1284⟩,⟨Z2053,(R (R (zp false [17,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2053,Z2053⟩,(m.sepC 55 (by decide))⟩,⟨⟨Z328,(zp true [22,37] [32] 0 1 (by decide)),Z328,Z328⟩,⟨Z1484,(R (R (zp true [22,28,47] [] 0 0 (by decide)) u93 93) u112 112),Z1484,Z1484⟩,⟨bk107.1.2.2.1.2.2,(R (R (zp false [23,24,51] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,(R (R (zl 59 0 [58,57,63,51,27] (by decide)) u28 28) u64 64)⟩,⟨⟨(R u107 (R u76 Z548 76) 107),(R (R (zp true [7,13,62] [] 0 0 (by decide)) u14 14) u78 78),(R u107 (R u76 Z548 76) 107),(R u107 (R u76 Z548 76) 107)⟩,⟨(R u92 Z1664 92),(R (R (zp false [17,23] [46] 0 1 (by decide)) u24 24) u88 88),(R u92 Z1664 92),(R u92 Z1664 92)⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [33,51,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,(zu 63 1 [62,55,31] (by decide))⟩,⟨⟨Z999,(R (R (zp true [13,25,55] [] 0 0 (by decide)) u14 14) u78 78),Z999,Z999⟩,⟨bk45.1.1.2.2.1,(R (R (zp false [5,23,39] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,(R (zl 51 1 [50,55,59,35,19] (by decide)) u124 124),(zb 35 2 (by decide))⟩⟩,⟨⟨⟨(R Z165 u12 12),(R (R (zp true [13,19] [32] 0 1 (by decide)) u14 14) u78 78),(R Z165 u12 12),(R Z165 u12 12)⟩,⟨Z1326,(zp true [14,22,31] [] 0 0 (by decide)),Z1326,Z1326⟩,⟨Z2069,(zp false [17,39,53] [] 0 0 (by decide)),Z2069,Z2069⟩,(zu 55 1 [53,51,39] (by decide))⟩,⟨⟨Z352,(zp true [31,38] [16] 1 0 (by decide)),Z352,Z352⟩,⟨(R u22 Z1534 22),(R (zp true [25,35,59] [] 0 0 (by decide)) u124 124),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u107 (R u76 Z2277 76) 107),(R (R (R (zp false [23,30,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R u107 (R u76 Z2277 76) 107),(R u107 (R u76 Z2277 76) 107)⟩,bk109.2.2.2.2.2.1⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (zp true [13,14,25] [] 0 0 (by decide)) u14 14) u78 78),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1772,(R (R (R (zp false [23,63] [40] 1 0 (by decide)) u24 24) u64 64) u88 88),Z1772,Z1772⟩,bk49.1.2.2.1.1,(zb 5 1 (by decide))⟩,⟨⟨Z1068,(R (R (R (zp true [13,28,35] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1068,Z1068⟩,⟨Z1967,(R (zp false [5,51,63] [] 0 0 (by decide)) u64 64),Z1967,Z1967⟩,(zu 53 0 [52,55,37] (by decide)),(zb 42 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(m.conC 3 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1161,(R (R (zp true [13,35,41] [] 0 0 (by decide)) u14 14) u78 78),Z1161,Z1161⟩,⟨Z1993,(zp false [9,17,57] [] 0 0 (by decide)),Z1993,Z1993⟩,(zu 54 0 [55,62,38] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (zp true [13,41] [32] 0 1 (by decide)) u14 14) u78 78),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨(R Z1381 u28 28),(R (zp true [14,55,59] [] 0 0 (by decide)) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(zp false [18,30,57] [] 0 0 (by decide)),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,(zu 57 0 [59,49,25] (by decide))⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R (zp true [38,47] [32] 0 1 (by decide)) u112 112),(R (R Z404 u80 80) u88 88),(R (R Z404 u80 80) u88 88)⟩,⟨Z1584,(R (zp true [28,38,55] [] 0 0 (by decide)) u93 93),Z1584,Z1584⟩,⟨bk109.1.2.1.2.2.2,(zp false [24,29,53] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,(zu 61 1 [57,45,29] (by decide))⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [13,19,38] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1843,(R (R (zp false [3,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z1843,Z1843⟩,bk113.2.1.2.1.2.2,(zb 20 4 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 59 4 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨Z1191,(R (R (R (zp true [13,38,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1191,Z1191⟩,⟨Z2035,(R (R (zp false [17,18,23] [] 0 0 (by decide)) u24 24) u88 88),Z2035,Z2035⟩,(zu 54 1 [52,62,22] (by decide))⟩,⟨⟨(R Z295 u78 78),(zp true [14,55] [16] 1 0 (by decide)),(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u92 (R u76 Z1445 76) 92),(R (zp true [19,28,62] [] 0 0 (by decide)) u93 93),(R u92 (R u76 Z1445 76) 92),(R u92 (R u76 Z1445 76) 92)⟩,⟨bk43.1.2.2.2.1.1,(zp false [20,29,53] [] 0 0 (by decide)),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,(R (zl 57 1 [59,61,49,41,25] (by decide)) u124 124)⟩,⟨⟨(R u76 Z489 76),(R (R (zp true [7,13,25] [] 0 0 (by decide)) u14 14) u78 78),(R u76 Z489 76),(R u76 Z489 76)⟩,⟨Z1617,(zp true [35,37,55] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk109.2.1.2.1.2,(zp false [29,39,54] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,(zu 62 1 [63,58,54] (by decide))⟩,⟨⟨Z960,(R (R (zp true [13,22,55] [] 0 0 (by decide)) u14 14) u78 78),Z960,Z960⟩,⟨Z1877,(zp false [5,17,53] [] 0 0 (by decide)),Z1877,Z1877⟩,(zl 51 0 [50,49,55,59,19] (by decide)),(zb 31 1 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.1.1.2.2,(zb 62 5 (by decide)),bk1.2.1.1.1.2.2,bk1.2.1.1.1.2.2⟩,⟨Z1304,(R (R (R (zp true [13,59,62] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1304,Z1304⟩,⟨Z2057,(R (R (R (zp false [17,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2057,Z2057⟩,(zu 55 0 [53,51,39] (by decide))⟩,⟨⟨Z332,(zp true [25,41] [32] 0 1 (by decide)),Z332,Z332⟩,⟨Z1490,(zp true [22,31,41] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨bk107.1.2.1.2.2.2,(R (R (R (zp false [23,24,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,(R (R (zl 59 0 [57,63,51,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨bk107.1.1.1.2.2.1,(zp true [7,25,61] [] 0 0 (by decide)),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp false [20,23] [46] 0 1 (by decide)) u24 24) u88 88),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.1.1.2.1.2.2,(R (zp false [39,53,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,(R (R (zl 63 1 [62,61,59,47,31] (by decide)) u112 112) u124 124)⟩,⟨⟨(R u92 Z1017 92),(R (R (R (zp true [13,26,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u92 Z1017 92),(R u92 Z1017 92)⟩,⟨bk109.1.1.2.2.2.1,(R (R (zp false [5,23,57] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,bk49.2.2.1.2.1,(zb 37 1 (by decide))⟩⟩,⟨⟨⟨Z173,(R (R (zp true [13,25] [32] 0 1 (by decide)) u14 14) u78 78),Z173,Z173⟩,⟨(R u92 Z1335 92),(zp true [14,25,55] [] 0 0 (by decide)),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2081,(R (R (zp false [18,20,23] [] 0 0 (by decide)) u24 24) u88 88),Z2081,Z2081⟩,(R (zl 55 1 [54,53,51,39,23] (by decide)) u88 88)⟩,⟨⟨Z357,(zp true [35,37] [32] 0 1 (by decide)),Z357,Z357⟩,⟨(R (R Z1567 u86 86) u93 93),(R (R (zp true [26,28,47] [] 0 0 (by decide)) u93 93) u112 112),(R (R Z1567 u86 86) u93 93),(R (R Z1567 u86 86) u93 93)⟩,⟨bk45.1.2.2.1.2.2,(R (R (R (zp false [23,33,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,(R (zl 61 0 [60,63,57,53,45] (by decide)) u64 64)⟩,⟨⟨Z764,(R (R (zp true [13,14,35] [] 0 0 (by decide)) u14 14) u78 78),Z764,Z764⟩,⟨Z1779,(R (zp false [29,63] [40] 0 0 (by decide)) u64 64),Z1779,Z1779⟩,bk49.1.2.2.2.2.2,(zb 9 2 (by decide))⟩,⟨⟨(R Z1091 u86 86),(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u14 14) u78 78) u93 93) u112 112),(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1973,(R (R (zp false [6,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1973,Z1973⟩,(R u22 (zu 53 0 [55,37,21] (by decide)) 22),(zb 44 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 55 2 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1165,(R (R (zp true [13,35,61] [] 0 0 (by decide)) u14 14) u78 78),Z1165,Z1165⟩,⟨Z2006,(R (R (zp false [9,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z2006,Z2006⟩,(zl 54 0 [55,52,50,62,22] (by decide))⟩,⟨⟨bk65.2.2.1.2.2.2,(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u14 14) u78 78) u112 112),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R u92 Z1387 92),(zp true [19,22,38] [] 0 0 (by decide)),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2177,(R (R (zp false [20,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2177,Z2177⟩,(zu 57 1 [56,61,41] (by decide))⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [41,59] [32] 0 1 (by decide)) u124 124),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1588,(zp true [31,35,38] [] 0 0 (by decide)),Z1588,Z1588⟩,⟨bk109.1.2.1.1.2,(zp false [24,30,51] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,(zl 61 1 [60,63,57,45,29] (by decide))⟩,⟨⟨Z907,(R (R (R (zp true [13,19,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z907,Z907⟩,⟨Z1856,(zp false [3,29,33] [] 0 0 (by decide)),Z1856,Z1856⟩,bk113.2.1.1.2.2.1,(zb 25 1 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 61 0 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨(R Z1196 u88 88),(R (R (zp true [13,41,55] [] 0 0 (by decide)) u14 14) u78 78),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2044,(zp false [17,20,39] [] 0 0 (by decide)),Z2044,Z2044⟩,(zu 54 1 [50,38,22] (by decide))⟩,⟨⟨(R (R Z299 u78 78) u86 86),(zp true [14,61] [32] 0 1 (by decide)),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u92 (R u76 Z1453 76) 92),(zp true [19,31,55] [] 0 0 (by decide)),(R u92 (R u76 Z1453 76) 92),(R u92 (R u76 Z1453 76) 92)⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [20,33,63] [] 0 0 (by decide)) u64 64),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,bk43.2.2.2.2.2.1⟩,⟨⟨(R u76 Z501 76),(R (R (zp true [7,13,35] [] 0 0 (by decide)) u14 14) u78 78),(R u76 Z501 76),(R u76 Z501 76)⟩,⟨(R Z1621 u93 93),(R (zp true [38,41,47] [] 0 0 (by decide)) u112 112),(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(R (zp false [29,54,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,(zu 62 1 [58,54,30] (by decide))⟩,⟨⟨Z983,(R (R (zp true [13,25,26] [] 0 0 (by decide)) u14 14) u78 78),Z983,Z983⟩,⟨Z1883,(zp false [5,20,29] [] 0 0 (by decide)),Z1883,Z1883⟩,(zu 51 1 [50,35,19] (by decide)),(zb 31 5 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zp true [7,31] [32] 0 1 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1312,(zp true [14,19,26] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2061,(zp false [17,29,30] [] 0 0 (by decide)),Z2061,Z2061⟩,(R (R (zl 55 0 [53,51,63,39,23] (by decide)) u24 24) u64 64)⟩,⟨⟨Z336,(zp true [26,35] [16] 1 0 (by decide)),Z336,Z336⟩,⟨Z1520,(R (zp true [22,47,55] [] 0 0 (by decide)) u112 112),Z1520,Z1520⟩,⟨bk43.2.1.2.1.2.2,(R (R (zp false [23,29,51] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.2.2,bk43.2.1.2.1.2.2⟩,bk45.2.2.2.2.2.2⟩,⟨⟨(R u92 (R u76 Z605 76) 92),(zp true [7,35,37] [] 0 0 (by decide)),(R u92 (R u76 Z605 76) 92),(R u92 (R u76 Z605 76) 92)⟩,⟨Z1749,(R (R (zp false [23,30] [46] 0 1 (by decide)) u24 24) u88 88),Z1749,Z1749⟩,⟨bk113.1.2.1.1.1,(R (zp false [51,57,63] [] 0 0 (by decide)) u64 64),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,(zb 0 0 (by decide))⟩,⟨⟨Z1025,(R (R (zp true [13,26,38] [] 0 0 (by decide)) u14 14) u78 78),Z1025,Z1025⟩,⟨Z1944,(zp false [5,29,33] [] 0 0 (by decide)),Z1944,Z1944⟩,bk113.2.2.1.1.1,(zb 38 4 (by decide))⟩⟩,⟨⟨⟨(R u76 Z178 76),(R (R (R (zp true [13,28] [32] 0 1 (by decide)) u14 14) u78 78) u93 93),(R u76 Z178 76),(R u76 Z178 76)⟩,⟨(R u92 Z1344 92),(zp true [14,26,62] [] 0 0 (by decide)),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨Z2088,(R (R (zp false [18,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2088,Z2088⟩,bk49.2.2.2.1.1⟩,⟨⟨(R u16 Z364 16),(zp true [35,55] [32] 0 1 (by decide)),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1572,(R (zp true [26,31,47] [] 0 0 (by decide)) u112 112),Z1572,Z1572⟩,⟨bk45.1.2.1.2.2.1,(R (R (R (zp false [23,39,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,(zu 61 1 [60,63,53] (by decide))⟩,⟨⟨(R Z775 u80 80),(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1784,(R (R (zp false [3,5,23] [] 0 0 (by decide)) u24 24) u88 88),Z1784,Z1784⟩,bk113.1.2.1.2.2.2,(zb 14 1 (by decide))⟩,⟨⟨(R u22 Z1101 22),(R (R (R (zp true [13,28,62] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1981,(R (R (zp false [6,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1981,Z1981⟩,(zu 53 1 [52,61,37] (by decide)),(zb 47 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.2,(zb 57 3 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z1170 u24 24),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R Z1170 u24 24),(R Z1170 u24 24)⟩,⟨Z2018,(R (R (R (zp false [9,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z2018,Z2018⟩,(zu 54 1 [55,52,22] (by decide))⟩,⟨⟨Z244,(R (R (R (zp true [13,59] [32] 0 1 (by decide)) u14 14) u78 78) u124 124),Z244,Z244⟩,⟨(R u92 Z1394 92),(zp true [19,25,31] [] 0 0 (by decide)),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2202,(R (R (zp false [20,23,51] [] 0 0 (by decide)) u24 24) u88 88),Z2202,Z2202⟩,(zu 57 1 [61,49,25] (by decide))⟩,⟨⟨Z455,(R (R (zp true [47,59] [32] 0 1 (by decide)) u112 112) u124 124),Z455,Z455⟩,⟨Z1592,(zp true [31,38,41] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk45.2.2.1.1.2.1,(zp false [29,30,39] [] 0 0 (by decide)),bk45.2.2.1.1.2.1,bk45.2.2.1.1.2.1⟩,(m.sepC 62 (by decide))⟩,⟨⟨(R Z931 u86 86),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u14 14) u78 78),(R Z931 u86 86),(R Z931 u86 86)⟩,⟨Z1862,(zp false [3,33,53] [] 0 0 (by decide)),Z1862,Z1862⟩,bk113.2.1.1.1.2.1,(zb 26 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 61 4 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1254,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1254,Z1254⟩,⟨Z2049,(R (R (zp false [17,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2049,Z2049⟩,(zl 54 1 [55,52,50,38,22] (by decide))⟩,⟨⟨Z320,(zp true [19,35] [32] 0 1 (by decide)),Z320,Z320⟩,⟨Z1471,(zp true [22,25,31] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk107.1.2.2.2.1.2,(R (zp false [20,53,63] [] 0 0 (by decide)) u64 64),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,bk107.2.2.2.2.2.1⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨(R u16 Z1628 16),(R (R (zp false [5,23] [46] 0 1 (by decide)) u24 24) u88 88),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (zp false [30,51,63] [] 0 0 (by decide)) u64 64),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,(zl 62 1 [63,58,54,46,30] (by decide))⟩,⟨⟨Z988,(R (R (zp true [13,25,37] [] 0 0 (by decide)) u14 14) u78 78),Z988,Z988⟩,⟨Z1887,(R (R (zp false [5,23,24] [] 0 0 (by decide)) u24 24) u88 88),Z1887,Z1887⟩,(zu 51 1 [55,35,19] (by decide)),(zb 33 3 (by decide))⟩⟩,⟨⟨⟨Z139,(zp true [7,61] [32] 0 1 (by decide)),Z139,Z139⟩,⟨Z1316,(R (zp true [14,19,59] [] 0 0 (by decide)) u124 124),Z1316,Z1316⟩,⟨Z2065,(zp false [17,29,57] [] 0 0 (by decide)),Z2065,Z2065⟩,(zu 55 1 [54,51,63] (by decide))⟩,⟨⟨Z344,(R (zp true [28,35] [32] 0 1 (by decide)) u93 93),Z344,Z344⟩,⟨Z1526,(zp true [25,26,55] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk43.2.1.2.2.2.2,(R (R (R (zp false [23,29,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk43.2.1.2.2.2.2,bk43.2.1.2.2.2.2⟩,bk109.2.2.2.1.2.2⟩,⟨⟨Z618,(zp true [7,37,55] [] 0 0 (by decide)),Z618,Z618⟩,⟨Z1768,(R (R (zp false [23,53] [40] 1 0 (by decide)) u24 24) u88 88),Z1768,Z1768⟩,bk113.1.2.1.1.2.1,(zb 3 0 (by decide))⟩,⟨⟨(R u92 Z1035 92),(R (R (R (zp true [13,26,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R u92 Z1035 92),(R u92 Z1035 92)⟩,⟨Z1962,(R (zp false [5,29,63] [] 0 0 (by decide)) u64 64),Z1962,Z1962⟩,bk113.2.1.2.2.2.2,(zb 41 2 (by decide))⟩⟩,⟨⟨⟨(R u76 Z184 76),(R (R (zp true [13,31] [32] 0 1 (by decide)) u14 14) u78 78),(R u76 Z184 76),(R u76 Z184 76)⟩,⟨(R u92 Z1348 92),(zp true [14,31,35] [] 0 0 (by decide)),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R Z2097 u112 112),(R (R (R (zp false [18,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),(R Z2097 u112 112),(R Z2097 u112 112)⟩,bk113.2.2.2.2.1.2⟩,⟨⟨Z380,(zp true [37,38] [32] 0 1 (by decide)),Z380,Z380⟩,⟨Z1576,(R (zp true [28,31,35] [] 0 0 (by decide)) u93 93),Z1576,Z1576⟩,⟨bk109.1.2.2.2.2.2,(R (R (R (zp false [23,51,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,(zu 61 1 [63,57,53] (by decide))⟩,⟨⟨(R u16 Z787 16),(R (R (zp true [13,14,62] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z787 16),(R u16 Z787 16)⟩,⟨bk107.1.1.2.2.1.2,(R (R (zp false [3,18,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,bk113.1.2.2.1.2.2,(zb 15 2 (by decide))⟩,⟨⟨(R u22 Z1105 22),(R (R (zp true [13,31,41] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1985,(R (R (R (zp false [6,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z1985,Z1985⟩,(zu 53 1 [49,61,37] (by decide)),(m.conC 10 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 51 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1148,(R (R (zp true [13,31,62] [] 0 0 (by decide)) u14 14) u78 78),Z1148,Z1148⟩,⟨Z1990,(R (R (zp false [9,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1990,Z1990⟩,(R (zl 53 1 [52,49,61,37,21] (by decide)) u86 86)⟩,⟨⟨bk1.2.2.1.2.1.2,(R (R (zp true [13,38] [16] 1 0 (by decide)) u14 14) u78 78),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1358,(R (zp true [14,41,59] [] 0 0 (by decide)) u124 124),Z1358,Z1358⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(zp false [18,29,39] [] 0 0 (by decide)),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,(zu 57 0 [59,61,41] (by decide))⟩,⟨⟨(R Z401 u80 80),(R (zp true [37,59] [32] 0 1 (by decide)) u124 124),(R Z401 u80 80),(R Z401 u80 80)⟩,⟨Z1581,(R (R (zp true [28,35,47] [] 0 0 (by decide)) u93 93) u112 112),Z1581,Z1581⟩,⟨bk109.2.1.1.2.1,(R (R (R (zp false [23,57,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,(zu 61 1 [63,45,29] (by decide))⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [13,19,31] [] 0 0 (by decide)) u14 14) u78 78),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1833,(R (R (zp false [3,23,33] [] 0 0 (by decide)) u24 24) u88 88),Z1833,Z1833⟩,bk49.2.1.1.2.2.2,(zb 18 1 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 59 2 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1188,(R (R (zp true [13,38,41] [] 0 0 (by decide)) u14 14) u78 78),Z1188,Z1188⟩,⟨Z2028,(zp false [9,30,51] [] 0 0 (by decide)),Z2028,Z2028⟩,(zu 54 1 [55,62,22] (by decide))⟩,⟨⟨Z277,(zp true [14,31] [32] 0 1 (by decide)),Z277,Z277⟩,⟨(R u92 Z1440 92),(R (zp true [19,26,28] [] 0 0 (by decide)) u93 93),(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨bk43.1.2.2.2.2.1,(zp false [20,24,29] [] 0 0 (by decide)),bk43.1.2.2.2.2.1,bk43.1.2.2.2.2.1⟩,(R (zl 57 1 [56,59,61,41,25] (by decide)) u124 124)⟩,⟨⟨(R Z484 u14 14),(R (R (zp true [7,13,14] [] 0 0 (by decide)) u14 14) u78 78),(R Z484 u14 14),(R Z484 u14 14)⟩,⟨Z1608,(R (zp true [31,47,55] [] 0 0 (by decide)) u112 112),Z1608,Z1608⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [29,33,63] [] 0 0 (by decide)) u64 64),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,(zu 62 1 [63,60,58] (by decide))⟩,⟨⟨Z941,(R (R (zp true [13,22,38] [] 0 0 (by decide)) u14 14) u78 78),Z941,Z941⟩,⟨Z1869,(R (R (zp false [5,17,23] [] 0 0 (by decide)) u24 24) u88 88),Z1869,Z1869⟩,(zu 51 0 [55,59,19] (by decide)),(zb 28 4 (by decide))⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 62 2 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1296,(R (R (zp true [13,55,61] [] 0 0 (by decide)) u14 14) u78 78),Z1296,Z1296⟩,⟨Z2054,(R (R (zp false [17,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2054,Z2054⟩,(zu 55 0 [54,53,51] (by decide))⟩,⟨⟨Z329,(zp true [22,41] [32] 0 1 (by decide)),Z329,Z329⟩,⟨Z1487,(R (zp true [22,28,55] [] 0 0 (by decide)) u93 93),Z1487,Z1487⟩,⟨bk107.1.2.2.1.1,(R (R (zp false [23,24,53] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,(R (R (zl 59 0 [58,57,63,43,27] (by decide)) u28 28) u64 64)⟩,⟨⟨bk107.1.1.2.1.1,(zp true [7,14,19] [] 0 0 (by decide)),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R Z1675 u80 80) u88 88),(R (R (zp false [18,23] [46] 0 1 (by decide)) u24 24) u88 88),(R (R Z1675 u80 80) u88 88),(R (R Z1675 u80 80) u88 88)⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [33,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,(zu 63 1 [61,55,31] (by decide))⟩,⟨⟨Z1005,(R (R (R (zp true [13,25,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z1005,Z1005⟩,⟨bk109.1.1.2.1.1,(R (R (zp false [5,23,51] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,(R (zl 51 1 [49,55,59,35,19] (by decide)) u124 124),(zb 35 3 (by decide))⟩⟩,⟨⟨⟨(R Z166 u12 12),(R (R (zp true [13,22] [16] 1 0 (by decide)) u14 14) u78 78),(R Z166 u12 12),(R Z166 u12 12)⟩,⟨Z1327,(zp true [14,22,62] [] 0 0 (by decide)),Z1327,Z1327⟩,⟨Z2076,(R (zp false [17,39,63] [] 0 0 (by decide)) u64 64),Z2076,Z2076⟩,(zu 55 1 [53,63,39] (by decide))⟩,⟨⟨Z353,(zp true [31,55] [16] 1 0 (by decide)),Z353,Z353⟩,⟨(R u22 Z1537 22),(zp true [25,37,61] [] 0 0 (by decide)),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk45.1.2.2.2.2.1,(R (R (zp false [23,33,39] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.2.2.1,bk45.1.2.2.2.2.1⟩,(R (zl 60 1 [61,62,56,52,28] (by decide)) u93 93)⟩,⟨⟨Z724,(R (R (zp true [13,14,26] [] 0 0 (by decide)) u14 14) u78 78),Z724,Z724⟩,⟨Z1774,(R (R (R (zp false [23,63] [46] 0 1 (by decide)) u24 24) u64 64) u88 88),Z1774,Z1774⟩,bk49.1.2.1.2.2.1,(zb 6 4 (by decide))⟩,⟨⟨Z1084,(R (R (R (zp true [13,28,37] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z1084,Z1084⟩,⟨Z1969,(zp false [5,53,57] [] 0 0 (by decide)),Z1969,Z1969⟩,(zu 53 0 [55,49,37] (by decide)),(zb 42 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 54 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1162,(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),Z1162,Z1162⟩,⟨Z1994,(R (zp false [9,17,63] [] 0 0 (by decide)) u64 64),Z1994,Z1994⟩,(zu 54 0 [55,62,22] (by decide))⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (R (zp true [13,47] [16] 0 0 (by decide)) u14 14) u78 78) u112 112),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨(R Z1382 u28 28),(R (zp true [14,59,61] [] 0 0 (by decide)) u124 124),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2155,(R (zp false [18,30,63] [] 0 0 (by decide)) u64 64),Z2155,Z2155⟩,(zu 57 0 [59,41,25] (by decide))⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (zp true [41,47] [32] 0 1 (by decide)) u112 112),(R (R Z405 u80 80) u88 88),(R (R Z405 u80 80) u88 88)⟩,⟨Z1585,(R (R (zp true [28,47,55] [] 0 0 (by decide)) u93 93) u112 112),Z1585,Z1585⟩,⟨bk109.1.2.2.1.1,(zp false [24,29,54] [] 0 0 (by decide)),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,(zu 61 1 [53,45,29] (by decide))⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(R (R (zp true [13,19,41] [] 0 0 (by decide)) u14 14) u78 78),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1849,(R (R (R (zp false [3,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),Z1849,Z1849⟩,bk113.2.1.2.2.1,(zb 22 0 (by decide))⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 59 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨Z1193,(R (R (zp true [13,38,61] [] 0 0 (by decide)) u14 14) u78 78),Z1193,Z1193⟩,⟨Z2038,(zp false [17,18,30] [] 0 0 (by decide)),Z2038,Z2038⟩,(zu 54 1 [52,38,22] (by decide))⟩,⟨⟨(R Z296 u86 86),(zp true [14,55] [32] 0 1 (by decide)),(R Z296 u86 86),(R Z296 u86 86)⟩,⟨(R u92 (R u76 Z1447 76) 92),(zp true [19,31,35] [] 0 0 (by decide)),(R u92 (R u76 Z1447 76) 92),(R u92 (R u76 Z1447 76) 92)⟩,⟨bk43.1.2.2.1.2.1,(zp false [20,29,57] [] 0 0 (by decide)),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,(m.sepC 58 (by decide))⟩,⟨⟨Z495,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u14 14) u78 78),Z495,Z495⟩,⟨Z1618,(R (zp true [35,41,47] [] 0 0 (by decide)) u112 112),Z1618,Z1618⟩,⟨(R (R Z2381 u78 78) u112 112),(R (zp false [29,39,63] [] 0 0 (by decide)) u64 64),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,(zu 62 1 [63,58,30] (by decide))⟩,⟨⟨Z967,(R (R (R (zp true [13,22,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),Z967,Z967⟩,⟨Z1878,(R (zp false [5,17,63] [] 0 0 (by decide)) u64 64),Z1878,Z1878⟩,(zl 51 0 [50,49,55,35,19] (by decide)),(zb 31 2 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(R (R (zp true [7,13] [16] 1 0 (by decide)) u14 14) u78 78),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨(R Z1305 u93 93),(R (R (zp true [13,61,62] [] 0 0 (by decide)) u14 14) u78 78),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨Z2058,(zp false [17,24,29] [] 0 0 (by decide)),Z2058,Z2058⟩,(R (zl 55 0 [54,53,51,63,39] (by decide)) u64 64)⟩,⟨⟨Z333,(zp true [25,55] [32] 0 1 (by decide)),Z333,Z333⟩,⟨Z1491,(R (zp true [22,31,47] [] 0 0 (by decide)) u112 112),Z1491,Z1491⟩,⟨bk107.1.2.1.2.2.1,(R (R (zp false [23,29,30] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,(m.sepC 60 (by decide))⟩,⟨⟨bk107.1.1.1.2.2.2,(zp true [7,31,35] [] 0 0 (by decide)),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp false [23,29] [40] 0 0 (by decide)) u24 24) u88 88),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.1.1.2.2.1,(R (zp false [39,54,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,(R (zl 63 1 [62,61,55,47,31] (by decide)) u112 112)⟩,⟨⟨Z1018,(R (R (zp true [13,26,31] [] 0 0 (by decide)) u14 14) u78 78),Z1018,Z1018⟩,⟨bk109.1.2.1.1.1,(R (R (R (zp false [5,23,63] [] 0 0 (by decide)) u24 24) u64 64) u88 88),bk109.1.2.1.1.1,bk109.1.2.1.1.1⟩,bk113.2.2.1.2.1,(zb 38 0 (by decide))⟩⟩,⟨⟨⟨(R u76 Z175 76),(R (R (zp true [13,26] [16] 1 0 (by decide)) u14 14) u78 78),(R u76 Z175 76),(R u76 Z175 76)⟩,⟨(R u92 Z1337 92),(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2082,(zp false [18,20,29] [] 0 0 (by decide)),Z2082,Z2082⟩,(R (zl 55 1 [54,53,63,39,23] (by decide)) u88 88)⟩,⟨⟨(R u16 Z358 16),(zp true [35,38] [32] 0 1 (by decide)),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨(R (R Z1568 u78 78) u93 93),(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨bk45.1.2.2.1.1,(R (R (zp false [23,39,51] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.2.1.1,bk45.1.2.2.1.1⟩,(R (zl 61 0 [60,63,57,45,29] (by decide)) u64 64)⟩,⟨⟨(R Z772 u80 80),(R (R (zp true [13,14,37] [] 0 0 (by decide)) u14 14) u78 78),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1780,(R (zp false [29,63] [46] 0 1 (by decide)) u64 64),Z1780,Z1780⟩,bk49.1.2.2.2.2.1,(zb 9 3 (by decide))⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R (R (R (zp true [13,28,55] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1975,(zp false [6,18,29] [] 0 0 (by decide)),Z1975,Z1975⟩,(R u22 (zu 53 0 [61,37,21] (by decide)) 22),(zb 44 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 55 3 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1167,(R (R (zp true [13,35,62] [] 0 0 (by decide)) u14 14) u78 78),Z1167,Z1167⟩,⟨Z2009,(R (R (zp false [9,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z2009,Z2009⟩,(zl 54 0 [55,52,50,38,22] (by decide))⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [13,55] [16] 1 0 (by decide)) u14 14) u78 78),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R u92 Z1388 92),(R (zp true [19,22,47] [] 0 0 (by decide)) u112 112),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2178,(R (R (zp false [20,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2178,Z2178⟩,(zu 57 1 [56,61,25] (by decide))⟩,⟨⟨bk65.2.2.2.2.1.2,(zp true [41,61] [32] 0 1 (by decide)),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨Z1589,(zp true [31,35,41] [] 0 0 (by decide)),Z1589,Z1589⟩,⟨bk109.2.1.2.1.1,(zp false [24,30,54] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,(zl 61 1 [60,63,53,45,29] (by decide))⟩,⟨⟨Z923,(R (R (zp true [13,19,61] [] 0 0 (by decide)) u14 14) u78 78),Z923,Z923⟩,⟨Z1858,(zp false [3,29,39] [] 0 0 (by decide)),Z1858,Z1858⟩,bk113.2.1.1.2.1,(zb 25 2 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 61 1 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨(R Z1197 u88 88),(R (R (R (zp true [13,41,59] [] 0 0 (by decide)) u14 14) u78 78) u124 124),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2046,(zp false [17,20,53] [] 0 0 (by decide)),Z2046,Z2046⟩,(zu 54 1 [62,38,22] (by decide))⟩,⟨⟨Z300,(zp true [19,25] [16] 0 0 (by decide)),Z300,Z300⟩,⟨(R u92 (R u76 Z1456 76) 92),(zp true [19,31,62] [] 0 0 (by decide)),(R u92 (R u76 Z1456 76) 92),(R u92 (R u76 Z1456 76) 92)⟩,⟨(R u43 Z2225 43),(zp false [20,39,51] [] 0 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,bk107.2.2.2.1.1⟩,⟨⟨Z505,(R (R (zp true [7,13,37] [] 0 0 (by decide)) u14 14) u78 78),Z505,Z505⟩,⟨(R Z1622 u93 93),(R (zp true [38,47,55] [] 0 0 (by decide)) u112 112),(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(R (zp false [29,57,63] [] 0 0 (by decide)) u64 64),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,(zl 62 1 [63,60,58,54,46] (by decide))⟩,⟨⟨Z984,(R (R (R (zp true [13,25,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),Z984,Z984⟩,⟨Z1884,(zp false [5,20,33] [] 0 0 (by decide)),Z1884,Z1884⟩,(zu 51 1 [49,55,35] (by decide)),(m.conC 11 (by decide))⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zp true [7,37] [32] 0 1 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1313,(zp true [14,19,35] [] 0 0 (by decide)),Z1313,Z1313⟩,⟨Z2062,(zp false [17,29,39] [] 0 0 (by decide)),Z2062,Z2062⟩,(zu 55 1 [54,53,51] (by decide))⟩,⟨⟨Z340,(zp true [26,35] [32] 0 1 (by decide)),Z340,Z340⟩,⟨(R u22 Z1521 22),(R (zp true [25,26,28] [] 0 0 (by decide)) u93 93),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk43.2.1.2.1.2.1,(R (R (zp false [23,29,53] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,bk45.2.2.2.2.2.1⟩,⟨⟨(R u92 (R u76 Z607 76) 92),(R (zp true [7,35,47] [] 0 0 (by decide)) u112 112),(R u92 (R u76 Z607 76) 92),(R u92 (R u76 Z607 76) 92)⟩,⟨Z1754,(R (R (zp false [23,33] [40] 1 0 (by decide)) u24 24) u88 88),Z1754,Z1754⟩,⟨bk113.1.1.2.2.2.2,(R (zp false [53,57,63] [] 0 0 (by decide)) u64 64),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,(zb 0 4 (by decide))⟩,⟨⟨(R u92 Z1029 92),(R (R (zp true [13,26,41] [] 0 0 (by decide)) u14 14) u78 78),(R u92 Z1029 92),(R u92 Z1029 92)⟩,⟨Z1949,(zp false [5,29,39] [] 0 0 (by decide)),Z1949,Z1949⟩,bk113.2.2.2.1.1,(zb 38 5 (by decide))⟩⟩,⟨⟨⟨Z179,(R (R (zp true [13,31] [16] 0 0 (by decide)) u14 14) u78 78),Z179,Z179⟩,⟨(R u92 Z1345 92),(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨Z2091,(R (R (zp false [18,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z2091,Z2091⟩,bk113.2.2.2.1.2.2⟩,⟨⟨Z366,(R (zp true [35,59] [32] 0 1 (by decide)) u124 124),Z366,Z366⟩,⟨Z1573,(R (zp true [26,31,59] [] 0 0 (by decide)) u124 124),Z1573,Z1573⟩,⟨bk45.1.2.1.2.1,(R (R (zp false [23,51,53] [] 0 0 (by decide)) u24 24) u88 88),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,(zu 61 1 [60,57,53] (by decide))⟩,⟨⟨Z776,(R (R (zp true [13,14,55] [] 0 0 (by decide)) u14 14) u78 78),Z776,Z776⟩,⟨bk43.1.1.2.1.2.2,(R (zp false [3,5,63] [] 0 0 (by decide)) u64 64),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,bk113.1.2.1.2.2.1,(zb 14 2 (by decide))⟩,⟨⟨(R u22 Z1102 22),(R (R (zp true [13,31,35] [] 0 0 (by decide)) u14 14) u78 78),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1982,(R (R (zp false [6,23,39] [] 0 0 (by decide)) u24 24) u88 88),Z1982,Z1982⟩,(zu 53 1 [55,49,61] (by decide)),(zb 47 2 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.2,(zb 57 4 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R Z1172 u24 24),(R (R (zp true [13,37,55] [] 0 0 (by decide)) u14 14) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2020,(zp false [9,24,29] [] 0 0 (by decide)),Z2020,Z2020⟩,(zu 54 1 [55,50,62] (by decide))⟩,⟨⟨Z247,(R (R (zp true [13,61] [16] 1 0 (by decide)) u14 14) u78 78),Z247,Z247⟩,⟨(R u92 Z1395 92),(zp true [19,25,35] [] 0 0 (by decide)),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2203,(R (R (zp false [20,23,53] [] 0 0 (by decide)) u24 24) u88 88),Z2203,Z2203⟩,(zu 57 1 [61,41,25] (by decide))⟩,⟨⟨Z459,(R (zp true [47,61] [32] 0 1 (by decide)) u112 112),Z459,Z459⟩,⟨Z1604,(R (zp true [31,38,47] [] 0 0 (by decide)) u112 112),Z1604,Z1604⟩,⟨bk45.2.2.1.1.1,(zp false [29,30,57] [] 0 0 (by decide)),bk45.2.2.1.1.1,bk45.2.2.1.1.1⟩,(R (zl 62 0 [63,60,58,54,46] (by decide)) u64 64)⟩,⟨⟨(R Z932 u86 86),(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u14 14) u78 78) u93 93),(R Z932 u86 86),(R Z932 u86 86)⟩,⟨Z1863,(R (R (zp false [5,6,23] [] 0 0 (by decide)) u24 24) u88 88),Z1863,Z1863⟩,(zl 50 1 [51,54,58,34,18] (by decide)),(zb 26 4 (by decide))⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 61 5 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1255,(R (R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u14 14) u78 78) u112 112) u124 124),Z1255,Z1255⟩,⟨Z2050,(R (R (zp false [17,23,30] [] 0 0 (by decide)) u24 24) u88 88),Z2050,Z2050⟩,(zl 54 1 [55,52,62,38,22] (by decide))⟩,⟨⟨Z323,(zp true [19,37] [32] 0 1 (by decide)),Z323,Z323⟩,⟨Z1472,(R (zp true [22,26,28] [] 0 0 (by decide)) u93 93),Z1472,Z1472⟩,⟨bk107.2.1.1.1.1,(R (zp false [20,57,63] [] 0 0 (by decide)) u64 64),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,bk107.2.2.1.2.2.1⟩,⟨⟨(R u107 (R u76 Z542 76) 107),(R (R (zp true [7,13,55] [] 0 0 (by decide)) u14 14) u78 78),(R u107 (R u76 Z542 76) 107),(R u107 (R u76 Z542 76) 107)⟩,⟨(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (zp false [6,23] [46] 0 1 (by decide)) u24 24) u88 88),(R (R (R Z1647 u24 24) u28 28) u64 64),(R (R (R Z1647 u24 24) u28 28) u64 64)⟩,⟨(R Z2456 u64 64),(R (zp false [30,54,63] [] 0 0 (by decide)) u64 64),(R Z2456 u64 64),(R Z2456 u64 64)⟩,(zl 62 1 [60,58,54,46,30] (by decide))⟩,⟨⟨Z989,(R (R (zp true [13,25,38] [] 0 0 (by decide)) u14 14) u78 78),Z989,Z989⟩,⟨Z1888,(R (R (zp false [5,23,29] [] 0 0 (by decide)) u24 24) u88 88),Z1888,Z1888⟩,(R (zl 51 1 [50,49,55,59,35] (by decide)) u124 124),(zb 33 4 (by decide))⟩⟩,⟨⟨⟨Z141,(R (R (zp true [13,14] [16] 1 0 (by decide)) u14 14) u78 78),Z141,Z141⟩,⟨Z1317,(zp true [14,19,62] [] 0 0 (by decide)),Z1317,Z1317⟩,⟨Z2066,(R (zp false [17,29,63] [] 0 0 (by decide)) u64 64),Z2066,Z2066⟩,(zu 55 1 [54,51,39] (by decide))⟩,⟨⟨Z346,(R (zp true [28,37] [32] 0 1 (by decide)) u93 93),Z346,Z346⟩,⟨(R u22 Z1528 22),(zp true [25,26,62] [] 0 0 (by decide)),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨bk43.2.1.1.2.2.2,(R (R (zp false [23,30,39] [] 0 0 (by decide)) u24 24) u88 88),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,bk109.2.2.2.1.2.1⟩,⟨⟨bk45.1.1.1.2.2.1,(R (zp true [7,47,55] [] 0 0 (by decide)) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1769,(R (R (zp false [23,53] [46] 0 1 (by decide)) u24 24) u88 88),Z1769,Z1769⟩,bk113.1.1.1.1.1,(zb 3 1 (by decide))⟩,⟨⟨(R Z1038 u88 88),(R (R (zp true [13,26,61] [] 0 0 (by decide)) u14 14) u78 78),(R Z1038 u88 88),(R Z1038 u88 88)⟩,⟨Z1964,(R (zp false [5,33,63] [] 0 0 (by decide)) u64 64),Z1964,Z1964⟩,bk113.2.1.2.2.2.1,(zb 41 4 (by decide))⟩⟩,⟨⟨⟨(R u76 Z185 76),(R (R (zp true [13,35] [16] 1 0 (by decide)) u14 14) u78 78),(R u76 Z185 76),(R u76 Z185 76)⟩,⟨(R u92 Z1349 92),(R (zp true [14,31,47] [] 0 0 (by decide)) u112 112),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R Z2099 u112 112),(zp false [18,24,29] [] 0 0 (by decide)),(R Z2099 u112 112),(R Z2099 u112 112)⟩,bk113.2.2.2.2.2.2⟩,⟨⟨Z383,(zp true [37,41] [16] 1 0 (by decide)),Z383,Z383⟩,⟨Z1577,(R (R (zp true [28,31,47] [] 0 0 (by decide)) u93 93) u112 112),Z1577,Z1577⟩,⟨bk109.1.2.2.2.2.1,(R (R (zp false [23,53,54] [] 0 0 (by decide)) u24 24) u88 88),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,(zu 61 1 [63,57,45] (by decide))⟩,⟨⟨(R u16 Z797 16),(R (R (zp true [13,19,22] [] 0 0 (by decide)) u14 14) u78 78),(R u16 Z797 16),(R u16 Z797 16)⟩,⟨bk107.1.1.2.2.1.1,(R (R (zp false [3,20,23] [] 0 0 (by decide)) u24 24) u88 88),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,bk113.2.1.1.1.1,(zb 17 0 (by decide))⟩,⟨⟨(R u22 Z1112 22),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u14 14) u78 78) u112 112),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1986,(zp false [6,24,29] [] 0 0 (by decide)),Z1986,Z1986⟩,(zl 53 1 [52,55,49,61,37] (by decide)),(zb 47 5 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
