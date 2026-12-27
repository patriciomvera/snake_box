import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1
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
private def s36882 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3457327) (lf 846753703007846412) (lf 57349)) (node (lf 26940786663461) (lf 819747500822282280) (lf 8781496953679609561138) (lf 26940786663461)) (node (lf 12953567420) (lf 783718698031890472) (lf 12953567420) (lf 12953567420)) (node (lf 108807751488355205487591464) (lf 1004400582834143244) (lf 108807751488355205487591464) (lf 108807751488355205487591464))) (node (node (lf 110511187370119) (lf 3539287) (lf 846758097833033748) (lf 110511187370119)) (node (lf 59926403915789) (lf 1135043455203901560) (lf 59926403915789) (lf 59926403915789)) (node (lf 5302214667) (lf 918828887084318764) (lf 5302214667) (lf 5302214667)) (node (lf 131407411798191) (lf 122609506500646) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 7600842263877932630150) (lf 13087801496) (lf 114360215601188) (lf 7600842263877932630150)) (node (lf 100617462112403) (lf 136349643374650) (lf 100617462112403) (lf 100617462112403)) (node (lf 1990867) (lf 105565196337204) (lf 1990867) (lf 1990867)) (node (lf 9298276040563618382004) (lf 1044957721847988286) (lf 9298276040563618382004) (lf 9298276040563618382004))) (node (node (lf 483355) (lf 136352529055802) (lf 8781451913285289263146) (lf 483355)) (node (lf 855784546461073558) (lf 900818892124389428) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 16980353229) (lf 1135017070146060360) (lf 16980353229) (lf 16980353229)) (node (lf 140204578824383) (lf 6936615359831718608908) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1597579) (lf 3424567) (lf 8560027918612425900046) (lf 1597579)) (node (lf 31339370061833) (lf 1135001673762045996) (lf 114361826246712) (lf 31339370061833)) (node (lf 97926681115941660810297348) (lf 9371765736944066543656) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 136904835670185) (lf 122605076414478) (lf 136904835670185) (lf 136904835670185))) (node (node (lf 2885787659) (lf 3178861) (lf 114359141859348) (lf 2885787659)) (node (lf 34637904994343) (lf 138549069545596) (lf 34637904994343) (lf 34637904994343)) (node (lf 112713566560397) (lf 9371864818334892130348) (lf 112713566560397) (lf 112713566560397)) (node (lf 7584210993) (lf 116012436766762) (lf 7584210993) (lf 7584210993))) (node (node (lf 3422773267) (lf 113262785183822) (lf 765703199339659302) (lf 3422773267)) (node (lf 29140480991253) (lf 1080977170468044878) (lf 29140480991253) (lf 29140480991253)) (node (lf 680007) (lf 9150512901047276126260) (lf 680007) (lf 680007)) (node (lf 17114783927) (lf 134155384815724) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140077751713934) (lf 1117002671837872200) (lf 1044949474168602666) (lf 8191210140077751713934)) (node (lf 67624193466427) (lf 12886196282) (lf 67624193466427) (lf 67624193466427)) (node (lf 1990887) (lf 1144030866470584404) (lf 1990887) (lf 1990887)) (node (lf 3227907) (lf 6272631652368769122316) (lf 3227907) (lf 3227907)))) (node (node (node (lf 11074084997) (lf 3178821) (lf 846754799298215950) (lf 11074084997)) (node (lf 58827831894059) (lf 1135006071808557108) (lf 134148204101688) (lf 58827831894059)) (node (lf 5302181895) (lf 9150512894450206359592) (lf 5302181895) (lf 5302181895)) (node (lf 1126030764498567338) (lf 122605479493652) (lf 1126030764498567338) (lf 1126030764498567338))) (node (node (lf 9887797121270128132100) (lf 3424633) (lf 6936723459416915230756) (lf 9887797121270128132100)) (node (lf 91277957943849737030778894) (lf 954857689203769388) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 114912858300559) (lf 9297969756748374245422) (lf 114912858300559) (lf 114912858300559)) (node (lf 16443662515) (lf 116011630624816) (lf 16443662515) (lf 16443662515))) (node (node (lf 117110136283283) (lf 918841537910636588) (lf 936846590168416294) (lf 117110136283283)) (node (lf 93091568025198314593222676) (lf 819747501761806376) (lf 93091568025198314593222676) (lf 93091568025198314593222676)) (node (lf 1630359) (lf 1080969475899916342) (lf 1630359) (lf 1630359)) (node (lf 2056315) (lf 6936741458422261956616) (lf 2056315) (lf 2056315))) (node (node (lf 125906229469349) (lf 1144046259834699888) (lf 130849266139184) (lf 125906229469349)) (node (lf 8389107757) (lf 1144024267119116360) (lf 8389107757) (lf 8389107757)) (node (lf 6778560549) (lf 9372026969911710318676) (lf 6778560549) (lf 6778560549)) (node (lf 3244303) (lf 8781397853597086302220) (lf 3244303) (lf 3244303)))) (node (node (node (lf 11208302727) (lf 3408207) (lf 936838892378947604) (lf 11208302727)) (node (lf 26941055131661) (lf 112163072114764) (lf 9003083069142965534782) (lf 26941055131661)) (node (lf 128107132035269) (lf 6715425585324827770924) (lf 128107132035269) (lf 128107132035269)) (node (lf 69826438291535) (lf 1044957720103157796) (lf 69826438291535) (lf 69826438291535))) (node (node (lf 1215997189164187654) (lf 107214598701110) (lf 114360215535652) (lf 1215997189164187654)) (node (lf 26941189365801) (lf 98966247522356) (lf 26941189365801) (lf 26941189365801)) (node (lf 114912858284177) (lf 1116998272382074926) (lf 114912858284177) (lf 114912858284177)) (node (lf 136905641320661) (lf 122607492759602) (lf 136905641320661) (lf 136905641320661))) (node (node (lf 12282175639) (lf 1080971125033140276) (lf 1044949473900167206) (lf 12282175639)) (node (lf 31339772796951) (lf 1080958479173025836) (lf 31339772796951) (lf 31339772796951)) (node (lf 1810635) (lf 131954281152570) (lf 1810635) (lf 1810635)) (node (lf 68727329366077) (lf 8560136001704948105224) (lf 68727329366077) (lf 68727329366077))) (node (node (lf 88859811084653856798556166) (lf 139648178454654) (lf 130855843250224) (lf 88859811084653856798556166)) (node (lf 106115691372719) (lf 1135043456143425656) (lf 106115691372719) (lf 106115691372719)) (node (lf 15638257863) (lf 950362884595482632) (lf 15638257863) (lf 15638257863)) (node (lf 3309861) (lf 1044912086343614476) (lf 3309861) (lf 3309861))))) (node (node (node (node (lf 90119) (lf 3244337) (lf 9002866868873060663308) (lf 90119)) (node (lf 31339370061863) (lf 1134999474738790440) (lf 8781505960878864318514) (lf 31339370061863)) (node (lf 1581244) (lf 7822203205952626606120) (lf 1581244) (lf 1581244)) (node (lf 136904835915977) (lf 950363984375562252) (lf 136904835915977) (lf 136904835915977))) (node (node (lf 110511187370117) (lf 3490139) (lf 81371108605972) (lf 110511187370117)) (node (lf 95119232770189) (lf 94568604434476) (lf 95119232770189) (lf 95119232770189)) (node (lf 15772278987) (lf 1144008871808286764) (lf 15772278987) (lf 15772278987)) (node (lf 9372026984762366017742) (lf 1099000915765919782) (lf 9372026984762366017742) (lf 9372026984762366017742))) (node (node (lf 79724190736521) (lf 136352529318008) (lf 1098968476816965668) (lf 79724190736521)) (node (lf 133053122248883) (lf 112163072180300) (lf 133053122248883) (lf 133053122248883)) (node (lf 1531287650685304900) (lf 1135006070465839156) (lf 1531287650685304900) (lf 1531287650685304900)) (node (lf 2023543) (lf 122609506746436) (lf 2023543) (lf 2023543))) (node (node (lf 1812111373) (lf 112163273834572) (lf 93465736577066) (lf 1812111373)) (node (lf 1107989974220062870) (lf 1080962877219536948) (lf 1107989974220062870) (lf 1107989974220062870)) (node (lf 1826975) (lf 1080976073640771660) (lf 1826975) (lf 1826975)) (node (lf 1148555359906676926) (lf 6051198665889813790732) (lf 1148555359906676926) (lf 1148555359906676926)))) (node (node (node (lf 872488965) (lf 3277113) (lf 747675610717143054) (lf 872488965)) (node (lf 92919941079177) (lf 954858788178526254) (lf 1098981670956531768) (lf 92919941079177)) (node (lf 125908377215173) (lf 1144006672785031208) (lf 125908377215173) (lf 125908377215173)) (node (lf 9150634525732254580904) (lf 122609506304014) (lf 9150634525732254580904) (lf 9150634525732254580904))) (node (node (lf 11476770955) (lf 3162479) (lf 7231970434992514236436) (lf 11476770955)) (node (lf 61027123601455) (lf 105564391800872) (lf 61027123601455) (lf 61027123601455)) (node (lf 8117504253868195217548) (lf 9150666019036560490540) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7584161841) (lf 122606955888682) (lf 7584161841) (lf 7584161841))) (node (node (lf 12013707411) (lf 138551552622716) (lf 936842192121839654) (lf 12013707411)) (node (lf 33538930286613) (lf 1117009266021957716) (lf 33538930286613) (lf 33538930286613)) (node (lf 1777875) (lf 9371900851529957670964) (lf 1777875) (lf 1777875)) (node (lf 8121131065) (lf 6936615357632695353352) (lf 8121131065) (lf 8121131065))) (node (node (lf 417827) (lf 1080976073842098252) (lf 846774590507466800) (lf 417827)) (node (lf 94905178124558541550665770) (lf 138549069316154) (lf 94905178124558541550665770) (lf 94905178124558541550665770)) (node (lf 1990851) (lf 1135043458425127032) (lf 1990851) (lf 1990851)) (node (lf 3318163) (lf 6936714439023520940044) (lf 3318163) (lf 3318163)))) (node (node (node (lf 13221601413) (lf 3342661) (lf 936852086116024334) (lf 13221601413)) (node (lf 96218878664843) (lf 954863186225037366) (lf 882808888305942588) (lf 96218878664843)) (node (lf 13893165191) (lf 9150666016837537234984) (lf 13893165191) (lf 13893165191)) (node (lf 62129722466349) (lf 1004396186398179364) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 95117487743109) (lf 3375485) (lf 747687705345048612) (lf 95117487743109)) (node (lf 105015105904783) (lf 1144008873553674284) (lf 105015105904783) (lf 105015105904783)) (node (lf 131405532717255) (lf 8855256906177794457646) (lf 131405532717255) (lf 131405532717255)) (node (lf 2007157) (lf 127557509644336) (lf 2007157) (lf 2007157))) (node (node (lf 117110136283269) (lf 1135014320024813612) (lf 114360349818918) (lf 117110136283269)) (node (lf 99517816152213) (lf 1080956280149770280) (lf 99517816152213) (lf 99517816152213)) (node (lf 16711885013) (lf 8855364996966898057270) (lf 16711885013) (lf 16711885013)) (node (lf 8255332411) (lf 114358336487432) (lf 8255332411) (lf 8255332411))) (node (node (lf 125905692565637) (lf 10604445840) (lf 114361826246704) (lf 125905692565637)) (node (lf 139101174472877) (lf 1135019266887614540) (lf 139101174472877) (lf 139101174472877)) (node (lf 16443547845) (lf 9298276037806919712880) (lf 16443547845) (lf 16443547845)) (node (lf 3178773) (lf 765688906225369100) (lf 3178773) (lf 3178773)))) (node (node (node (lf 11208417415) (lf 3539279) (lf 747678905225494548) (lf 11208417415)) (node (lf 59926403964965) (lf 136352327925880) (lf 130855843250284) (lf 59926403964965)) (node (lf 128107668971721) (lf 7527082324569524437036) (lf 128107668971721) (lf 128107668971721)) (node (lf 110620845065368920025317422) (lf 1098994318561935396) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 87420906365063) (lf 13087801488) (lf 1098968476816900132) (lf 87420906365063)) (node (lf 1369121227842879528) (lf 954862087250280500) (lf 1369121227842879528) (lf 1369121227842879528)) (node (lf 132505178579089) (lf 9150503890549486485550) (lf 132505178579089) (lf 132505178579089)) (node (lf 134706483601589) (lf 116011227922488) (lf 134706483601589) (lf 134706483601589))) (node (node (lf 12282224791) (lf 900827140072210486) (lf 93462246850602) (lf 12282224791)) (node (lf 65424767508519) (lf 810743601041932334) (lf 65424767508519) (lf 65424767508519)) (node (lf 1827019) (lf 1080980466318344250) (lf 1827019) (lf 1827019)) (node (lf 139105000128732) (lf 936853185225015304) (lf 139105000128732) (lf 139105000128732))) (node (node (lf 96218610196615) (lf 98966650880052) (lf 130849266565168) (lf 96218610196615)) (node (lf 140200686117039) (lf 6715389554328785485864) (lf 140200686117039) (lf 140200686117039)) (node (lf 16577781927) (lf 1044957718224109576) (lf 16577781927) (lf 16577781927)) (node (lf 3227943) (lf 801717703244398604) (lf 3227943) (lf 3227943))))) (node (node (node (node (lf 1106053) (lf 3227955) (lf 666610813397794830) (lf 1106053)) (node (lf 57728185999399) (lf 819749699845537836) (lf 114361155551282) (lf 57728185999399)) (node (lf 1630403) (lf 864790095776350248) (lf 1630403) (lf 1630403)) (node (lf 132506789388489) (lf 122604942622732) (lf 132506789388489) (lf 132506789388489))) (node (node (lf 110512261243017) (lf 3162467) (lf 6936777493816350752788) (lf 110512261243017)) (node (lf 95119165653132) (lf 10604445754) (lf 95119165653132) (lf 95119165653132)) (node (lf 42336231399437) (lf 954868685662224428) (lf 42336231399437) (lf 42336231399437)) (node (lf 9372026984762097385646) (lf 116009885696042) (lf 9372026984762097385646) (lf 9372026984762097385646))) (node (node (lf 79724123619464) (lf 107213927727148) (lf 846766897147379748) (lf 79724123619464)) (node (lf 1482805) (lf 136352327991416) (lf 1482805) (lf 1482805)) (node (lf 134705007206597) (lf 927847088434823220) (lf 134705007206597) (lf 134705007206597)) (node (lf 7986798647) (lf 1099000917779185732) (lf 7986798647) (lf 7986798647))) (node (node (lf 4093812749) (lf 116561320345684) (lf 936852087995072554) (lf 4093812749)) (node (lf 66524279119913) (lf 100066161803318) (lf 66524279119913) (lf 66524279119913)) (node (lf 942183) (lf 954876383585796174) (lf 942183) (lf 942183)) (node (lf 1040509) (lf 6567707499954620760076) (lf 1040509) (lf 1040509)))) (node (node (node (lf 1409392645) (lf 3473723) (lf 78069084061710) (lf 1409392645)) (node (lf 92919873962120) (lf 1144009972528431150) (lf 114362363183160) (lf 92919873962120)) (node (lf 8412670172896167502018) (lf 954868685393788968) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 7449976939) (lf 1004392886789505044) (lf 7449976939) (lf 7449976939))) (node (node (lf 13624270987) (lf 3424627) (lf 8781505944386189901844) (lf 13624270987)) (node (lf 61026049810471) (lf 1116985076766146600) (lf 61026049810471) (lf 61026049810471)) (node (lf 990906280989720716) (lf 9372062976718496792620) (lf 990906280989720716) (lf 990906280989720716)) (node (lf 132507124957392) (lf 1099000916034355242) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 1220629) (lf 107213658472488) (lf 846767993437683750) (lf 1220629)) (node (lf 64325255864341) (lf 1135039057694261360) (lf 64325255864341) (lf 64325255864341)) (node (lf 1777815) (lf 9298276004821570879540) (lf 1777815) (lf 1777815)) (node (lf 136905775554793) (lf 738665109437841416) (lf 136905775554793) (lf 136905775554793))) (node (node (lf 88255274414894044227608610) (lf 1135020368882270286) (lf 97863783039024) (lf 88255274414894044227608610)) (node (lf 1548349) (lf 113262583857230) (lf 1548349) (lf 1548349)) (node (lf 7852597349) (lf 8855392030659290234956) (lf 7852597349) (lf 7852597349)) (node (lf 3178761) (lf 9002749775282748817420) (lf 3178761) (lf 3178761)))) (node (node (node (lf 7231862348606289805445) (lf 3457353) (lf 1071934784022609934) (lf 7231862348606289805445)) (node (lf 95669055742090) (lf 1144014370574942262) (lf 1044938474891575356) (lf 95669055742090)) (node (lf 1477237857281687620) (lf 9372062974519473537064) (lf 1477237857281687620) (lf 1477237857281687620)) (node (lf 110016382146554406048989228) (lf 1004400584444756004) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 774698310208405636) (lf 3408255) (lf 6936741473815424745508) (lf 774698310208405636)) (node (lf 131404458746023) (lf 105564794454062) (lf 131404458746023) (lf 131404458746023)) (node (lf 8191291231262545068174) (lf 954858784151781422) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 66528306044981) (lf 134154579509296) (lf 66528306044981) (lf 66528306044981))) (node (node (lf 954862087049461892) (lf 107215270035502) (lf 936852087726637094) (lf 954862087049461892)) (node (lf 134702859460773) (lf 783720903766032428) (lf 134702859460773) (lf 134702859460773)) (node (lf 16711884953) (lf 9372026953419035902006) (lf 16711884953) (lf 16711884953)) (node (lf 16980599019) (lf 936846588155150344) (lf 16980599019) (lf 16980599019))) (node (node (lf 1026919682362613892) (lf 100065759854646) (lf 1098981670956531760) (lf 1026919682362613892)) (node (lf 138551351550124) (lf 1144027565653999694) (lf 138551351550124) (lf 138551351550124)) (node (lf 1892455) (lf 14965956656) (lf 1892455) (lf 1892455)) (node (lf 3391773) (lf 936842190377009164) (lf 3391773) (lf 3391773)))) (node (node (node (lf 1188972292462395396) (lf 3473749) (lf 8781397857995132813332) (lf 1188972292462395396)) (node (lf 33538393350181) (lf 1117005966950203470) (lf 33538393350181) (lf 33538393350181)) (node (lf 7969930299079227113608) (lf 9371756731943835041836) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 140203907735783) (lf 116009617195046) (lf 140203907735783) (lf 140203907735783))) (node (node (lf 113810124972175) (lf 139651064135806) (lf 7231925407792333471780) (lf 113810124972175)) (node (lf 1369155862660497448) (lf 1144013271600185396) (lf 1369155862660497448) (lf 1369155862660497448)) (node (lf 1080978823360118928) (lf 9150666020136072118318) (lf 1080978823360118928) (lf 1080978823360118928)) (node (lf 136905641205973) (lf 14966161464) (lf 136905641205973) (lf 136905641205973))) (node (node (lf 119307280490633) (lf 1116999922186387510) (lf 114360618188842) (lf 119307280490633)) (node (lf 93696104730989123407855654) (lf 954858789118050350) (lf 93696104730989123407855654) (lf 93696104730989123407855654)) (node (lf 2056403) (lf 1135043453861691450) (lf 2056403) (lf 2056403)) (node (lf 1139548161054572732) (lf 1071971069651173384) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 127005875364007) (lf 112160790413388) (lf 855781789896474674) (lf 127005875364007)) (node (lf 140200551833759) (lf 7527046293573482151976) (lf 140200551833759) (lf 140200551833759)) (node (lf 66527500738633) (lf 950340894631034892) (lf 66527500738633) (lf 66527500738633)) (node (lf 3162411) (lf 846753699786588172) (lf 3162411) (lf 3162411))))) (node (node (node (node (lf 1138823) (lf 3506485) (lf 738668407435853838) (lf 1138823)) (node (lf 57727649128485) (lf 918828891647868972) (lf 1071954575231909938) (lf 57727649128485)) (node (lf 55530505183301) (lf 9371756729744811786280) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108474212521) (lf 1004392886386851854) (lf 128108474212521) (lf 128108474212521))) (node (node (lf 7379454317793767399558) (lf 3228009) (lf 9002812830075578630164) (lf 7379454317793767399558)) (node (lf 26941189349415) (lf 113260302106702) (lf 26941189349415) (lf 26941189349415)) (node (lf 1495237412451287052) (lf 1144019870012129324) (lf 1495237412451287052) (lf 1495237412451287052)) (node (lf 7584211053) (lf 1004407181917274154) (lf 7584211053) (lf 7584211053))) (node (node (lf 114358941237384) (lf 107214598815798) (lf 8781505953182282924068) (lf 114358941237384)) (node (lf 64325255864371) (lf 1144024266716463176) (lf 64325255864371) (lf 64325255864371)) (node (lf 8117540287063797563540) (lf 1135012671294242868) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16712130743) (lf 127558314983528) (lf 16712130743) (lf 16712130743))) (node (node (lf 999886538786652302) (lf 136352529645688) (lf 936853187506716714) (lf 999886538786652302)) (node (lf 1405189058262892584) (lf 1080963976731164726) (lf 1405189058262892584) (lf 1405189058262892584)) (node (lf 1925349) (lf 1144027567935701070) (lf 1925349) (lf 1925349)) (node (lf 1024113) (lf 666609717912698892) (lf 1024113) (lf 1024113)))) (node (node (node (lf 4630683653) (lf 3277117) (lf 801718802756026382) (lf 4630683653)) (node (lf 127554691563656) (lf 918833289694380084) (lf 134154378182712) (lf 127554691563656)) (node (lf 8412670172895966150788) (lf 1144019869743693864) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16040943819) (lf 122605479002132) (lf 16040943819) (lf 16040943819))) (node (node (lf 1155085) (lf 3309941) (lf 1098959680724369428) (lf 1155085)) (node (lf 61027123585063) (lf 819749700382408748) (lf 61027123585063) (lf 61027123585063)) (node (lf 1504245711217672206) (lf 7527082325669036064814) (lf 1504245711217672206) (lf 1504245711217672206)) (node (lf 7852679219) (lf 116011093688368) (lf 7852679219) (lf 7852679219))) (node (node (lf 5704687637) (lf 1135014319756378152) (lf 1071947978161651750) (lf 5704687637)) (node (lf 64324987297813) (lf 1144052854018785404) (lf 64324987297813) (lf 64324987297813)) (node (lf 1827015) (lf 900825490804768822) (lf 1827015) (lf 1827015)) (node (lf 136905708437720) (lf 747672308692598792) (lf 136905708437720) (lf 136905708437720))) (node (node (lf 99517413531813) (lf 1135023667417153620) (lf 104457765847088) (lf 99517413531813)) (node (lf 68723570860077) (lf 138551351296124) (lf 68723570860077) (lf 68723570860077)) (node (lf 7315693637) (lf 9298276019115222040654) (lf 7315693637) (lf 7315693637)) (node (lf 3178765) (lf 6936723446222775697420) (lf 3178765) (lf 3178765)))) (node (node (node (lf 2617368583) (lf 3440973) (lf 6567779561946705330196) (lf 2617368583)) (node (lf 128654538793098) (lf 136349106503738) (lf 9002893917958615629886) (lf 128654538793098)) (node (lf 128106595147973) (lf 864786797509853228) (lf 128106595147973) (lf 128106595147973)) (node (lf 1957999) (lf 950363985986175012) (lf 1957999) (lf 1957999))) (node (node (lf 918828891447050372) (lf 107213927612460) (lf 801730896981262372) (lf 918828891447050372)) (node (lf 1071961176664260774) (lf 1116988375301029934) (lf 1071961176664260774) (lf 1071961176664260774)) (node (lf 114912858317001) (lf 918839888777412654) (lf 114912858317001) (lf 114912858317001)) (node (lf 112434528969722038816768052) (lf 855781791305809970) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3691175943) (lf 1144021519413788718) (lf 9002857875967457067046) (lf 3691175943)) (node (lf 1098981675319459988) (lf 105564660285484) (lf 1098981675319459988) (lf 1098981675319459988)) (node (lf 1007643) (lf 109964048269370) (lf 1007643) (lf 1007643)) (node (lf 2072701) (lf 114358336552968) (lf 2072701) (lf 2072701))) (node (node (lf 30239724199943) (lf 116558434271316) (lf 1098982770468175920) (lf 30239724199943)) (node (lf 69823216705591) (lf 1144030864188883028) (lf 69823216705591) (lf 69823216705591)) (node (lf 7986798631) (lf 1004393985495842824) (lf 7986798631) (lf 7986798631)) (node (lf 3178789) (lf 76969572433932) (lf 3178789) (lf 3178789)))) (node (node (node (lf 1188989886728839172) (lf 3408215) (lf 765693307761541140) (lf 1188989886728839172)) (node (lf 59927477755949) (lf 1144030863249358932) (lf 59927477755949) (lf 59927477755949)) (node (lf 8560262142083443753096) (lf 9150404810258172526636) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203907735727) (lf 1004406082137194534) (lf 140203907735727) (lf 140203907735727))) (node (node (lf 96217938911367) (lf 107214598766646) (lf 8781451909986754379812) (lf 96217938911367)) (node (lf 32439150206995) (lf 1144014371111813174) (lf 32439150206995) (lf 32439150206995)) (node (lf 696403) (lf 864791196093300788) (lf 696403) (lf 696403)) (node (lf 139104664461493) (lf 122608163848252) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 972861642219094152) (lf 109964249595962) (lf 801734195918815274) (lf 972861642219094152)) (node (lf 135802505322675) (lf 1144009973467955246) (lf 135802505322675) (lf 135802505322675)) (node (lf 2056347) (lf 927851487286640712) (lf 2056347) (lf 2056347)) (node (lf 8523735103) (lf 6124958620587021942796) (lf 8523735103) (lf 8523735103))) (node (node (lf 1035923583082487942) (lf 138549069480060) (lf 1071954575231483954) (lf 1035923583082487942)) (node (lf 1144019871287656606) (lf 9297933724652820332584) (lf 1144019871287656606) (lf 1144019871287656606)) (node (lf 66527500509225) (lf 1004393985764278284) (lf 66527500509225) (lf 66527500509225)) (node (lf 3309867) (lf 1098955282677432332) (lf 3309867) (lf 3309867)))))) (node (node (node (node (node (lf 90117) (lf 3522863) (lf 8781496932788888633356) (lf 90117)) (node (lf 31338833174565) (lf 92368640884776) (lf 9002857882564526833714) (lf 31338833174565)) (node (lf 12953567420) (lf 864786797241417768) (lf 12953567420) (lf 12953567420)) (node (lf 108807751488355205353373736) (lf 116007872430092) (lf 108807751488355205353373736) (lf 108807751488355205353373736))) (node (node (lf 84122371432581) (lf 3359067) (lf 855765297221992468) (lf 84122371432581)) (node (lf 59927477723149) (lf 1144050654458658936) (lf 59927477723149) (lf 59927477723149)) (node (lf 13893214411) (lf 954857684640153644) (lf 13893214411) (lf 13893214411)) (node (lf 140203773452495) (lf 1044957720237375526) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600842271574581174410) (lf 113262785134670) (lf 1044925280483213348) (lf 7600842271574581174410)) (node (lf 133602945179827) (lf 138548666662970) (lf 133602945179827) (lf 133602945179827)) (node (lf 1728659) (lf 918833285130829876) (lf 1728659) (lf 1728659)) (node (lf 9150688575524852891828) (lf 116011228299326) (lf 9150688575524852891828) (lf 9150688575524852891828))) (node (node (lf 10671579283) (lf 138551552344122) (lf 9002812842170206535722) (lf 10671579283)) (node (lf 1107989974220161190) (lf 918833290633904180) (lf 1107989974220161190) (lf 1107989974220161190)) (node (lf 138553297895628) (lf 1144024269400817736) (lf 138553297895628) (lf 138553297895628)) (node (lf 140204310388927) (lf 7010402336126691033100) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 1597587) (lf 3506487) (lf 738668411462385678) (lf 1597587)) (node (lf 57728186064937) (lf 1144008873016803372) (lf 1044938474622779448) (lf 57728186064937)) (node (lf 97926681115943859833552900) (lf 105564391030824) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 9150666052579048063176) (lf 1004406080526581774) (lf 9150666052579048063176) (lf 9150666052579048063176))) (node (node (lf 2885804043) (lf 3195245) (lf 81371108671508) (lf 2885804043)) (node (lf 26941189316623) (lf 139648581173374) (lf 26941189316623) (lf 26941189316623)) (node (lf 114912724033677) (lf 8855392013067104190508) (lf 114912724033677) (lf 114912724033677)) (node (lf 7584194665) (lf 122609506533418) (lf 7584194665) (lf 7584194665))) (node (node (lf 82814444134824463330082835) (lf 116561320067156) (lf 765703199876530214) (lf 82814444134824463330082835)) (node (lf 64324987412517) (lf 1135020365996589134) (lf 64324987412517) (lf 64324987412517)) (node (lf 581655) (lf 8855392017465150701620) (lf 581655) (lf 581655)) (node (lf 9372063017957968363702) (lf 1099009165928333422) (lf 9372063017957968363702) (lf 9372063017957968363702))) (node (node (lf 303139) (lf 1135017070347386952) (lf 1098971775352274986) (lf 303139)) (node (lf 33539064487979) (lf 116558836432954) (lf 33539064487979) (lf 33539064487979)) (node (lf 1892547) (lf 1117024661869101168) (lf 1892547) (lf 1892547)) (node (lf 3252619) (lf 738667307924226060) (lf 3252619) (lf 3252619)))) (node (node (node (lf 13221568645) (lf 3195205) (lf 1071934784022183950) (lf 13221568645)) (node (lf 90068884532267570048622626) (lf 1144013271063314484) (lf 9002866895261339729980) (lf 90068884532267570048622626)) (node (lf 13893181639) (lf 9150539916047970631720) (lf 13893181639) (lf 13893181639)) (node (lf 62129722662989) (lf 950350791846445092) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 95117487743115) (lf 3449251) (lf 7010510435711887654948) (lf 95117487743115)) (node (lf 105015105904807) (lf 1080958478770372652) (lf 105015105904807) (lf 105015105904807)) (node (lf 131405666967751) (lf 9371756733043346669614) (lf 131405666967751) (lf 131405666967751)) (node (lf 16577880243) (lf 122608700391472) (lf 16577880243) (lf 16577880243))) (node (node (lf 99516071190661) (lf 954870334929666092) (lf 8781451911086266007590) (lf 99516071190661)) (node (lf 103915996995749) (lf 92369580408872) (lf 103915996995749) (lf 103915996995749)) (node (lf 2023575) (lf 1116998272918945846) (lf 2023575) (lf 2023575)) (node (lf 8523849851) (lf 936842190108573704) (lf 8523849851) (lf 8523849851))) (node (node (lf 125905424130181) (lf 1135043458626453624) (lf 134148203675696) (lf 125905424130181)) (node (lf 11658900734477227950124) (lf 954875281792467020) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 16443580645) (lf 9298276022413756923988) (lf 16443580645) (lf 16443580645)) (node (lf 3260687) (lf 9002758782482003574796) (lf 3260687) (lf 3260687)))) (node (node (node (lf 13355786375) (lf 3440975) (lf 738671709997269012) (lf 13355786375)) (node (lf 59926672416811) (lf 113262583742542) (lf 1044949475913433156) (lf 59926672416811)) (node (lf 114912455598217) (lf 810742494819418156) (lf 114912455598217) (lf 114912455598217)) (node (lf 61029808201775) (lf 116009483468836) (lf 61029808201775) (lf 61029808201775))) (node (node (lf 87420906365067) (lf 13087408186) (lf 1044925280483147812) (lf 87420906365067)) (node (lf 62125695688749) (lf 105565197107252) (lf 62125695688749) (lf 62125695688749)) (node (lf 132505178595473) (lf 1135012670891589678) (lf 132505178595473) (lf 132505178595473)) (node (lf 136905641320629) (lf 1098994319501459506) (lf 136905641320629) (lf 136905641320629))) (node (node (lf 10671546515) (lf 1116999922052169780) (lf 1071971071664439334) (lf 10671546515)) (node (lf 65424767508531) (lf 1116987276192055340) (lf 65424767508531) (lf 65424767508531)) (node (lf 2056413) (lf 136352327729210) (lf 2056413) (lf 2056413)) (node (lf 14020088513050675347516) (lf 846751503984590856) (lf 14020088513050675347516) (lf 14020088513050675347516))) (node (node (lf 88859811120682653817520134) (lf 92369581113384) (lf 127550597431344) (lf 88859811120682653817520134)) (node (lf 106115691372703) (lf 1144050655398183032) (lf 106115691372703) (lf 106115691372703)) (node (lf 15638257831) (lf 1004407179635572744) (lf 15638257831) (lf 15638257831)) (node (lf 3326245) (lf 76973062094860) (lf 3326245) (lf 3326245))))) (node (node (node (node (lf 155655) (lf 3260721) (lf 1071933684510982156) (lf 155655)) (node (lf 26940786663433) (lf 1144006673993547816) (lf 9002866889763781591090) (lf 26940786663433)) (node (lf 1597507) (lf 9150368779262130241576) (lf 1597507) (lf 1597507)) (node (lf 136904835915945) (lf 1004407179904008204) (lf 136904835915945) (lf 136904835915945))) (node (node (lf 92919001391241) (lf 3539291) (lf 1071938082557001748) (lf 92919001391241)) (node (lf 103915460059277) (lf 95668116062254) (lf 103915460059277) (lf 103915460059277)) (node (lf 13893197963) (lf 900825490133680172) (lf 13893197963) (lf 13893197963)) (node (lf 9372026984762366017710) (lf 116009885630506) (lf 9372026984762366017710) (lf 9372026984762366017710))) (node (node (lf 114908697059469) (lf 138551552573564) (lf 7010609514903689986084) (lf 114908697059469)) (node (lf 1089971177462849682) (lf 113262583808078) (lf 1089971177462849682) (lf 1089971177462849682)) (node (lf 1531270608053633044) (lf 1144013269854797876) (lf 1531270608053633044) (lf 1531270608053633044)) (node (lf 8121147447) (lf 1044957722250641476) (lf 8121147447) (lf 8121147447))) (node (node (lf 172045) (lf 113262785462350) (lf 1071950177184972842) (lf 172045)) (node (lf 31339772813353) (lf 1116991674238566452) (lf 31339772813353) (lf 31339772813353)) (node (lf 843877) (lf 1117004870659801164) (lf 843877) (lf 843877)) (node (lf 1148553160883421374) (lf 6124985642184786214924) (lf 1148553160883421374) (lf 1148553160883421374)))) (node (node (node (lf 1409359877) (lf 3359035) (lf 8781397854696597929998) (lf 1409359877)) (node (lf 128104447402149) (lf 1080959577745129518) (lf 104460852903992) (lf 128104447402149)) (node (lf 117111478853765) (lf 900825489865244712) (lf 117111478853765) (lf 117111478853765)) (node (lf 9150666052579047833768) (lf 1044957718626762766) (lf 9150666052579047833768) (lf 9150666052579047833768))) (node (node (lf 13624254603) (lf 3285391) (lf 846758101054357524) (lf 13624254603)) (node (lf 61026184060943) (lf 918826693161484328) (lf 61026184060943) (lf 61026184060943)) (node (lf 936861435992506508) (lf 9298239971626505338924) (lf 936861435992506508) (lf 936861435992506508)) (node (lf 132507192074449) (lf 1071972721200316458) (lf 132507192074449) (lf 132507192074449))) (node (node (lf 12013723795) (lf 139651064250494) (lf 8781415882289246978086) (lf 12013723795)) (node (lf 64325524332597) (lf 1135023664531472468) (lf 64325524332597) (lf 64325524332597)) (node (lf 1827033) (lf 9150666023434607001652) (lf 1827033) (lf 1827033)) (node (lf 66528306077753) (lf 936826796945555464) (lf 66528306077753) (lf 66528306077753))) (node (node (lf 1351717) (lf 1117004870861127756) (lf 855781789896425520) (lf 1351717)) (node (lf 94905178124558541550665754) (lf 139648580960314) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 1089999768121016514) (lf 1144050657679884408) (lf 1089999768121016514) (lf 1089999768121016514)) (node (lf 3350935) (lf 7010501415318493364236) (lf 3350935) (lf 3350935)))) (node (node (node (lf 11074183301) (lf 3375433) (lf 8560136005003482988558) (lf 11074183301)) (node (lf 129204361732267) (lf 1080963975791640630) (lf 8781532987974186729532) (lf 129204361732267)) (node (lf 8486430125394151096454) (lf 9298239969427482083368) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 68726792233005) (lf 116009482977316) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 112709673787525) (lf 3416479) (lf 765702099828031524) (lf 112709673787525)) (node (lf 131404458746027) (lf 810743600639279150) (lf 131404458746027) (lf 131404458746027)) (node (lf 131405532717199) (lf 9150404811357684154414) (lf 131405532717199) (lf 131405532717199)) (node (lf 66528306159669) (lf 127558314950704) (lf 66528306159669) (lf 66528306159669))) (node (node (lf 810731505810817156) (lf 1144021519279570988) (lf 1044926379994841126) (lf 810731505810817156)) (node (lf 134702322573477) (lf 1116985077168799784) (lf 134702322573477) (lf 134702322573477)) (node (lf 14564368537) (lf 9298113876334496874550) (lf 14564368537) (lf 14564368537)) (node (lf 8255266875) (lf 1044909887320358920) (lf 8255266875) (lf 8255266875))) (node (node (lf 810742502202318980) (lf 94568201715756) (lf 1044938474622779440) (lf 810742502202318980)) (node (lf 139100905971885) (lf 1080977170870698062) (lf 139100905971885) (lf 139100905971885)) (node (lf 16443547813) (lf 9372063014101892137072) (lf 16443547813) (lf 16443547813)) (node (lf 3195157) (lf 6936741460621285212172) (lf 3195157) (lf 3195157)))) (node (node (node (lf 13356032135) (lf 3375445) (lf 747678905762365460) (lf 13356032135)) (node (lf 33538124898317) (lf 138551351181436) (lf 1071984262045859944) (lf 33538124898317)) (node (lf 128107132035209) (lf 7822230229749414133804) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203907735787) (lf 1099000915631702052) (lf 140203907735787) (lf 140203907735787))) (node (node (lf 96216999387271) (lf 116561319952468) (lf 801730897383931940) (lf 96216999387271)) (node (lf 11216124826914795126824) (lf 1080962876816883764) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 132505178546321) (lf 8855392014166615818286) (lf 132505178546321) (lf 132505178546321)) (node (lf 139104933028069) (lf 122608297689144) (lf 139104933028069) (lf 139104933028069))) (node (node (lf 12282159239) (lf 918841538581725238) (lf 846770192460939306) (lf 12282159239)) (node (lf 34638307680295) (lf 819750800296689710) (lf 34638307680295) (lf 34638307680295)) (node (lf 2056415) (lf 1117009263874179130) (lf 2056415) (lf 2056415)) (node (lf 139105000128700) (lf 936856483759947784) (lf 139105000128700) (lf 139105000128700))) (node (node (lf 100616656707719) (lf 100066162507830) (lf 134148204101680) (lf 100616656707719)) (node (lf 140200686117023) (lf 774711498777133096) (lf 140200686117023) (lf 140200686117023)) (node (lf 15503777959) (lf 122604674187272) (lf 15503777959) (lf 15503777959)) (node (lf 3260711) (lf 801717706734059532) (lf 3260711) (lf 3260711))))) (node (node (node (node (lf 1138821) (lf 3375413) (lf 6567707501054132387854) (lf 1138821)) (node (lf 57727112241161) (lf 94567664140332) (lf 1098992670234017842) (lf 57727112241161)) (node (lf 1663171) (lf 7379508369780556333096) (lf 1663171) (lf 1663171)) (node (lf 132506789388457) (lf 1071979316256817164) (lf 132506789388457) (lf 132506789388457))) (node (node (lf 7379382255801213173892) (lf 3309923) (lf 7010564470111323176980) (lf 7379382255801213173892)) (node (lf 103365704237196) (lf 12886196376) (lf 103365704237196) (lf 103365704237196)) (node (lf 59928551710733) (lf 1080969475228827692) (lf 59928551710733) (lf 59928551710733)) (node (lf 9372022478413690945710) (lf 122606955462698) (lf 9372022478413690945710) (lf 9372022478413690945710))) (node (node (lf 936828446616682632) (lf 107214061944878) (lf 8781496945983028166692) (lf 936828446616682632)) (node (lf 33538930286643) (lf 138551351246972) (lf 33538930286643) (lf 33538930286643)) (node (lf 134705007206549) (lf 954868686199095348) (lf 134705007206549) (lf 134705007206549)) (node (lf 16712130803) (lf 127558315802728) (lf 16712130803) (lf 16712130803))) (node (node (lf 1279055281267048460) (lf 131954483134576) (lf 8560136020396645777450) (lf 1279055281267048460)) (node (lf 1405154423445291048) (lf 105565331374134) (lf 1405154423445291048) (lf 1405154423445291048)) (node (lf 843843) (lf 1080977173152399438) (lf 843843) (lf 843843)) (node (lf 1040505) (lf 666609714423037964) (lf 1040505) (lf 1040505)))) (node (node (node (lf 2483134469) (lf 3506491) (lf 846754799298150414) (lf 2483134469)) (node (lf 127554691580068) (lf 819754097892048948) (lf 127557308317752) (lf 127554691580068)) (node (lf 7822338331541218279556) (lf 1080969474960392232) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 7315742763) (lf 950352989795991572) (lf 7315742763) (lf 7315742763))) (node (node (lf 11476885643) (lf 3178869) (lf 1044916484659019796) (lf 11476885643)) (node (lf 34637770743823) (lf 1134999475275661352) (lf 34637770743823) (lf 34637770743823)) (node (lf 1695823) (lf 9372080991117006307372) (lf 1695823) (lf 1695823)) (node (lf 16175186128) (lf 122607492284464) (lf 16175186128) (lf 16175186128))) (node (node (lf 3556941843) (lf 107215269986344) (lf 114360349753382) (lf 3556941843)) (node (lf 33538661720085) (lf 1144046256949018736) (lf 33538661720085) (lf 33538661720085)) (node (lf 1728711) (lf 9372062981116543303732) (lf 1728711) (lf 1728711)) (node (lf 136905641238745) (lf 6936714436824497684488) (lf 136905641238745) (lf 136905641238745))) (node (node (lf 88255274378863047984037892) (lf 1144027568137027662) (lf 1071954575231434800) (lf 88255274378863047984037892)) (node (lf 33539064504365) (lf 116561118740564) (lf 33539064504365) (lf 33539064504365)) (node (lf 7047258181) (lf 9298113888429124780108) (lf 7047258181) (lf 7047258181)) (node (lf 3227913) (lf 747674507178983436) (lf 3227913) (lf 3227913)))) (node (node (node (lf 1105927) (lf 3539273) (lf 6125057704176870785044) (lf 1105927)) (node (lf 128654538801323) (lf 12886081594) (lf 8781695117560772362300) (lf 128654538801323)) (node (lf 1477220814650114056) (lf 9372080988917983051816) (lf 1477220814650114056) (lf 1477220814650114056)) (node (lf 110016824881924623630434348) (lf 116009483042852) (lf 110016824881924623630434348) (lf 110016824881924623630434348))) (node (node (lf 918813498284261508) (lf 3473791) (lf 7010528450110397169700) (lf 918813498284261508)) (node (lf 131403384938639) (lf 918829991696367662) (lf 131403384938639) (lf 131403384938639)) (node (lf 8781650092566125297806) (lf 1116988373153038382) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 66528305913909) (lf 134155384815664) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 954862087250813060) (lf 954870335063883822) (lf 8560136018197622521894) (lf 954862087250813060)) (node (lf 134702859460757) (lf 810742501530304556) (lf 134702859460757) (lf 134702859460757)) (node (lf 1117012018828214424) (lf 9298276005921082507318) (lf 1117012018828214424) (lf 1117012018828214424)) (node (lf 17114816755) (lf 9002812823478508863496) (lf 17114816755) (lf 17114816755))) (node (node (lf 1026919682631049348) (lf 10201727034) (lf 1044939574134423600) (lf 1026919682631049348)) (node (lf 138551150149804) (lf 1080980469405581396) (lf 138551150149804) (lf 138551150149804)) (node (lf 7449944167) (lf 1004379691844468744) (lf 7449944167) (lf 7449944167)) (node (lf 3440925) (lf 765688909715030028) (lf 3440925) (lf 3440925)))) (node (node (node (lf 9740205152082650513412) (lf 3490133) (lf 765693303735009300) (lf 9740205152082650513412)) (node (lf 26941055082509) (lf 1080980468466057300) (lf 26941055082509) (lf 26941055082509)) (node (lf 8560226109437932765320) (lf 864791195556429868) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 132507192058063) (lf 122606686961702) (lf 132507192058063) (lf 132507192058063))) (node (node (lf 113811198713999) (lf 13087522968) (lf 936846590034198564) (lf 113811198713999)) (node (lf 1369155862660481064) (lf 105565331324982) (lf 1369155862660481064) (lf 1369155862660481064)) (node (lf 1080978823360086160) (lf 9298276001523035996206) (lf 1080978823360086160) (lf 1080978823360086160)) (node (lf 136905641205941) (lf 130856849883192) (lf 136905641205941) (lf 136905641205941))) (node (node (lf 84122707067016) (lf 1135014320695902262) (lf 93465736511530) (lf 84122707067016)) (node (lf 93696104730989123407855638) (lf 1080959578684653614) (lf 93696104730989123407855638) (lf 93696104730989123407855638)) (node (lf 1728667) (lf 1144050653250650170) (lf 1728667) (lf 1728667)) (node (lf 139104597278908) (lf 1098992667415445512) (lf 139104597278908) (lf 139104597278908))) (node (node (lf 127005338427527) (lf 116558836924500) (lf 882803388063350834) (lf 127005338427527)) (node (lf 140200551768223) (lf 7822194198753371848744) (lf 140200551768223) (lf 140200551768223)) (node (lf 66528037642313) (lf 1004384090159480844) (lf 66528037642313) (lf 66528037642313)) (node (lf 3195179) (lf 114358604988428) (lf 3195179) (lf 3195179))))) (node (node (node (node (lf 1204359) (lf 3522869) (lf 6567779558648170446862) (lf 1204359)) (node (lf 31338833158153) (lf 954857688666898476) (lf 1098976173398786098) (lf 31338833158153)) (node (lf 55531042054213) (lf 864791195287994408) (lf 55531042054213) (lf 55531042054213)) (node (lf 136905372803273) (lf 950352989393338382) (lf 136905372803273) (lf 136905372803273))) (node (node (lf 7379454317793767399556) (lf 3260777) (lf 846758097833099284) (lf 7379454317793767399556)) (node (lf 34637904994347) (lf 116558836990036) (lf 34637904994347) (lf 34637904994347)) (node (lf 1495254455082893324) (lf 9150485875051465343020) (lf 1495254455082893324) (lf 1495254455082893324)) (node (lf 62129856946225) (lf 950367284923760682) (lf 62129856946225) (lf 62129856946225))) (node (node (lf 114358941221000) (lf 13087522874) (lf 9002866882067200196644) (lf 114358941221000)) (node (lf 33538661834789) (lf 1080976070956417100) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406036) (lf 1144019870549000244) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783987) (lf 1071984269629177960) (lf 17114783987) (lf 17114783987))) (node (node (lf 999903581552459926) (lf 138551552901244) (lf 9002866885365735079978) (lf 999903581552459926)) (node (lf 34638710399027) (lf 1116992773750194230) (lf 34638710399027) (lf 34638710399027)) (node (lf 1990885) (lf 1080980471687282772) (lf 1990885) (lf 1990885)) (node (lf 991345) (lf 8781316788803793485836) (lf 991345) (lf 991345)))) (node (node (node (lf 4630814725) (lf 3277119) (lf 6936777490517815869454) (lf 4630814725)) (node (lf 1400875) (lf 954862086713409588) (lf 127550597431352) (lf 1400875)) (node (lf 5302198343) (lf 9298059825442386935848) (lf 5302198343) (lf 5302198343)) (node (lf 16040943787) (lf 122605479067668) (lf 16040943787) (lf 16040943787))) (node (node (lf 5167489035) (lf 3252619) (lf 747687701318516772) (lf 5167489035)) (node (lf 61026049777679) (lf 94568201011244) (lf 61026049777679) (lf 61026049777679)) (node (lf 1504262753983479822) (lf 7822230230848925761582) (lf 1504262753983479822) (lf 1504262753983479822)) (node (lf 111830139851395719213236274) (lf 122608163455024) (lf 111830139851395719213236274) (lf 111830139851395719213236274))) (node (node (lf 10182981059645083369476) (lf 1144021519011135528) (lf 801731996895559718) (lf 10182981059645083369476)) (node (lf 93089501971846011145191444) (lf 774711505488019496) (lf 93089501971846011145191444) (lf 93089501971846011145191444)) (node (lf 2023647) (lf 918839889314283574) (lf 2023647) (lf 2023647)) (node (lf 1121531563521933528) (lf 6936723444023752441864) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 95119098552453) (lf 1144030866671910996) (lf 13959102512) (lf 95119098552453)) (node (lf 8389107771) (lf 139650862923902) (lf 8389107771) (lf 8389107771)) (node (lf 7315693605) (lf 9372062995410194464846) (lf 7315693605) (lf 7315693605)) (node (lf 3195149) (lf 7010510422517748121612) (lf 3195149) (lf 3195149)))) (node (node (node (lf 79187223900077411688054791) (lf 3457357) (lf 738671706507608084) (lf 79187223900077411688054791)) (node (lf 1417261) (lf 138548129792058) (lf 1044939574403203134) (lf 1417261)) (node (lf 128107132035271) (lf 8855220876281263800364) (lf 128107132035271) (lf 128107132035271)) (node (lf 69826572574799) (lf 1004407181514620964) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 918828891648401540) (lf 107214061830190) (lf 90163711967268) (lf 918828891648401540)) (node (lf 1071952929991475342) (lf 1135002773810544686) (lf 1071952929991475342) (lf 1071952929991475342)) (node (lf 132505178595533) (lf 927847088032170030) (lf 132505178595533) (lf 132505178595533)) (node (lf 112434676543674628493180980) (lf 950363986925699122) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10268893331) (lf 107214463778868) (lf 936853187238281254) (lf 10268893331)) (node (lf 1499191) (lf 918828892587393068) (lf 1499191) (lf 1499191)) (node (lf 1558312546783019034) (lf 112163071557690) (lf 1558312546783019034) (lf 1558312546783019034)) (node (lf 8389566573) (lf 1044909887320424456) (lf 8389566573) (lf 8389566573))) (node (node (lf 56628540203047) (lf 131951597060208) (lf 107759387836464) (lf 56628540203047)) (node (lf 69823216705583) (lf 1117024659587399792) (lf 69823216705583) (lf 69823216705583)) (node (lf 6912794663) (lf 950352988990685192) (lf 6912794663) (lf 6912794663)) (node (lf 3195173) (lf 846753699786522636) (lf 3195173) (lf 3195173)))) (node (node (node (lf 84122371432583) (lf 3424599) (lf 9002776801278559600660) (lf 84122371432583)) (node (lf 59926672416781) (lf 1117024658647875696) (lf 59926672416781) (lf 59926672416781)) (node (lf 1663051) (lf 9371765739143089799212) (lf 1663051) (lf 1663051)) (node (lf 132507191861423) (lf 1004407181648838694) (lf 132507191861423) (lf 132507191861423))) (node (node (lf 113811198828687) (lf 13087473722) (lf 9002812838871671652388) (lf 113811198828687)) (node (lf 32439284424723) (lf 12886147130) (lf 32439284424723) (lf 32439284424723)) (node (lf 679955) (lf 9150404814656219037748) (lf 679955) (lf 679955)) (node (lf 139104664330421) (lf 1099000917242314812) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 118757524684936) (lf 112163272884282) (lf 6936777505910978658346) (lf 118757524684936)) (node (lf 135801968418983) (lf 819754098831573044) (lf 135801968418983) (lf 135801968418983)) (node (lf 9224371956932425629850) (lf 954873085050912840) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 69826975227967) (lf 639588116121894924) (lf 69826975227967) (lf 69826975227967))) (node (node (lf 1035927981128999046) (lf 139648581107838) (lf 1098976173398360114) (lf 1035927981128999046)) (node (lf 1144019871287591070) (lf 9371720700947792756776) (lf 1144019871287591070) (lf 1144019871287591070)) (node (lf 108807751488355205487820840) (lf 950352989259120652) (lf 108807751488355205487820840) (lf 108807751488355205487820840)) (node (lf 3326251) (lf 7231970430594467725324) (lf 3326251) (lf 3326251)))))) (node (node (node (node (node (lf 155653) (lf 3178801) (lf 7231979437793722482700) (lf 155653)) (node (lf 22542605918217) (lf 105564391735336) (lf 7231979458684443410482) (lf 22542605918217)) (node (lf 12953567420) (lf 7379481348182792060968) (lf 12953567420) (lf 12953567420)) (node (lf 136905372803303) (lf 122604942196748) (lf 136905372803303) (lf 136905372803303))) (node (node (lf 92918464454789) (lf 3391835) (lf 882786895388868628) (lf 92918464454789)) (node (lf 90673421238059478307651596) (lf 1144052853481914492) (lf 90673421238059478307651596) (lf 90673421238059478307651596)) (node (lf 15772262603) (lf 1080958476085575724) (lf 15772262603) (lf 15772262603)) (node (lf 140203773452463) (lf 122606687453222) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842271574581174406) (lf 116561320018004) (lf 90167201693732) (lf 7600842271574581174406)) (node (lf 133602810945683) (lf 139648178307130) (lf 133602810945683) (lf 133602810945683)) (node (lf 1744981) (lf 1080962874132086836) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 122608298065982) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10671579275) (lf 139651063988282) (lf 846770192461004842) (lf 10671579275)) (node (lf 1107989974220161174) (lf 927840489888661556) (lf 1107989974220161174) (lf 1107989974220161174)) (node (lf 1827023) (lf 927853686309896268) (lf 1827023) (lf 1827023)) (node (lf 1148555360443678942) (lf 8559928838321111941132) (lf 1148555360443678942) (lf 1148555360443678942)))) (node (node (node (lf 873778601320824964) (lf 3178809) (lf 747675606690611214) (lf 873778601320824964)) (node (lf 57727649128457) (lf 810743600102408238) (lf 103361341259832) (lf 57727649128457)) (node (lf 117111747322053) (lf 1080956277062320168) (lf 117111747322053) (lf 117111747322053)) (node (lf 9150666052579048063144) (lf 1004407180038225934) (lf 9150666052579048063144) (lf 9150666052579048063144))) (node (node (lf 9597722763) (lf 3244397) (lf 1098959680723943444) (lf 9597722763)) (node (lf 61026184060967) (lf 774711505085366312) (lf 61026184060967) (lf 61026184060967)) (node (lf 121510062301325) (lf 9150539918246993887276) (lf 121510062301325) (lf 121510062301325)) (node (lf 62129722695729) (lf 1044951123436044330) (lf 62129722695729) (lf 62129722695729))) (node (node (lf 10134659219) (lf 131954482856048) (lf 6936741474914936373286) (lf 10134659219)) (node (lf 64324987412501) (lf 1144027565251346510) (lf 64324987412501) (lf 64324987412501)) (node (lf 974871) (lf 9150539922645040398388) (lf 974871) (lf 974871)) (node (lf 2039929) (lf 6936606350433440595976) (lf 2039929) (lf 2039929))) (node (node (lf 319523) (lf 1144024269602144328) (lf 9003083058147849257002) (lf 319523)) (node (lf 34638576115755) (lf 131951999451194) (lf 34638576115755) (lf 34638576115755)) (node (lf 1990891) (lf 1135039060378615920) (lf 1990891) (lf 1990891)) (node (lf 3285391) (lf 6567779557548658819084) (lf 3285391) (lf 3285391)))) (node (node (node (lf 10000375941) (lf 3227973) (lf 7010609502809062080526) (lf 10000375941)) (node (lf 90068884478223274941366282) (lf 100065222279222) (lf 936856487249608764) (lf 90068884478223274941366282)) (node (lf 13490512007) (lf 9298113868637915480104) (lf 13490512007) (lf 13490512007)) (node (lf 68727060930637) (lf 1004393987374891044) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 112709673787531) (lf 3187075) (lf 936839992964333604) (lf 112709673787531)) (node (lf 96218744414351) (lf 1116987275789402156) (lf 96218744414351) (lf 96218744414351)) (node (lf 114912858267791) (lf 819750793585803310) (lf 114912858267791) (lf 114912858267791)) (node (lf 16846315699) (lf 14161674288) (lf 16846315699) (lf 16846315699))) (node (node (lf 117108257235077) (lf 1080971124496269356) (lf 846767993437749286) (lf 117108257235077)) (node (lf 103915996995733) (lf 105564391850024) (lf 103915996995733) (lf 103915996995733)) (node (lf 9076798002143725928598) (lf 1135012671428460598) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8389615675) (lf 74770549178376) (lf 8389615675) (lf 8389615675))) (node (node (lf 99517413499013) (lf 1144050657881211000) (lf 855787287454646320) (lf 99517413499013)) (node (lf 106115557138605) (lf 1080976071359070284) (lf 106115557138605) (lf 106115557138605)) (node (lf 15638241477) (lf 9372062998708729348180) (lf 15638241477) (lf 15638241477)) (node (lf 3293455) (lf 765688905688498188) (lf 3293455) (lf 3293455)))) (node (node (node (lf 11208351879) (lf 3457359) (lf 8781388850795878055956) (lf 11208351879)) (node (lf 33538124898341) (lf 116561118625876) (lf 127557308350568) (lf 33538124898341)) (node (lf 128107668906181) (lf 864790096044785708) (lf 128107668906181) (lf 128107668906181)) (node (lf 69826438094895) (lf 122606553235492) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96216999387275) (lf 12886081571) (lf 90167201628196) (lf 96216999387275)) (node (lf 62125695688745) (lf 900818891721736244) (lf 62125695688745) (lf 62125695688745)) (node (lf 132505178579145) (lf 1144019870146347054) (lf 132505178579145) (lf 132505178579145)) (node (lf 139104664576213) (lf 116011093688376) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282159251) (lf 1144021519816441908) (lf 1071947978162143270) (lf 12282159251)) (node (lf 34638441930791) (lf 1135001674701570092) (lf 34638441930791) (lf 34638441930791)) (node (lf 1810587) (lf 138551351017530) (lf 1810587) (lf 1810587)) (node (lf 139105067245757) (lf 8781496930589865377800) (lf 139105067245757) (lf 139105067245757))) (node (node (lf 88859811120685952352403462) (lf 94568604368940) (lf 1071984262045827120) (lf 88859811120685952352403462)) (node (lf 140200686117047) (lf 1144052854421438588) (lf 140200686117047) (lf 140200686117047)) (node (lf 16040911047) (lf 116012436488200) (lf 16040911047) (lf 16040911047)) (node (lf 3162407) (lf 1071933684510490636) (lf 3162407) (lf 3162407))))) (node (node (node (node (lf 548875) (lf 3326257) (lf 1098955282677858316) (lf 548875)) (node (lf 57727649128487) (lf 783720902826508332) (lf 936856486578520114) (lf 57727649128487)) (node (lf 565315) (lf 9371729708147047514152) (lf 565315) (lf 565315)) (node (lf 128108608430249) (lf 1004410478438940684) (lf 128108608430249) (lf 128108608430249))) (node (node (lf 110511187435657) (lf 3318163) (lf 1098959680723877908) (lf 110511187435657)) (node (lf 103915460010125) (lf 98966650945588) (lf 103915460010125) (lf 103915460010125)) (node (lf 8634004080183119200394) (lf 918839888643194924) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 8855513644349823500462) (lf 122606955397162) (lf 8855513644349823500462) (lf 8855513644349823500462))) (node (node (lf 114908697059465) (lf 139651064201342) (lf 7231970443788607258660) (lf 114908697059465)) (node (lf 133052988022930) (lf 116561118691412) (lf 133052988022930) (lf 133052988022930)) (node (lf 1531287650685304852) (lf 900825490670551092) (lf 1531287650685304852) (lf 1531287650685304852)) (node (lf 7986896951) (lf 122608700719172) (lf 7986896951) (lf 7986896951))) (node (node (lf 499733) (lf 116561118134307) (lf 1098971775351849002) (lf 499733)) (node (lf 66524279136309) (lf 1135006072748081204) (lf 66524279136309) (lf 66524279136309)) (node (lf 876645) (lf 1135019269169315916) (lf 876645) (lf 876645)) (node (lf 9408965512754617893054) (lf 6272559594774731063308) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 2483101701) (lf 3391803) (lf 6936741461720796839950) (lf 2483101701)) (node (lf 128104447402121) (lf 1116988374764159022) (lf 1071961172301299768) (lf 128104447402121)) (node (lf 125908377247941) (lf 918839888374759464) (lf 125908377247941) (lf 125908377247941)) (node (lf 9150666052578913616040) (lf 122605076840462) (lf 9150666052578913616040) (lf 9150666052578913616040))) (node (node (lf 10403045515) (lf 3342703) (lf 9002857866071852417044) (lf 10403045515)) (node (lf 34637770743847) (lf 954855490180513832) (lf 34637770743847) (lf 34637770743847)) (node (lf 990906280989769868) (lf 9372026947921477763116) (lf 990906280989769868) (lf 990906280989769868)) (node (lf 132507124957392) (lf 1071979318270083114) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 12013756563) (lf 878296496611885096) (lf 801731996492890150) (lf 12013756563)) (node (lf 31339638464533) (lf 1144030863786229844) (lf 31339638464533) (lf 31339638464533)) (node (lf 1777863) (lf 9298239976024551850036) (lf 1777863) (lf 1777863)) (node (lf 8121032761) (lf 936830095480487944) (lf 8121032761) (lf 8121032761))) (node (node (lf 29140078370853) (lf 1135019269370642508) (lf 114361155076144) (lf 29140078370853)) (node (lf 94905178124558541550600218) (lf 109964048973896) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1876069) (lf 1144052856703139964) (lf 1876069) (lf 1876069)) (node (lf 3514795) (lf 738667311950757900) (lf 3514795) (lf 3514795)))) (node (node (node (lf 13221666949) (lf 3408201) (lf 846754802519474190) (lf 13221666949)) (node (lf 129204227498123) (lf 1116992772810670134) (lf 114361826639932) (lf 129204227498123)) (node (lf 1646665) (lf 9372026945722454507560) (lf 1646665) (lf 1646665)) (node (lf 110016824881924623630630988) (lf 122606552743972) (lf 110016824881924623630630988) (lf 110016824881924623630630988))) (node (node (lf 112711552868493) (lf 3359103) (lf 6567806592340562624548) (lf 112711552868493)) (node (lf 131403384971407) (lf 819750799894036526) (lf 131403384971407) (lf 131403384971407)) (node (lf 131405532684431) (lf 9371765740242601426990) (lf 131405532684431) (lf 131405532684431)) (node (lf 68727597867093) (lf 14966161456) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 954862087250813074) (lf 878300895061114926) (lf 1098969576328593446) (lf 954862087250813074)) (node (lf 134702322573461) (lf 1134999475678314536) (lf 134702322573461) (lf 134702322573461)) (node (lf 16711885001) (lf 9371900852629469298742) (lf 16711885001) (lf 16711885001)) (node (lf 17114833147) (lf 6936777487219280986120) (lf 17114833147) (lf 17114833147))) (node (node (lf 1026919682631073957) (lf 95667713343534) (lf 103361341259824) (lf 1026919682631073957)) (node (lf 105565801316524) (lf 1117005967889727566) (lf 105565801316524) (lf 105565801316524)) (node (lf 15369543845) (lf 9372081028500401651824) (lf 15369543845) (lf 15369543845)) (node (lf 3277077) (lf 7010528436916257636364) (lf 3277077) (lf 3277077)))) (node (node (node (lf 7305658333200028598407) (lf 3391829) (lf 6936723450620822208532) (lf 7305658333200028598407)) (node (lf 59927477723179) (lf 139650862809214) (lf 59927477723179) (lf 59927477723179)) (node (lf 128107668906121) (lf 8855247897879028072492) (lf 128107668906121) (lf 128107668906121)) (node (lf 132507192090831) (lf 950352991003951142) (lf 132507192090831) (lf 132507192090831))) (node (node (lf 113809185431687) (lf 136352529252472) (lf 6936777502612443775012) (lf 113809185431687)) (node (lf 11216124826914795126824) (lf 1116991673835913268) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 1080978823360118984) (lf 9150539919346505515054) (lf 1080978823360118984) (lf 1080978823360118984)) (node (lf 139104933028053) (lf 127558314950712) (lf 139104933028053) (lf 139104933028053))) (node (node (lf 6715326495144419672198) (lf 954870335600754742) (lf 855777391849898026) (lf 6715326495144419672198)) (node (lf 65424633258023) (lf 95668115292206) (lf 65424633258023) (lf 65424633258023)) (node (lf 1826971) (lf 1135023662652096570) (lf 1826971) (lf 1826971)) (node (lf 1139548161054572732) (lf 1044949471886901256) (lf 1139548161054572732) (lf 1139548161054572732))) (node (node (lf 127005875314855) (lf 10604380218) (lf 1099009158747635760) (lf 127005875314855)) (node (lf 105015642808479) (lf 864785697729773608) (lf 105015642808479) (lf 105015642808479)) (node (lf 9076870068535266164902) (lf 1071979315988381704) (lf 9076870068535266164902) (lf 9076870068535266164902)) (node (lf 3309863) (lf 8781451896792614846476) (lf 3309863) (lf 3309863))))) (node (node (node (node (lf 1204357) (lf 3391797) (lf 666610813934665742) (lf 1204357)) (node (lf 31339370061861) (lf 105564660170796) (lf 1044932977333436466) (lf 31339370061861)) (node (lf 1613893) (lf 8855247895680004816936) (lf 1613893) (lf 1613893)) (node (lf 136904835899593) (lf 1098994316951322636) (lf 136904835899593) (lf 136904835899593))) (node (node (lf 7379454313395251101828) (lf 3178857) (lf 936846588960456724) (lf 7379454313395251101828)) (node (lf 103365704188044) (lf 109961767223368) (lf 103365704188044) (lf 103365704188044)) (node (lf 59928551661581) (lf 1116998272247857196) (lf 59928551661581) (lf 59928551661581)) (node (lf 1974385) (lf 950362886877184042) (lf 1974385) (lf 1974385))) (node (node (lf 936828446616682632) (lf 107214464598068) (lf 9002857874867945439268) (lf 936828446616682632)) (node (lf 31339638579237) (lf 139650862874750) (lf 31339638579237) (lf 31339638579237)) (node (lf 134704470204565) (lf 1080969475765698612) (lf 134704470204565) (lf 134704470204565)) (node (lf 17114800375) (lf 14966980716) (lf 17114800375) (lf 17114800375))) (node (node (lf 105014032031887) (lf 136352327729187) (lf 846770195682263082) (lf 105014032031887)) (node (lf 11511308765289750364200) (lf 927841589400289334) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 106994141370981130044981282) (lf 1117005970171428942) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (node (lf 1040497) (lf 6936642381429482881036) (lf 1040497) (lf 1040497)))) (node (node (node (lf 4630618117) (lf 3522875) (lf 78072573722638) (lf 4630618117)) (node (lf 1044928033423917192) (lf 98965710651444) (lf 13959528504) (lf 1044928033423917192)) (node (lf 8412634141899923931268) (lf 1116998271979421736) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 7449960491) (lf 1004396185324437524) (lf 7449960491) (lf 7449960491))) (node (node (lf 13624500363) (lf 3228021) (lf 8781695095570539806740) (lf 13624500363)) (node (lf 61027123585067) (lf 1144006674530418728) (lf 61027123585067) (lf 61027123585067)) (node (lf 61028197556239) (lf 810743594331045934) (lf 61028197556239) (lf 61028197556239)) (node (lf 132507124957392) (lf 14160429104) (lf 132507124957392) (lf 132507124957392))) (node (node (lf 3556941829) (lf 1080971124227833896) (lf 1044926379994775590) (lf 3556941829)) (node (lf 64325524299813) (lf 1135043455740772472) (lf 64325524299813) (lf 64325524299813)) (node (lf 2023635) (lf 9372080995515052818484) (lf 2023635) (lf 2023635)) (node (lf 1121531563521933528) (lf 7010501413119470108680) (lf 1121531563521933528) (lf 1121531563521933528))) (node (node (lf 88255274414891845003001860) (lf 1080980471888609364) (lf 1098976173398310960) (lf 88255274414891845003001860)) (node (lf 4094124085) (lf 131954281529456) (lf 4094124085) (lf 4094124085)) (node (lf 7047258149) (lf 9371900864724097204300) (lf 7047258149) (lf 7047258149)) (node (lf 3293449) (lf 6567788564747913576460) (lf 3293449) (lf 3293449)))) (node (node (node (lf 1006706695) (lf 3375437) (lf 6272631656766815633428) (lf 1006706695)) (node (lf 1053937981860438154) (lf 116557896908858) (lf 9003056046445689634876) (lf 1053937981860438154)) (node (lf 1477237857281687560) (lf 6641611587432091074604) (lf 1477237857281687560) (lf 1477237857281687560)) (node (lf 110016824868412175078228012) (lf 122606552809508) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 7527046280383705464964) (lf 3506559) (lf 765702103854563364) (lf 7527046280383705464964)) (node (lf 131404458745999) (lf 954858788715397166) (lf 131404458745999) (lf 131404458745999)) (node (lf 8781650092566125265038) (lf 1144009971319914542) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 68727329169461) (lf 122607492333618) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 1237015) (lf 1080971124630487086) (lf 846767996659007526) (lf 1237015)) (node (lf 134702322458773) (lf 819749700785061932) (lf 134702322458773) (lf 134702322458773)) (node (lf 1007699) (lf 9372062982216054931510) (lf 1007699) (lf 1007699)) (node (lf 17114816747) (lf 846751500763332616) (lf 17114816747) (lf 17114816747))) (node (node (lf 1368103) (lf 12886147216) (lf 104460852903984) (lf 1368103)) (node (lf 1564735) (lf 1117009266424610900) (lf 1564735) (lf 1564735)) (node (lf 7047274535) (lf 1004380791356112904) (lf 7047274535) (lf 7047274535)) (node (lf 3490077) (lf 9002776796880513089548) (lf 3490077) (lf 3490077)))) (node (node (node (lf 9740205152082650513412) (lf 3539285) (lf 6567806583544469602324) (lf 9740205152082650513412)) (node (lf 59926672416805) (lf 1117009265485086804) (lf 59926672416805) (lf 59926672416805)) (node (lf 8560262138234951729288) (lf 7822239236948668891180) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 132507192058031) (lf 122606687027238) (lf 132507192058031) (lf 132507192058031))) (node (node (lf 96217938911371) (lf 107213927677996) (lf 8560090981101837107236) (lf 96217938911371)) (node (lf 1466419) (lf 1080963976328511542) (lf 1466419) (lf 1466419)) (node (lf 1080978823225868432) (lf 9372062977818008420398) (lf 1080978823225868432) (lf 1080978823225868432)) (node (lf 136905641074869) (lf 134155384815672) (lf 136905641074869) (lf 136905641074869))) (node (node (lf 972861642219094152) (lf 1144021519950659638) (lf 1071950177184907306) (lf 972861642219094152)) (node (lf 93696104730989123407757334) (lf 1116988375703683118) (lf 93696104730989123407757334) (lf 93696104730989123407757334)) (node (lf 2056395) (lf 1144052852273938490) (lf 2056395) (lf 2056395)) (node (lf 2089087) (lf 5460875833932270125068) (lf 2089087) (lf 2089087))) (node (node (lf 819750800968704134) (lf 131951999713392) (lf 114361155125298) (lf 819750800968704134)) (node (lf 864796144030826654) (lf 8855211866882985787432) (lf 864796144030826654) (lf 864796144030826654)) (node (lf 66528037642281) (lf 950349690724188172) (lf 66528037642281) (lf 66528037642281)) (node (lf 3244331) (lf 76973062160396) (lf 3244331) (lf 3244331))))) (node (node (node (node (lf 1597575) (lf 3359031) (lf 738668407972724750) (lf 1597575)) (node (lf 57728185999397) (lf 1080958478233501740) (lf 855787287454646328) (lf 57728185999397)) (node (lf 46734412128261) (lf 8855256902879259574312) (lf 46734412128261) (lf 46734412128261)) (node (lf 136905372803241) (lf 1004396184921784334) (lf 136905372803241) (lf 136905372803241))) (node (node (lf 1138699) (lf 3309929) (lf 855765297222058004) (lf 1138699)) (node (lf 26941189349391) (lf 131951999778928) (lf 26941189349391) (lf 26941189349391)) (node (lf 1495254455082844172) (lf 8855355984270085161004) (lf 1495254455082844172) (lf 1495254455082844172)) (node (lf 7584211049) (lf 1004410480452206634) (lf 7584211049) (lf 7584211049))) (node (node (lf 3422724115) (lf 13087801502) (lf 1098992669294493732) (lf 3422724115)) (node (lf 33538661834773) (lf 1135019266484961356) (lf 33538661834773) (lf 33538661834773)) (node (lf 9002984002601856041108) (lf 9298059832039456702516) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 16577880247) (lf 130856849883244) (lf 16577880247) (lf 16577880247))) (node (node (lf 999903581552459918) (lf 139651064529022) (lf 936856486041649194) (lf 999903581552459918)) (node (lf 34638710399019) (lf 1135007172259708982) (lf 34638710399019) (lf 34638710399019)) (node (lf 1876163) (lf 1117009268706312276) (lf 1876163) (lf 1876163)) (node (lf 3187075) (lf 9002677717688710758412) (lf 3187075) (lf 3187075)))) (node (node (node (lf 9463472261) (lf 3350935) (lf 8781451897892126474254) (lf 9463472261)) (node (lf 32438747504683) (lf 1080962876280012852) (lf 1071984262045827128) (lf 32438747504683)) (node (lf 6912811079) (lf 9150503887250951602216) (lf 6912811079) (lf 6912811079)) (node (lf 16846250155) (lf 1004410478975811604) (lf 16846250155) (lf 16846250155))) (node (node (lf 5167489029) (lf 3375481) (lf 6567788577942053109796) (lf 5167489029)) (node (lf 61027123585039) (lf 105564660236332) (lf 61027123585039) (lf 61027123585039)) (node (lf 1504262753983447054) (lf 8855247898978539700270) (lf 1504262753983447054) (lf 1504262753983447054)) (node (lf 16577896691) (lf 116011227922480) (lf 16577896691) (lf 16577896691))) (node (node (lf 99516071190675) (lf 878300894926897196) (lf 6936777503711955402790) (lf 99516071190675)) (node (lf 93091568025198314593337364) (lf 783718704742776872) (lf 93091568025198314593337364) (lf 93091568025198314593337364)) (node (lf 1826967) (lf 927847088569040950) (lf 1826967) (lf 1826967)) (node (lf 136905708339416) (lf 936839991085285384) (lf 136905708339416) (lf 136905708339416))) (node (node (lf 125905692598437) (lf 1117024662070427760) (lf 127550328602672) (lf 125905692598437)) (node (lf 4094074925) (lf 1117002669354844232) (lf 4094074925) (lf 4094074925)) (node (lf 7852564549) (lf 9150666041026793046100) (lf 7852564549) (lf 7852564549)) (node (lf 3293453) (lf 8560036924712169029644) (lf 3293453) (lf 3293453)))) (node (node (node (lf 9597689991) (lf 3490125) (lf 6936714443421567451156) (lf 9597689991)) (node (lf 26941055131685) (lf 139647641436218) (lf 8781695118660283990078) (lf 26941055131685)) (node (lf 114912455614601) (lf 9150368781461153497132) (lf 114912455614601) (lf 114912455614601)) (node (lf 69826572574767) (lf 1004410480049553444) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 1171471) (lf 98965710602275) (lf 846766893926055972) (lf 1171471)) (node (lf 1071961176664260750) (lf 1144009973065302062) (lf 1071961176664260750) (lf 1071961176664260750)) (node (lf 114912858316945) (lf 954868685796442158) (lf 114912858316945) (lf 114912858316945)) (node (lf 112434676557187076642734132) (lf 1004407182454145074) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10671562903) (lf 107215270084660) (lf 936856485773213734) (lf 10671562903)) (node (lf 34638441930803) (lf 927836091842150444) (lf 34638441930803) (lf 34638441930803)) (node (lf 1827037) (lf 113262583201850) (lf 1827037) (lf 1827037)) (node (lf 8389566525) (lf 7231970428395444469768) (lf 8389566525) (lf 8389566525))) (node (node (lf 88858040197222780681601030) (lf 136349643571320) (lf 127557308317744) (lf 88858040197222780681601030)) (node (lf 69823216672815) (lf 1135039058096914544) (lf 69823216672815) (lf 69823216672815)) (node (lf 16040927463) (lf 122604673695752) (lf 16040927463) (lf 16040927463)) (node (lf 3227941) (lf 855760899175481356) (lf 3227941) (lf 3227941)))) (node (node (node (lf 92918464454791) (lf 3473751) (lf 801722100888240148) (lf 92918464454791)) (node (lf 33538124849165) (lf 1135039057157390448) (lf 33538124849165) (lf 33538124849165)) (node (lf 5302231115) (lf 105564659466284) (lf 5302231115) (lf 5302231115)) (node (lf 140203773485263) (lf 950367284655325222) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 6420178585566483398790) (lf 12886147107) (lf 846766893926121508) (lf 6420178585566483398790)) (node (lf 92487031319406406334308386) (lf 116558433779770) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1745107) (lf 9297978767246163886132) (lf 1745107) (lf 1745107)) (node (lf 134705544077493) (lf 1004410481794383934) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 118757524668552) (lf 116561319460922) (lf 936846590436851754) (lf 118757524668552)) (node (lf 105015642742935) (lf 98966650175540) (lf 105015642742935) (lf 105015642742935)) (node (lf 14832804045) (lf 1080973874617516104) (lf 14832804045) (lf 14832804045)) (node (lf 14093884496544902529086) (lf 6567680478356856487948) (lf 14093884496544902529086) (lf 14093884496544902529086))) (node (node (lf 1035927981531652230) (lf 774711504548495400) (lf 7010609522600271380530) (lf 1035927981531652230)) (node (lf 1144019320927797406) (lf 6641611585233067819048) (lf 1144019320927797406) (lf 1144019320927797406)) (node (lf 108807456308923179341512744) (lf 1004396184787566604) (lf 108807456308923179341512744) (lf 108807456308923179341512744)) (node (lf 3375405) (lf 936852085981806604) (lf 3375405) (lf 3375405)))))) (node (node (node (node (node (lf 286725) (lf 3211569) (lf 8781505939988143390732) (lf 286725)) (node (lf 57727112241189) (lf 1116985076229275688) (lf 855781792983531570) (lf 57727112241189)) (node (lf 1581246) (lf 7600842277067709333544) (lf 1581246) (lf 1581246)) (node (lf 132506789404841) (lf 1004406080392364044) (lf 132506789404841) (lf 132506789404841))) (node (node (lf 92919001325701) (lf 3440987) (lf 1044916484390125588) (lf 92919001325701)) (node (lf 103915460059301) (lf 92369581178920) (lf 103915460059301) (lf 103915460059301)) (node (lf 13758980235) (lf 1116987273641410604) (lf 13758980235) (lf 13758980235)) (node (lf 140203773255855) (lf 1071979318001647654) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7600842271574514024582) (lf 131954482806896) (lf 1071946878650089508) (lf 7600842271574514024582)) (node (lf 100067639189650) (lf 109964048924744) (lf 100067639189650) (lf 100067639189650)) (node (lf 64327135043605) (lf 1116991671687921716) (lf 64327135043605) (lf 64327135043605)) (node (lf 9298276040562678857908) (lf 1099000917376532542) (lf 9298276040562678857908) (lf 9298276040562678857908))) (node (node (lf 86871821664394) (lf 109964250579016) (lf 114360618254378) (lf 86871821664394)) (node (lf 1107986125593821334) (lf 954862087652933684) (lf 1107986125593821334) (lf 1107986125593821334)) (node (lf 2089183) (lf 954875284074168396) (lf 2089183) (lf 2089183)) (node (lf 1148555360443547838) (lf 8781289767206029213708) (lf 1148555360443547838) (lf 1148555360443547838)))) (node (node (node (lf 1089541) (lf 3211577) (lf 6936723447322287325198) (lf 1089541)) (node (lf 57728185999369) (lf 105564794388526) (lf 1071960072789655608) (lf 57728185999369)) (node (lf 112713432342661) (lf 1116985074618155048) (lf 112713432342661) (lf 112713432342661)) (node (lf 8855486620552901755048) (lf 1004410478573158414) (lf 8855486620552901755048) (lf 8855486620552901755048))) (node (node (lf 10403029131) (lf 3342701) (lf 7010609506107596963860) (lf 10403029131)) (node (lf 34637904994319) (lf 810740302104395816) (lf 34637904994319) (lf 34637904994319)) (node (lf 990906280989769924) (lf 9371900847131911159852) (lf 990906280989769924) (lf 990906280989769924)) (node (lf 7584194609) (lf 116009886122026) (lf 7584194609) (lf 7584194609))) (node (node (lf 10403094675) (lf 136352529367160) (lf 7010528451209908797478) (lf 10403094675)) (node (lf 33538930286629) (lf 1080980469002928212) (lf 33538930286629) (lf 33538930286629)) (node (lf 1540295949250248726) (lf 9298113875234985246772) (lf 1540295949250248726) (lf 1540295949250248726)) (node (lf 8121131113) (lf 936825697433911304) (lf 8121131113) (lf 8121131113))) (node (node (lf 352291) (lf 954875284275494988) (lf 97860293378096) (lf 352291)) (node (lf 94902964506261946789871642) (lf 136350046027834) (lf 94902964506261946789871642) (lf 94902964506261946789871642)) (node (lf 1925315) (lf 1144046259633373296) (lf 1925315) (lf 1925315)) (node (lf 3293443) (lf 738667308461096972) (lf 3293443) (lf 3293443)))) (node (node (node (lf 11074117765) (lf 3260741) (lf 7231970431693979353102) (lf 11074117765)) (node (lf 90068884532266470469812234) (lf 105565331259446) (lf 8560172059089269456956) (lf 90068884532266470469812234)) (node (lf 15503843527) (lf 9371900844932887904296) (lf 15503843527) (lf 15503843527)) (node (lf 68727060930605) (lf 950352990869733412) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 112711552835723) (lf 3219847) (lf 8560036937906308562980) (lf 112711552835723)) (node (lf 131403384971431) (lf 1135001674298916908) (lf 131403384971431) (lf 131403384971431)) (node (lf 131405666967695) (lf 7822239238048180518958) (lf 131405666967695) (lf 131405666967695)) (node (lf 9224480056519836713138) (lf 14966980656) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 117110136316053) (lf 1116999921515298860) (lf 855775192826708006) (lf 117110136316053)) (node (lf 134702859460787) (lf 954855490583167016) (lf 134702859460787) (lf 134702859460787)) (node (lf 14564368585) (lf 1144019870683217974) (lf 14564368585) (lf 14564368585)) (node (lf 8523833403) (lf 846751500763267080) (lf 8523833403) (lf 8523833403))) (node (node (lf 125906229502117) (lf 1144052856904466556) (lf 882808885621522480) (lf 125906229502117)) (node (lf 139101174472885) (lf 1117004868378099788) (lf 139101174472885) (lf 139101174472885)) (node (lf 15638241445) (lf 9372081013107238862932) (lf 15638241445) (lf 15638241445)) (node (lf 3358995) (lf 6567806579146423091212) (lf 3358995) (lf 3358995)))) (node (node (node (lf 13355835527) (lf 3490127) (lf 9002749779680795328532) (lf 13355835527)) (node (lf 24741897609229) (lf 131954281414768) (lf 1071984268622545000) (lf 24741897609229)) (node (lf 128106595131529) (lf 7379508371979579588652) (lf 128106595131529) (lf 128106595131529)) (node (lf 110621361578709332567834670) (lf 1071979317867429924) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 113809185431691) (lf 12886081603) (lf 1071946878650023972) (lf 113809185431691)) (node (lf 62125695672361) (lf 927840489486008372) (lf 62125695672361) (lf 62125695672361)) (node (lf 114912724066449) (lf 9150485876150976970798) (lf 114912724066449) (lf 114912724066449)) (node (lf 139104664576181) (lf 122608163455032) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 10671546503) (lf 107215270101046) (lf 801734195516145706) (lf 10671546503)) (node (lf 31339772698647) (lf 1144008873956327468) (lf 31339772698647) (lf 31339772698647)) (node (lf 1827027) (lf 139650862661690) (lf 1827027) (lf 1827027)) (node (lf 139104664395965) (lf 9002857859474782650376) (lf 139104664395965) (lf 139104664395965))) (node (node (lf 100617059377319) (lf 95668115996718) (lf 1099005860212703280) (lf 100617059377319)) (node (lf 106115691307167) (lf 6641602578033813061672) (lf 106115691307167) (lf 106115691307167)) (node (lf 16040911015) (lf 122609506254856) (lf 16040911015) (lf 16040911015)) (node (lf 3211559) (lf 1098955282677366796) (lf 3211559) (lf 3211559))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3162419) (lf 6051198666989325418510) (lf 77978150488493595035746308)) (node (lf 31338833174537) (lf 810742500590780460) (lf 9002893911361545863218) (lf 31338833174537)) (node (lf 1614019) (lf 810740295796162600) (lf 1614019) (lf 1614019)) (node (lf 136905372803301) (lf 1044957718492545036) (lf 136905372803301) (lf 136905372803301))) (node (node (lf 110512261177481) (lf 3514795) (lf 801722101290909716) (lf 110512261177481)) (node (lf 103365704237220) (lf 100066162573366) (lf 103365704237220) (lf 103365704237220)) (node (lf 1679437) (lf 927847087897952300) (lf 1679437) (lf 1679437)) (node (lf 9372026984762365821102) (lf 950357389318963242) (lf 9372026984762365821102) (lf 9372026984762365821102))) (node (node (lf 114908697043081) (lf 107213659291688) (lf 936852087592419364) (lf 114908697043081)) (node (lf 133053122240658) (lf 131954281480304) (lf 133053122240658) (lf 133053122240658)) (node (lf 134704738771093) (lf 918839889180065844) (lf 134704738771093) (lf 134704738771093)) (node (lf 8523800631) (lf 1071979320014913604) (lf 8523800631) (lf 8523800631))) (node (node (lf 499725) (lf 116561118134339) (lf 7231970447087142141994) (lf 499725)) (node (lf 66524279136297) (lf 1144013272002838580) (lf 66524279136297) (lf 66524279136297)) (node (lf 876647) (lf 1144026468424073292) (lf 876647) (lf 876647)) (node (lf 8523849849) (lf 666609713886167052) (lf 8523849849) (lf 8523849849)))) (node (node (node (lf 4630585349) (lf 3440955) (lf 801718802353356814) (lf 4630585349)) (node (lf 128104447385737) (lf 1135002773273673774) (lf 1098982770468175928) (lf 128104447385737)) (node (lf 125908377182341) (lf 927847087629516840) (lf 125908377182341) (lf 125908377182341)) (node (lf 1925227) (lf 1071979316391034894) (lf 1925227) (lf 1925227))) (node (node (lf 11476787339) (lf 3482023) (lf 855765300309114900) (lf 11476787339)) (node (lf 25841409253391) (lf 1080956279747117096) (lf 25841409253391) (lf 25841409253391)) (node (lf 990904631520952460) (lf 9298276000423524368428) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 16175186152) (lf 1098994318964588586) (lf 16175186152) (lf 16175186152))) (node (node (lf 7748434236364146507923) (lf 878301994170105896) (lf 91263223595046) (lf 7748434236364146507923)) (node (lf 64325255864357) (lf 1117024659184746608) (lf 64325255864357) (lf 64325255864357)) (node (lf 2023641) (lf 9372026952319524274228) (lf 2023641) (lf 2023641)) (node (lf 13872496543863466164280) (lf 6567779555349635563528) (lf 13872496543863466164280) (lf 13872496543863466164280))) (node (node (lf 88253503491431971867082756) (lf 1117005970372755534) (lf 1044932977064558640) (lf 88253503491431971867082756)) (node (lf 94905178124557991190806554) (lf 112163072229452) (lf 94905178124557991190806554) (lf 94905178124557991190806554)) (node (lf 7315726437) (lf 9372062992111659581512) (lf 7315726437) (lf 7315726437)) (node (lf 3522823) (lf 8781388846397831544844) (lf 3522823) (lf 3522823)))) (node (node (node (lf 13221798021) (lf 3424585) (lf 8781496933888400261134) (lf 13221798021)) (node (lf 129204361715851) (lf 1135007171320184886) (lf 1098992670905106492) (lf 129204361715851)) (node (lf 57729259970569) (lf 9298275998224501112872) (lf 57729259970569) (lf 57729259970569)) (node (lf 110016824881924623630630956) (lf 950357388916310052) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 112711552835717) (lf 3383707) (lf 765702100364902436) (lf 112711552835717)) (node (lf 105015105872015) (lf 95667712639022) (lf 105015105872015) (lf 105015105872015)) (node (lf 8781650092566125297862) (lf 105564793684014) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 68727597867061) (lf 130856849883184) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 7822230218758660702340) (lf 107214061125678) (lf 7231970444888118886438) (lf 7822230218758660702340)) (node (lf 103915996881045) (lf 1144006674933071912) (lf 103915996881045) (lf 103915996881045)) (node (lf 14564270233) (lf 9150666024534118629430) (lf 14564270233) (lf 14564270233)) (node (lf 16980599027) (lf 7010564463514253410312) (lf 16980599027) (lf 16980599027))) (node (node (lf 1026915284316102788) (lf 98966248226868) (lf 1071960072789655600) (lf 1026915284316102788)) (node (lf 138551351550132) (lf 1135020366399242318) (lf 138551351550132) (lf 138551351550132)) (node (lf 1099005867796758692) (lf 9372081032898448162936) (lf 1099005867796758692) (lf 1099005867796758692)) (node (lf 3293461) (lf 7231889365801174908940) (lf 3293461) (lf 3293461)))) (node (node (node (lf 1122313) (lf 3424597) (lf 747678909252026388) (lf 1122313)) (node (lf 59926403964941) (lf 1117004867438575692) (lf 59926403964941) (lf 59926403964941)) (node (lf 8560262142083443769540) (lf 9150395803058917769260) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 132507192090799) (lf 1004396186532397094) (lf 132507192090799) (lf 132507192090799))) (node (node (lf 96217938927759) (lf 138551552508028) (lf 7010564478907416199204) (lf 96217938927759)) (node (lf 1369155862660497452) (lf 1135006072345428020) (lf 1369155862660497452) (lf 1369155862660497452)) (node (lf 941365585509941392) (lf 9371900848231422787630) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 139104933028021) (lf 14160855096) (lf 139104933028021) (lf 139104933028021))) (node (node (lf 84122774184073) (lf 1080971125167358006) (lf 882798990016774186) (lf 84122774184073)) (node (lf 93694038668630720082395158) (lf 105564794503214) (lf 93694038668630720082395158) (lf 93694038668630720082395158)) (node (lf 1728715) (lf 1144030862041055290) (lf 1728715) (lf 1728715)) (node (lf 139104999932092) (lf 114358336978952) (lf 139104999932092) (lf 139104999932092))) (node (node (lf 100617059360903) (lf 12886196368) (lf 846774590507515954) (lf 100617059360903)) (node (lf 140200551833775) (lf 7379472340983537303592) (lf 140200551833775) (lf 140200551833775)) (node (lf 1908841) (lf 1004380791624548364) (lf 1908841) (lf 1908841)) (node (lf 3326247) (lf 9002812825677532119052) (lf 3326247) (lf 3326247))))) (node (node (node (node (lf 1597573) (lf 3424565) (lf 8559955861018387841038) (lf 1597573)) (node (lf 26940786647049) (lf 900814493138354220) (lf 8781695112063214223410) (lf 26940786647049)) (node (lf 46734412161093) (lf 9150395800859894513704) (lf 46734412161093) (lf 46734412161093)) (node (lf 136904835899561) (lf 1099000914021089292) (lf 136904835899561) (lf 136904835899561))) (node (node (lf 7379454317793297612932) (lf 3211625) (lf 801722104780570644) (lf 7379454317793297612932)) (node (lf 1433647) (lf 112160790478924) (lf 1433647) (lf 1433647)) (node (lf 1495254455082893380) (lf 1135012670757371948) (lf 1495254455082893380) (lf 1495254455082893380)) (node (lf 62129856946281) (lf 950363986388828202) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 114358941237388) (lf 100066161877046) (lf 855774096402137124) (lf 114358941237388)) (node (lf 31339638579221) (lf 1080973871933161544) (lf 31339638579221) (lf 31339638579221)) (node (lf 9003002018649834406084) (lf 1116998272784728116) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 16712130791) (lf 130856850686062) (lf 16712130791) (lf 16712130791))) (node (node (lf 105014031999119) (lf 136352327729219) (lf 8781496949281563050026) (lf 105014031999119)) (node (lf 11511308765289750364200) (lf 954863187164561462) (lf 11511308765289750364200) (lf 11511308765289750364200)) (node (lf 1892581) (lf 1135020368680943694) (lf 1892581) (lf 1892581)) (node (lf 1024121) (lf 7010429357724455305228) (lf 1024121) (lf 1024121)))) (node (node (node (lf 2483200005) (lf 3178813) (lf 1098956382188994574) (lf 2483200005)) (node (lf 127554691580040) (lf 105565197041716) (lf 130855843250232) (lf 127554691580040)) (node (lf 8412670170696942895236) (lf 1135012670488936488) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 16846282987) (lf 116008409235476) (lf 16846282987) (lf 16846282987))) (node (node (lf 7453250302387237781643) (lf 3277173) (lf 1071938082557493268) (lf 7453250302387237781643)) (node (lf 61026049810447) (lf 810742501127651372) (lf 61026049810447) (lf 61026049810447)) (node (lf 1504262753983479878) (lf 864790096179003438) (lf 1504262753983479878) (lf 1504262753983479878)) (node (lf 16175136976) (lf 14965735472) (lf 16175136976) (lf 16175136976))) (node (node (lf 5704425477) (lf 1116999921246863400) (lf 91266713255974) (lf 5704425477)) (node (lf 64325524299797) (lf 1144050654995529848) (lf 64325524299797) (lf 64325524299797)) (node (lf 1728663) (lf 105565330554934) (lf 1728663) (lf 1728663)) (node (lf 136905708437736) (lf 747672308155727880) (lf 136905708437736) (lf 136905708437736))) (node (node (lf 88255274414894044026257412) (lf 1117009268907638868) (lf 103358120001584) (lf 88255274414894044026257412)) (node (lf 4094124077) (lf 136352328040568) (lf 4094124077) (lf 4094124077)) (node (lf 7852630117) (lf 9372062994310682837068) (lf 7852630117) (lf 7852630117)) (node (lf 3326217) (lf 747674507715854348) (lf 3326217) (lf 3326217)))) (node (node (node (lf 2617319431) (lf 3391821) (lf 738671705970737172) (lf 2617319431)) (node (lf 128654404575370) (lf 131951059927098) (lf 1071960072790048828) (lf 128654404575370)) (node (lf 1477237857281671176) (lf 6715398563727063498796) (lf 1477237857281671176) (lf 1477237857281671176)) (node (lf 110016824881924623227781164) (lf 1004406082002976804) (lf 110016824881924623227781164) (lf 110016824881924623227781164))) (node (node (lf 918828891648401546) (lf 13087522960) (lf 9002776810074652622884) (lf 918828891648401546)) (node (lf 855780147877691534) (lf 1080959578282000430) (lf 855780147877691534) (lf 855780147877691534)) (node (lf 8781650092016033906830) (lf 900825490267897902) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 112434676557187077582389300) (lf 846774592051052594) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 3691175955) (lf 1135014320159031342) (lf 8781496947082539794470) (lf 3691175955)) (node (lf 846776247694688404) (lf 94568603664428) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 1007691) (lf 9372080996614564446262) (lf 1007691) (lf 1007691)) (node (lf 1144052860663513322) (lf 855758700152291336) (lf 1144052860663513322) (lf 1144052860663513322))) (node (node (lf 30239724216359) (lf 112160387760204) (lf 1071961172301299760) (lf 30239724216359)) (node (lf 34638576148527) (lf 1135023664934125652) (lf 34638576148527) (lf 34638576148527)) (node (lf 7449927719) (lf 1004392885984198664) (lf 7449927719) (lf 7449927719)) (node (lf 3522845) (lf 801717702841729036) (lf 3522845) (lf 3522845)))) (node (node (node (lf 1188989886728839174) (lf 3359063) (lf 765693304271880212) (lf 1188989886728839174)) (node (lf 33538393350157) (lf 1135023663994601556) (lf 33538393350157) (lf 33538393350157)) (node (lf 8560262142083443769480) (lf 8855256905078282829868) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 140203907735759) (lf 950362886608748582) (lf 140203907735759) (lf 140203907735759))) (node (node (lf 113810124955787) (lf 107214464548916) (lf 801730900873592868) (lf 113810124955787)) (node (lf 32439284441139) (lf 1135007171857055798) (lf 32439284441139) (lf 32439284441139)) (node (lf 1728595) (lf 9372080992216517935150) (lf 1728595) (lf 1728595)) (node (lf 139104664461525) (lf 1004407183125233724) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 118757524684948) (lf 13087801402) (lf 1098971775351783466) (lf 118757524684948)) (node (lf 105015642841255) (lf 1135002774213197870) (lf 105015642841255) (lf 105015642841255)) (node (lf 1663131) (lf 918844288031883336) (lf 1663131) (lf 1663131)) (node (lf 8523800687) (lf 6051171644292049518604) (lf 8523800687) (lf 8523800687))) (node (node (lf 1035927981531660455) (lf 136350046224504) (lf 97863783088178) (lf 1035927981531660455)) (node (lf 1144019871287656622) (lf 9150359772062875484200) (lf 1144019871287656622) (lf 1144019871287656622)) (node (lf 62129453998121) (lf 1004392886252634124) (lf 62129453998121) (lf 62129453998121)) (node (lf 3260715) (lf 1071933684510556172) (lf 3260715) (lf 3260715))))) (node (node (node (node (lf 1204363) (lf 3408183) (lf 6936714440123032567822) (lf 1204363)) (node (lf 57727112224777) (lf 1116987275252531244) (lf 882808885621522488) (lf 57727112224777)) (node (lf 97926681079912863791333380) (lf 9150404808059149271080) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 132506789159081) (lf 122605076348942) (lf 132506789159081) (lf 132506789159081))) (node (node (lf 1006739467) (lf 3342697) (lf 882786895388934164) (lf 1006739467)) (node (lf 61026184060971) (lf 136350046290040) (lf 61026184060971) (lf 61026184060971)) (node (lf 114912724082829) (lf 9150503889449974857772) (lf 114912724082829) (lf 114912724082829)) (node (lf 62129856913457) (lf 114360618475562) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 3422740499) (lf 109964250300488) (lf 1098968476817391652) (lf 3422740499)) (node (lf 64325524299827) (lf 1144026465739718732) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002017000365523092) (lf 9150503893848021368884) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 17114783975) (lf 134154579509356) (lf 17114783975) (lf 17114783975))) (node (node (lf 999903581552427150) (lf 954873085252239432) (lf 882798992701292586) (lf 999903581552427150)) (node (lf 34638710399003) (lf 1144014371514466358) (lf 34638710399003) (lf 34638710399003)) (node (lf 1925351) (lf 1135023667215827028) (lf 1925351) (lf 1925351)) (node (lf 3219847) (lf 6125057699778824273932) (lf 3219847) (lf 3219847)))) (node (node (node (lf 10000343173) (lf 3547567) (lf 9002812826777043746830) (lf 10000343173)) (node (lf 32438747488267) (lf 1116991673299042356) (lf 130849266565176) (lf 32438747488267)) (node (lf 4899528711) (lf 9298077839840896450600) (lf 4899528711) (lf 4899528711)) (node (lf 15772246187) (lf 116008409726996) (lf 15772246187) (lf 15772246187))) (node (node (lf 5167751181) (lf 3408249) (lf 747687701855387684) (lf 5167751181)) (node (lf 91277957943850287122169870) (lf 918828892184739884) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 131405666967755) (lf 9150395804158429397038) (lf 131405666967755) (lf 131405666967755)) (node (lf 16846332147) (lf 122608297689136) (lf 16846332147) (lf 16846332147))) (node (node (lf 117108257235091) (lf 107215270019116) (lf 7010564480006927826982) (lf 117108257235091)) (node (lf 93091568025196665124454420) (lf 810740302507049000) (lf 93091568025196665124454420) (lf 93091568025196665124454420)) (node (lf 2023623) (lf 954868686333313078) (lf 2023623) (lf 2023623)) (node (lf 136905574121688) (lf 8560036922513145774088) (lf 136905574121688) (lf 136905574121688))) (node (node (lf 99517145063557) (lf 1135039060579942512) (lf 7248216112) (lf 99517145063557)) (node (lf 8389107765) (lf 1135017067864358984) (lf 8389107765) (lf 8389107765)) (node (lf 7852564517) (lf 9298239993616737894484) (lf 7852564517) (lf 7852564517)) (node (lf 3162383) (lf 747674511205515276) (lf 3162383) (lf 3162383)))) (node (node (node (lf 10134560903) (lf 3359055) (lf 7010501419716539875348) (lf 10134560903)) (node (lf 33538393350187) (lf 109964048859208) (lf 1098982770468552766) (lf 33538393350187)) (node (lf 128106595147913) (lf 9371729710346070769708) (lf 128106595147913) (lf 128106595147913)) (node (lf 62129856700463) (lf 122609506484260) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 43433863536651) (lf 107214464483380) (lf 855774093315014692) (lf 43433863536651)) (node (lf 1071961176664227982) (lf 819754098428919860) (lf 1071961176664227982) (lf 1071961176664227982)) (node (lf 132505178595529) (lf 1080969475363045422) (lf 132505178595529) (lf 132505178595529)) (node (lf 139104933028083) (lf 1004410480989077554) (lf 139104933028083) (lf 139104933028083))) (node (node (lf 10268893319) (lf 954870335466537012) (lf 8560172046994641551398) (lf 10268893319)) (node (lf 31339772796967) (lf 954857689606422572) (lf 31339772796967) (lf 31339772796967)) (node (lf 1810643) (lf 116561118134330) (lf 1810643) (lf 1810643)) (node (lf 8389500989) (lf 936852085713371144) (lf 8389500989) (lf 8389500989))) (node (node (lf 88859811120685952419553314) (lf 138548666826876) (lf 13959528496) (lf 88859811120685952419553314)) (node (lf 1432179320012849198) (lf 1144046257351671920) (lf 1432179320012849198) (lf 1432179320012849198)) (node (lf 16577798375) (lf 122604673761288) (lf 16577798375) (lf 16577798375)) (node (lf 3260709) (lf 882782497342357516) (lf 3260709) (lf 3260709)))) (node (node (node (lf 92919001325703) (lf 3490135) (lf 81367618945044) (lf 92919001325703)) (node (lf 59927477723173) (lf 1144046256412147824) (lf 59927477723173) (lf 59927477723173)) (node (lf 7181295691) (lf 900814488306401324) (lf 7181295691) (lf 7181295691)) (node (lf 140203773485231) (lf 1004410480183771174) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 7600770206283894702214) (lf 12886147139) (lf 855774093315080228) (lf 7600770206283894702214)) (node (lf 92487031301390908245950482) (lf 131951596798010) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1728707) (lf 9371765743541136310324) (lf 1728707) (lf 1728707)) (node (lf 9298276040563618513076) (lf 122609506697278) (lf 9298276040563618513076) (lf 9298276040563618513076))) (node (node (lf 1269787) (lf 131954482479162) (lf 801734199408476202) (lf 1269787)) (node (lf 135802505322663) (lf 105565197156404) (lf 135802505322663) (lf 135802505322663)) (node (lf 16980353237) (lf 1117002671636545608) (lf 16980353237) (lf 16980353237)) (node (lf 140204578889919) (lf 639588116658765836) (lf 140204578889919) (lf 140204578889919))) (node (node (lf 1384489) (lf 783718703803252776) (lf 936852088531943474) (lf 1384489)) (node (lf 12953567420) (lf 6715398561528040243240) (lf 12953567420) (lf 12953567420)) (node (lf 108807751456828358694338600) (lf 122604942131212) (lf 108807751456828358694338600) (lf 108807751456828358694338600)) (node (lf 3506477) (lf 8560136003903971360780) (lf 3506477) (lf 3506477)))))))
set_option maxRecDepth 524288 in
private def p36882 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x125412292dd258507261d285cb1ee60724793828d261907261d2825b048e4be47a18f490b8e3db47b786a50b963dcc95981c90b5a165c188932b1ed6103496380350142125432888a1114a1e743d187f1108a091421182970c5a141428381f91e5a229e00d8150874b091c1888f490396011c7b79335260d091e18882471eb24cb47a892c51ee60cc498542479eb23dbc1238f5106220e947b9833125b63cb21d2c8a71e86096c1238f5126123d7c1468f27014218cc0ff92c706223d243608309262e09143f8879d100a4c5497e42479eb20c647b983171e5a4b1c12d88a7048e3d0c1d18f5f051a3c9c0508f6f0c663d641d28f69037606f40ff83111e9237946f39329261e08ac7b685af0d4a194445088a30f3a1e7c3f88897048a0a5c14e829f1e563dc403285e725020df41bf931f264e1c0c39e855102a54c9e7b68f490d6e16a42d28f6f0d4a1a2c1f2872d1b121804255844d086d4c3e7a186330c5a09143f8879d100a4bf2453c2871ebe4c249938f508f571eac4535309a61e04a4984530f86224c3a98ed33105d54b2e46287e4a58f0c440d381a91e863d447ac92c7050e3d7c194832b1e5a4b2c7b952c783523d4418892c726173cb4025812926394be6960930726163dca123c3111e924be4123825b03964cde0238f6f266b09ec7935309a6123cb2123c31125f24cac7b5840d1ede4b047b985b725664c1c9858f43266a0744013804700963c9c79680a1092a4b0c96e8246a66b4be49608f73260e4c2c7a192b31ede16dc188932b1ed63d242cd85c71eda1a9499a8f27051a3d7c18f83370ec23d44796928524e2228498b879d0fe24c0a99ac0a1092a4ae4123532b809e17340e85307a5823dcc18881cb00964c1c79652b3a5823dcc7b783110c5e18c43198f711e864c2c96a81cb1ed6004c02382551e4e12ac166849525654c2e143930ca5833dbc18885cb039a07440138047009e012c7938f6b1e5a4c94960863326154c9699a8f6ea5833dbc2dc8495081a194445287a3108a4b02985d30b1e854be67a481ff25f23d449958f59264a4cb47a1825b26063dbc3f8879d100a0bac99ac6a71e914cce24788a10ca14cc640481df0fd31e8c3f44c9d83a617347b58f6f1e923c9c2558495193a4aca997c04703a54cae97c8f512656096c7ac932d86220c5c18c8f2d26463dca995d2f91ea20c447a493271e8618b41158f591eda0c4c18b83191ebe3cb47b9804b0b96074c1468f271ede02842d786a50c66091c3f8879d11421944994c48f092a4a7c7b553279eb24c961888313062e0c647af8f2d1ee60a1c991c04b2643172c0e9531f8a1e14542a28473099b104403384cd0bca112a98ec1d32637166c186530da61a3d7a98cc63304854c0e12d9302a62f3d0c98b8f48a5f34be4796831125b54c5e316829b06ee3da296dc129060e012c96d531584563db435282eaa61f4b24987531385d64c463f288c510094c3e7b9930d86563d6297cd2f91e864b1c985c2871ebe4c261948f58a58f0c44963530786623d62982c5cb0d82074c00a830aa5ff1b0437f52f9a5f24bfc7ac530384864c063198f6ea5ff06f412d823b03fe0c447a4832906623d7c7b9828d0d823c9c7b780a10c66091c3f8879d100a225445092fd04563db42d786a50c9e19443ac848f092a1bfc7b5872525ce113430052fd83fe3d2431692fb8d4e0baa97ccf5906623dcc18892c4a5ef231c3f952f58b3e0952979c39d074a3d441a18f5ea5e3095431d8f70a5df4b7441b52ed901e4bae4628824a5d30d0c95b52e7881e013c2e68434a5cb14142838f6b25c7103c02785cd086d1f3e2a4851c8f531ea43e752e19e4e4b7e0c88f2ca5bb23143f852db82a2052c96cc1610a9605ea258c00b05fd12ae258856109551ef644687bca5af22ec42252d5809e17340e752d3808e0342968c8a50fbb22ec3ee52cf8b7600dc0db52cd8c7e02d412b52cb82524b26360830ca58f3d6418b83311ea23dcc962c5cb0d820c3400a81d2993b02bc2f781d30b3209547b782cd0d4a1ac464e52c390824b0609c8422a57f0a8c15292bd9e563dc405792bb8c76095295cc6510fe2231445052b7860e0c2400a859b03a54ad611583511eda3dcc34f85b10ba617ea959c11514314ac624a8d8a820b069c02c82af03c1040e081801902094abe360834b0e054ab61c78af2a557015c2ea81e0a55308dc11885c70c454a9e05a857a90a322bc428462d9e7a3d2414c8f428c5718b42cb862aa52316149484465858e4a9222cc46508b21512952c63b0d193b067618ec10a8938267048e0b0a894a8e2d28258a5074a0c0d092a1830a009223ccfd905463eda239c4790a5a11ca94fc40f0a2a172421c529d8c7218dc2bd529b8a9e05e294cc54f02f5180e465886c8c03180c2c58600a52f061405b529588fa126246ac5870a8a1dfc2bd486791aa12dc3d6c7ad10cd4a4e2c2844309061364268529188861352947c483094d3cde79b8f4504223d2a348c63b04b11a3e348859f0d1d4a3639083faa51715440bd528983020ed41d5417d8c7e15ea0b9c17d0a6205ca943c0b304ad4a16319864ea507058c0c181a0a5030b4c0fe527f8b86188a93ec2f706e549ee29f852f012211d293ccf711ede1a6c7a45277814e02ac2bd52758b3249ce02581d2a4e304a4185526f834606ca936c04501a5) (ReplayFast.packedGroup 6 0x23747ac8007048e07fc7a4930b015202bc08a8f2b054e28343268f3d04560b1c35a530b997a1e743f2930b11ba095a985cf59048e07fc7a4863b1ee21ac4154822b1e7a06941b285d703bd4bc615492f0997b201465e8007048e07fc7a480af1e560a9c1744cbd900a001c12381ff1e9232f431d8f7124f24afe15482ea997b201412388dd000e07fc7a48255052e0ba2512c8dd144a32f42e381d3008e4b0c16682c91ed249e495f52c3800e072408a8a0ea57f091c65e822b1e7a289414b8f59000e07fc9878f48997b289446e8007048e07247a48f6d046e0b1c64ecf710d3e4c2a512c8dd000e091c0e492bf1e7a08ac7b68a2504aa18ec93c930a944b23740038c9c91bb091c0e48f49051206e446e8cbd003202bc795930d022a3cf45128a37054e4b0c7b481fd07c627a265ec8dd1e920a247b782470372072498a8f3d04563db43528cbd022a28f434886b0997b3d247b78247262a3cf41158f6d0d4a072414481b911ba01943488f710d6232f468a82a91ed24c7c2cf81fd07c64c7298fc8dd04b14c7608d80fca62b237412381b90d224c5217ec1a506be0bf298acf4903923dc493c82a50d6632f246ecf491eb2001c12381ff052e237416682c5059249e479e8f69261f0bac988864c91bb0a5c7a48f590512091c0dc800703fe0724795811511ba0ba4402879d0fca4ad479e822b058e49e43588a3ca56b0a5c32680591ed24ad40f04c9d802602a464e530da57e0a240e48f491e5604541518a24a57f001c0e48f49257e3152985c6b118d94c1e9738f6a800f3d240038f6f04c63d0c2cc825b04f63c9c977c0a904ad001e7a480071ebe09e47b752b58bae0b2c7b8464d852e06941b281df03ba175c02c8f71059a3caa018c69f0bf5001e12d8f4925823cb43268005000e009c01881d31e4e3dbc1318f4306a23dcc1a18f510d723d6412381ff03923d2405482570c7649e4128829705e220143ce880f05fe0d741af8f6905863cf2326c25b25823cb47a48f6f04f6098c7938f43008e02a40e9864d01b11f2e31e857a8c9b123c1a18f51023a0d447b986b903523dbc2db8f590152091c0ff81c91e921f2c12b862f0c763dc493c8251052e0bc4402880710121e743cf87a3101e228c44c82ff0c9a0d7c36692b51e791f2e054824703fe07247a482570c7649e412882970f960bc2970c8bb11491f2e08e88070f3e1f2c09d52dfa6220bc2960c04b069e074a959c79d101e0bfa123cf49048e096c9599337039d4ace123825b25aa3dac20681c91e9216b42e58f6f1ee609ec13182791e4e3d0c7af80471a0602a41a783431e5a3d4406c85070072123c3e48422947323144074247848e3d6245cc57509591ea63d488b88ee7204445d87f48ed71dac2b187728873103c21c48b780d615123dcc5dd0c4d091e1238f270f72063c7af47cf8bba18921d2c8ab116d091e3dc8f5f074a3dcc0e480470f9e0a247a182471ede069c3b08a3903a24acc79683491ea20e8c98192ef07854ace3dc818d1ebd379e3278de585d64be44514a399ede07247a485c7038e3db435282230d6e30523e7cf49039e171c7b68f6f0d4a088c35b8bf48f730e947b98f491bca28e41a78f2d1eb21ee4023828d039e4b542e38f6b1eda141c111872b17e61f3c5fb47b994720d0c7a8834f1e5a0e947b981c91e4e00c43dc92d51ed610342de85070f92108c24a8f6e908f004c12b47cd8bce0b440fc47c9823a211c3d287cd02751ee651c834f1e5a00c41a18f51023a06a40e48287038a071c7a182471ede18cc05082450fe21e743dc87c90182123c24a8f6b081e10e4282813a94730e947b981c91e924cac7b585bd1472171c7b68f6f0d4a340c79384ab092a31a41438f43048e32e2681c047051a072a65cc633034e028424a8de694730e947b9932b1ed616f420681cd03a20a1c146802700963d0c1238f271ede3cb40d380a10c661254283824508461fc44628840874b172c1d28a391ebe0d4414381cc94730e9495982891e4e28e496f8f271ede07249958f6b095612546814a39874a4acc1448f271ede172c0e48cb925824cac0e88f6b0956005424a92c91ea20e6c7b482c9022a28e2960cf4906963d647a8839b1ed20b2416181151e7a08241af8a0107c2281265cd2e1074a4acc99282891e924c1c057869104b23dc42cf93091e7a06942eb8cb906963d647a8820925824c7265ccf271ede07249958f6b0956125465c530980ca07e2983cf270392045451292df86aa4b7a97ec7bb25f3231c40352e1874a3d2414b92db1e7a4b0c0fc801900ca1a4479582ab1ee14b6e14b8f49054a0a8c7b88f2b258f02bc34852c3852e3d242cf85e704b23dc405782ab1e554b061ad835f1e7a07d40fb80190b3e0962959c5cb039a073c1aa804725c10e962e583a5039a073c1aa8351008e3cb47af81911e4d0e961238f43034e3d2499292b31ebe0e9498192b98fe21e7440282eea5673d0c7b78633264a091c0d38351051a4cac7938f6b014212542dc8de7a57209121d2cf430b960ec41d182931ea2011c1a581d0848f3d0c7a4862d053a091c0328f2a848f3d0c7a482970c5a0a7c0fc85e71ee1072612383a504b607249608f7283930c4412381c903a2012c79680471e4e009c00a83a504b64cac7b5840d258e16f419283371ea23d7c1838287262e3d0c7b792b30142)) (q (ReplayFast.packedGroup 6 0x6c187479d8032007c0fe85a1061d1b660d185bf066a06c2326c6310c9d10862e18626848f013428a8150839301ac0fd400d809a4a7a003cf49048e07fc003864d1e86069c210822b1eda00340e486d91ebe1e747b4839d144a4c0a3cecf49048e108436c8f5f039200340dc822b1eda19347a1800703fe3dbc31986a50b5e379c1758761100a3dcc3ce87f10f763d441bb879f8d820c2239fc2d103f91b660e48247001a10841158f6d0c9a3d0c0d3800703fe3d241468f6f1e4e18cc35280a1048a18b63f8879d0487201417541c9801a091c210822b1eda3d643268f43000e07fc0e48a0d06b64c5c3d18f5104860e8c1208f5f051a3dbc79385af0c5a0e5441388290f3e1e94451889b0ca218042478495089a4c1a316c247084208ac7b6872d1eb1090e3268f431e920a6c7b48247141a00340dc81c91a020f8c5be400d8c9a3d0c9808247084208ac7b6800d0ba63dc41218f5f0c5a20dc62b834b18c63da2121c2430f463daa121c00d0b22162c123842104563db47ac864d1e86069c0ff81c906860d3c1a88f511e5a3dcc08e872b048628341ad87a305fe203c3ce889511661b643004243848e10847ac822b1eda0d447b9872b06863d4400685d31ee2001c1218f6905a2317439bc7370a5e1cfa121c2471eb219347a181a7000e07fc0e492f306ba090c1ca92eb0fe100363268f431e9233047af8c9d1ed20a6c62a8343001a3d4262ac24708423d647a48c9d1ed219347a1829b000e072462a81e718c20d7495b8f50993b33047af84211e563d4464e87a3141a0d6c7b5864d1e86069c0e4834f06a23cb47b9811d0d724acc79e4f6b8842091c115800703921adc6364c9d884233047af8f2b1ea2091c1158f6d000e07247a4800d18aa0b4464e400d848e10841158f6d0c9a3d0c0d38007069e0d447968f730d7216c479e879d0fe22244122800d0b293cf612384211eb208ac7b6872b0b6207fc0e48895116617fc36cc6d9089a4b92795c37725d13306123842104563db47ac800703fe3d24316883706963dcc2d8872b18ae3da41bb8a0d18c63dc434f82eb0bf6202444cc8bb1131318e2108377141a091c7ac822b1eda3dcc395800705a2179c62e81fd00360c3c3618736941b10843268f43141a3d2262bc62d0c9a3d0c7a4829b25e6315a41bc64d1e863d441d1883698af091c7a4842104563db43268f43034e001c0ff8243144b1fc43ce8805263a0baa41bc247084208ac00387a30d6e32123d1d31f084118b63268f43000e07243168f510746318a316cf49048e10843268f43034e001c0e487a31ed20a6c1ce8c550486079c3f893050f3a3dcc41b862c8f4710843268f43000e07247a487a306ee283614f829d1ee23cac46ec5e700ca4a023ddc64d1e86069c9819279074602847af828d1e4d18b63ae83c288431084326862d1e7a3d0c003824703fe3d247b786330f751e8e3d18c648f7728940d387e50fe2078400482448f4731541f092b68963231c3dd44219eb219343168f3d0b1e175c7b8842109620d6c1af83651ea23da446e87f10f3a1e8a46ec247037219347a181a7000e072412280a101460c247938f2b0d820a3416a8f731ebe3dbc3b0876b198112c61238f3d0c9a18b47a181a7000e07fc7a484b1001207743f2879d1ede201497d48418b4a0c32258c64d0c5a3d0c0d3824703fe001c2c782450fe21e7441288dd1eb1108679e85d71ee217442c9858f0b16091c11b85c71eb219343168f43034e001c0ff81c91e9228340138047009e012c0df8f2725863dac7968c5501420b5425882451ed23d443f883650f3a2014412884105d60e5434a87252552113421085050a0e4abc7b94a0d941a091c11b85c703a63cf42eb8f710b1e19343168f43034e001c95a8243048a4bcc0518f691e560b5462c8c5707c62d4295acf59141a091c0ff81c90fe21e744128392941b19343168f59048e08dc2e3858f1e7a175c7b881d306be3d441a183651ed23d0c0d380070f461e743f8824501463cac16a840918b11e8e7a482470c9a18b400381ff141912c6326862d1e7a3d0c0d38007048e07fc0e4858f0b2209143f987f50f3e1e8c7ac87e710220d7c25881dca4f319347a181a7000e4c041224c778fea1fa40824a258f3a283640282e891bb07241c9464d91ba001c7a4864d1ed2289479e82c318ee02a405781151e5628341558f71197b18ec1294c778c9a3da45128f3d058631da512c64d1ed2289446e8f59000e091c0ff8f49197a0d7c7a8834306963d7c96d8f73256a094412b82cb0c5e3dbc93c85b70ec2379a95acf59197a0d7c7a892db06b6069446e8007048e07fc7a4801f015e0c3c79585a504a60ba498892b4997b19347b488dd000e3d2465e80a9015e045479582a3141a28541f08a10997b06943268f691eb2001c12381ff1e9231dc14b82cb05923cac95a87e50f3a201493c82ea98ef2374128464d91ba3d6412381ff1e9232f43ce87e518ee3cf40d282a106ca19340ef81dd0bae016495e4c77a6164c3c63b80a9015e4c3263bc8dd000e091c7a4931f18ee4c540f392f0a63f091c1158f6d1e924c763528f6ea62b316c0f38c76a61f091c1158f6d26160f5451288dd1eb2001c7a4835d1ea20d0c7b786a50802324a986c24704563db446e80071e923cac08a82a7141a2874163869f1ee14c2e65e879d0fca) (q (ReplayFast.packedGroup 6 0x217a45ec08d02f5217e3a69389191e4e1c64a8f4318e61c2c496838f02ba162449f8c8b0bf210ec9c584e9191a11f445e88cf10be12e425b80dd0cb206643c28183030a14bc9a4817a917b22f4425872f08a21b2420b876d19220f34906c54b24194e2e3a69389191e32547a18c730e1624b41c7938d27153d0e2c483f11e854e2e3a69389191e322c21d8c95125a17e49c58659096e217c46788bd0e5e1b243b4538d927e11ec23e8c8d095a129c975876901960f3437d86f9086d4e2e496874d0b121e143c487210e3e0fcc6398c5903ee075c8a453898b1219dc07887850a7e13529c3c15d0b12325449685650b0215fc0cd8199191a32441f883f301ba03a40788c7303ea3164647838f03ae4e1c64584eb22914e1e23e85f9082e10ec22884b926de212a9c2c0cb0049142e27c850aa7071e4c64a537f82ba4dfa9c0c47d09354dfe2c483d507b6067c0778c58a6fb10ec22a533f8a924cfa9bdc73d0bc215129bcc7150e711e9e007888d0f4d483637d920c8a3713f42bf851aa6ef02342758118a66f110c99b53758a9e023408d8119014a0364024804508e24dce2a08174a6e3223c439536f919e217a9b6c03d01a14dae38a92f926d31cd499492b2a6cb161c9b2533f89fa4cfa9b3c4f902721b4c286531d89fa4c727b4c4fd1ed14d9633c8788a6c714c42a18738a6c31c5c3028734a6bf183c357535d8a8a1cd430d844aa04b448481282b72271145e2c08768885310a428b535b8b0e1c543c3533f8dda4cfa906c4fd0afe4832401c15d0b1206640bd817701c6200a79bd135044e3cda401c13d2691200641f8802829322bc4004141829205040125359890615ea9abc6e50b550e0e0a1802487030e042a18382a6ab1c845f3535382c24d462a5817697cf161c5f3534f898e040a9a6c08d25314d2e30188bea693020c03d8024a68f153c0bb534586e64d0e1d5881f2683232c416533989f2105c284527d882e4a5240ec8cf10392fee33f8bf690ef233c43b852697ef1c6c38f85aa8a37152c28d4865915e21925f6c4e909592f9e3a6878696771bec2bf876c925b24b459d4aa58e160e3493e49fd878e1022496c92d0a622fb42978be7266a2fea496cbed17ce2fec1f58589125a2a944fe815d0336067c7b5818301d20094041817a97cf2f9c3c98bf6a57b0bdc944520d828e146a5fcd2770049135627184d497eb1c6439c4bf38c1e16ac5f8c7510ed12f9e5f38aa497df171c0e64beb8b120f8c5f4805d033d2fa62c483e3260a3dac0c1802497cf2cec5f48be717f12fa699c879117f52f9e95e85510e721c645f6854302f605dc38987370bbe14ec4fe808d17de2fa495e873726722fec496879517ea183c2d584090ea20f1c3b48beb17ce49c42b2857f0b020bdc0cc8bf308622fc4086841724194cfe2bf851aa67b166431348219186208299dc7170e2616aa45ac8bb11694ce695e87150e72154455253378cee133a99ac58707d61e1c2bc819aa6631d543a985aaa65b01140a5801f01b14ca628087530d8d4c9e15b91cea64b13f42be851aa63f13f428d531d884a145a98bc4fd0a2d4c5609483068137161c1f986790f15026604c801101354ace30792b2a61f19fc34285aaa61b1b8c37985aaa5f31c542c386df0dd61d3498652bd96762fb497c8bfb257a0fac201530d8f0a4c2e33586710b554c1e2a88176a60b16241f1816903354c0e2a8929ea5f32a945f692f917e62cec2a8892d0b1205740bb817b028a04fc4fe807b004a4c060c280e303314be65f5930117ce1d1c95e86c902724be444788331676100c1ea83e325120bdc5f453018dde1e445fc52f989f221cc28652f38a9a186c39e48cd919e2332978c61b0d6d4bae2c0876ea5d3186c35a52bda57a2fcc37686f507a54b9617b833ca5b7115c436c86d1196213295ec4f90d924af428692e516754af696d8bed257a2fec282886b119e20ac59d8aa50aa205741d8817702f60d4c01f8be702a2049c0cd83d507c62fac5f481810e8e0bdc1d552e582622a9495dc55125754b6e2c48b3a90df230c43752c39196234295ec7150b0e4af45fc86ef0eca0f343c383eb16754af63ac83d306a62a942a88b3b257705740bb52b58bba1e12959c7150b0e18142d587550cd61e1294fc16102ed4a0627e86f1253a16aa93cc6df0dd616aa3e8c8cb0fa13dce0b0872107093dc638a8f6f8dea3db62a487389ed706140cd41b3807606ca7b4c57d084a14627acc0a91ea30b1c95d45eb8bd617a42a24f498c761a2a7a1c7210f0d07262f581c89e7b1694096830c9e5b167c795c06103f13c9e02280d89983092c2d54c9d808a49dc0684c638b861892630c5c508b218a262ec0a90516095a62bc2e918ab4be43ed480f86ca175c40748258bc6209206dc0b30af5035e06b801301b528962a68544941b15440bc482580ca07f23f2c1a3104a20a446288ab0fca1f7c0ef81dd0b1600040da48b38b921bfa36bc7290dad226e31a82b7014609123f9c059055e068c3f981e10b16163c0d887bb106d1fce0d187e50fce231446387d90fe606c42c68836907322ac41c434d82520d349644395834616d439681b1072a209e3ed88c7104d20de05182af0489203e0d182030572077a3f8c40d092a108a3ddd2dd0fb11e9696587d88cab18cc32a464d8d2e1932222c44500491e8e2cf85a503fa) (ReplayFast.packedGroup 6 0x19fc93c53f180c208ca9f7c53f09ad4fb61f8819aa5b7105c96d850aa7d7012421a53e98a86066a9f3c6d50a194f960b4872107e20e129f1c575095d1e3639083f10f194f8600d814aa7bf456c2bd53dd8a7e1cf29edc04501a14f6624284a6a7af1c7418186c690a3149c4288454a77b007c0a5445788ae21b6436850882cb05949de53d597ee1e12265d29d099612329e9c44309a14f4624384a8a79f10ec25c53cd808610ca9e5c08f0c3e046c08c847300924f2605280d8917705ac45d53c7882e142c24b93c590b621c29e1c3f327594e4620b93910a154f060938198a77f058c01253bd860204ba383c5c908691c06383859b0e014eee93793b998aa0bca9cac47d09714e0e0b1812ea66f179c0fe5319a53a1a32980c7dd24dd220e3a687888f4f1e9c44152cf8e421e1a955c5c508694a0e0f382dea503079c1c44cb98c76095a5f9c04f0b9a074a5f5c67717d31d343c248cf88fa12da465c04d0869070624184d0837f07040df8438918f1c6439d48c5807e010c28c48c380c61512460c42d262d22ee0b28024916318145f948af8dc24a02456c54b260122ae2a8939691534e249c148a382d22fa244fc16917d51f2618c87c8872b08741ca48938b124a0a448c26f19710cde19b9394911f137c99b44d58b0a13520d9c5c1036519362d7864c906f069441b47f18b721fc2446c213255520fe0d39318883f068c96741dd834a077217fc1a905fd07860d281e083cb06940f241df834a077a122c1a704891036206841e8847103421141b1834606c20dbc1a3036d143627c850c8a1313e428441b5834606d20d7c1a3035d016e41f805a906b20fc41a481b907e206a43fc88f10fd1ebe44787ae8fab223c3ea400f9176003a3d9c8bb0f65210e46388428fb7231c3ed488b918e228a42dc8af10b51aee46186ba8f8f230c3e348899186230240bc8c3102d21ee465887a90af232c42b48159196205243ec8cf10f9048e46781229057233c415483d907a22b2443c83d113d212641e88488f8b22343e247b5911a1ed241dc8ab107520a645588288b2b23142ca4885918a22a23dfc8c50f7d1aee45886ba8b2b22442ca4883912616522adc88b0ab52206443855a90ff22242ad487d9106156a43dc8850ab5149e43e852690f3220429347c790f6149a3d7c87f0a4d1e8643c852682471f1c091405b8f5e016a007c7a1001d4ede2ea81e3834a078a9dac2530b4a09449d9c01f06194c762a3857d26394ec60ae819a885315fc21452b58b0e4ad29c7c551271d3dae2c48f6a9137069c44d52af8b964aba962c34b258911962f384648863103c2184437881e10da363c5010d8d04be281812e8a3f13f428f451989fa146228ec4fd0a391236209848c8867103c2194435881e10d2268c58509a1112e208844a89a7161426944cf8b0a133a26bc58509ad1e362c3878c8f0b161c3c247898b0e1e229d7c1612515067e2c4819e833316240cc419b8b12066a3c3c5870f0d1e2e2c3878aa75b1d349ad535587ca4d52994c71b26514eae0ad8174a7531ce439b93610e262fca9d3c7550ea619c4959930d0e6d06862c481a0a74b120c25653a38a9a186c39a53a1a5c200920cec589033910a627e86f708514ad638f92b4a73f1bdc372930aa73b177c314539b8a8605da9ccc585088615129cac331067243f2961d2c30bee152449f8abd142a2d640ae92e1260305dc0bd813f26914b862c493008bef4e542fb48458ca24b844225395957a28545ac9393811a21ce0ae92988bef4b0c2fb8551157917de2fb8c9090bb223c42e45f78bee325c4398799192531f62e3862690e72af464592c30bee21cc4964c7382c205e2439cc97127e1e4464c8715272e31944398b590716057439c8c7302ee0d341f88f7290e724fc64b879119324e5c63281390e2a4e541df84f90a1a21cc4478819067a4e4c2f7938f18fa0bdc63953978e2a1ce439e86e325654e4e64b8a1507a231f41dd9392a72b1b2439c539389f2488427484e3191a323c20b843b0a124e464368450a6974d2c39740e381c603a4012533d8a8211da961c5f7192e1e5c64a515b8ea21d3c2d54ec989ba129a427c8c3109d3b16377876a98b31d342c08c588faf20fc3eb4e718e9a0fcc9b24c59a5d61da41e688bd8dce1be49854811917620422fbc5f71579217e37787388bef4b0c3a6885f26b6456c5ac85870e2a1e147a183f3142a05742a888bd125a31cc62c81d719260b9464585f71d8a39c42a285e509860724346933d226939c62b98ec91ce220940cc4ec59d8a44cc0e48544a58732648ad8795192520b6961882ca2b7217c49f915b0aa21c5497c8738a2b7217c50a915b16b14e3e38c873ca70f1d1c1ec92bca6ff1bbc39b515b82ba456c046928aa2b724fc9c38c8f02ba16242a88c8b0876456c38c928b0e7a4c0c39c807b0106181437786ed089605442818544a2b731f464c937f0e8e24fc639870f22b613a4646847d271e3164332886790ce1df29c7c15d0b1203bc0cc8183030a4d240ba938d9e4e04428adcc7318fa32649bf815d0b1224fc496938b18b20fdc0eb819f22b603a40fa538b82ba16240778119033201ec041818325414e1e0ae858901e206640c1818526924a2a42fcabd10be2d629c1c5870cee1e143c4853f0e420fd407984d490bf32543cd93831932324c50a815d269a)))) (q (q (ReplayFast.packedGroup 6 0x269e4d38024a96b150c3c287870bce0b441be81fca1431b041855061a0c24284880832123e9505e2d394b5282e1a220cbc197080d530e01e810929854256196831721b141868309095065a43ca830c315062e4182a8ed51d065a0c5c87b551da20a0c848fb551b8a9215fc3769316aa3319cc22384ceaa2f10b425353df8b024f7aa8ac4670b8a010c21b5513824e02b4012551182d20f8c0cf550f8a96020c0a28174aa1b3f6c86e82812399542e129825901520a5217ec6b905f9542602185c508ce10d2a83d23523761a9491955058512011c06c550395da0e2c5585501871e075c8a554ff8afe160421c54fd8b921daaa1cc63b287153ee33b84ef0d6d53e6094830ea9ef008400b80d8a9eb0d7c1ca54f38e5a3fc2a78c5cb03990d063698340a9df515c31254ed808e072aa75c0a9197153a631d8c5ca9cf0b1c65e4341a6ce04e443a881b0681537e11e94dea23f435c88f826321d153967d8911f04f643a2a71c2e322d95386043807f0049537e17090caa9bb06b417090baa91b2e2ca468b9aa9b35364a6e91b104ba43daa6ec26304d24362a6dc01f02a153668bf916704ea433284cc1ad071643aa847d08f213243ec1989058a1330cbc1969098a11f47ec847833921d5535ea6b8fa504ba3f5aa6bc26704c24362a6ac02317ed534e7e3916704e64332a68c04502a1533e00b8bf6a99b02fc0c954cb8afe1bdc3b44d319a621e4469954c9810a046aa63c3eb01c5531602494c3814a034aa60c0a901a552fe27794bd8d6e131c35754bb8096147aa5ccb8b0e162deaa5bc04b009e1462a5ac5a30b4e1a3230cc4db0c3152ce9cf86b2a95f4c5ca57931ea9634c7c98b8129295f01340a54c95a2b632520b3c54102ce134424580249ed3151c7b454ad84aa18ec359486787ba219aa55c04500921462433c665087611f443340e3a922038c950d491033e06740b392a081d72fdc3c540e581ca03ac01254a9810a01f401246b5814a040230cc67709061ad426786070c2614fc30c4bfb8f0e2fec3c454a789be19dc35a54a58b360c22a51c5fd110e1f8aa50c4170876326494a88590e4f213c3938450a93f10ec9c88451109a215ca4ec18b2529526e08c8111094613aca0f54998a62150423a5497894e15d428b54958f6201ca076c44901da1342a49c5a50e05518e0479462a923060c0b1819aa91f1e4459b548d85ee2e9a9c1c4eb02354dc60c19382a5cb14349b892e4a9174d9c09c83b505ee519aa44caf705ee2c0aa43c5fd00e622763da889ca79713ac9e5530185e616ec9808808a90b060c2bd5483898e13c2a40c0a928ff00f4069547d88fa12eaa3dc5750f114efe0b393bea8f303bc0ce547787ce03bc0cf54758a5e14c499a547387d61e1aa38c6590f0951be1f3819ea8db19e43574851887621429a5d34b0a1921e641a8878a8d712342bd54698a1a519e9b8833ca8cb0b3412854638c3e13ac2394b918f2e1e4c6ba4b6d84ba09d4138919484cb099413491cc96d72db45b583db17212db6a3083d916d951861eb83dd1755517e0798118a8bb11f49c886a3278d116e234845b0a89516e2f085df0a894b961d992e4a8b3456ca2bc5c30ed551563cd8bdea8a703c40cc54518f361e4c697544f8b12161c1fe544d882e142aa25c41719314dc69b88818a5ef4bdc40354498df21daaa23c6790f15511638c92f2a887181439b41538b02129a0a6c153002a0532a20c54d0c3611ba9d3c7150f0e4e9c3c5543f8bc607f2a1ec3e1080150ee1f593ac9943136c3594c9f99421e4c64f543981520952a1bc043087150d6209857aa8671e4465854318cee133aa17c6170e6d50b638c937907ca1cf43c3878b0de650a62ee9330a847150c0d054218bba170c2d54619a6621e12306c60d0c3216aa0f4c1e90461505e1f48786a82b188439e541387ca4cc43c346838d0619f42d553f58e160e3439753c582724e429c4c18501ee0662961c44b0a89326694a93c50a11325e24384ae992b1afc37f4c9382be0252648c57f0dda505a647c0a501a1110e22184ce991b05840bd4c8ba5c222b25acd15b0ed12af60b0929a8937155c24d45f7957a17dc2a592c316b20574a10817a98cb0b349524a1580fe057c506493f811a05ca2fbcabd127e4fd46499423282a325c2fb8a150ac61d443a68c990f263254a0794170e2e49e262cc6770f0928566488c8b0bee50a464a8793193204c449f8c650a1a21ac50a936f16b24e24647843b18b232349c89413285717bc3574c5989d231643594c659922322c2fb9429192a04c455e86c90da61c9c3948c650286145c6468433082e4e44918843b191e138c50a5429957a24fc30e940f28361cdc38b927924ea502c50a542788fa21f2a0acc93282a2af2a11d4231579509627486b6a84717dc0b9942181162852a0fc049086550762bb84aca83718749bf54198b9210daa0bc551275150563cb8791192a326438a940f2585504e32c8677191e504621d88cea81f1544a06c61d0e79502e0458238a81303b401254078c3a1cda07ac0f501f20092947c4db251d500e38a873c9927324ca01879b192950160458172a807285455e855116b205749fe85f6a8031d349ffc7150f094ff6045817aa6e714b49b953fb8c2e16aa2e6c5cd08714fe62a1817aa7ef05740bd53f5957a153c2fb809102f605745ac53f38d0a) (ReplayFast.packedGroup 6 0x16d470785c11c1a00b401b8dd30c9a37ca330c0590576202a25ac5870b120fea1cdce0707360a3a1ffc3ff1d9e0b4416a8e730fe6387a1ffc2970c6a226c1228e1f00120b3c1d0c80b1ce50e6e1cd8ebf0006096c1888ecd0b7606c43ec92cb07420a5c16482c30596387c7398ecf00b2202a1d0cecd1d7e513c188835b0b7606c43ef882925010e7e34c875f0c9d0e6e41f800304b60c446ff8ebb1d9a16ec0d887d90fbe4b2c4148f0d073639cc1cf83651d6d0e7e14b81df03ba175c02c8ecf059a387a1cdcebb04b60c4476685bb03621f6496587df10523c343f187ab034616142c38589058e0b147678e1f07fe079c97b839b17a20f645ca439b896a374475d83d504b6161c2c4866707420e6c1cf86310b120f643bd86610cb6245c2ca864f0ec21aec44052f78b0e16243bc8baa87ff0f542c483ff16893c36054858704b21a442cf85a51d9e3c3473992611c3e0af4a9d92f7003607ac1878b6b1d660e6c66a52f7862207f41ad928187263ada786c5850b12175c15c81e100a601640838e1e907f381c14746b19bd639047908f0d0c9b1454a8a424380b20782001ce071bee090c001864d107e399c7268e491cca18cc14b825b0b0e162414783c50796397c34a82eb100a4b7412280a31c320b543588bba9cbf1a9c72ec5871b4e2cf63c88da4907f20fc3268b3d0cb216142c482dd05b20294032954501fd2cf63268e491c9a2cf41678e190146096c3509524967b096c3268e4d052e161c2c48e450bae0fe4350835b110b4c4c0ef464d9c9220fc72688851cce161c2c483fb1cb60a7c31a87790c992216726883f1c9216142c385890bba1a4c147862f07960fec72d829b0c9a1e44671480b8bae0782326c25b0c9a4bdc05195451c3119362c285890206386414e88848007381c121864d0006393441f8e490b0e162440583fb1cb5202e14d8ce48007000c3268e07048639242c385891776202ca9f40038c9a090c7038003167a161c5364b3d9cba3924aa3880b878a398412d880a8007381c6fb82430c9a397414b8e611c92096c7268e650c661a941768809100a1ecc96e8245000600240518071167a386272ed547281639242c2858902063864442829d1c9922162c3858916f1193670382430c9a22125b5c5870b122daa442c83f1c92161c2c483fb1c9a396c14d8b6e907f0f14147464d9c0e090c3268e64901708cc72683ff059e0b4470c8e6701461a7ca92464d852e3984724825b0622161c2c4864d1cae0f1472686a50d620fe41ad8e5507260bac414880a8d63396c14b853b0a7a1624175880525ba20fc1ec8b4525022e4a326c3b1051d090e7038df704b60a2c72b8e651c9a090c442824b1cbe399473085af1c9a1a9412582970516395c12d858505d6202440388990fd2222ca8f954d1cce1ac431885d30ca217f4247844d09de03240878dd7089e397421a864d0b921d84735554d852e0b341638e191c8a01642ea81e0aa3f399435282eb101222642d7951f0f2617eaa8fc5850b0e17442e986891ccd397e72f8e45058e0b0c73387791cb5397e14b85850b0e547c70c954d1cce177434486951cbe162c2c7875f1bcd553634d85d71cbd547e14b80a90b0a16241668e670d36175c17588090fd20784029805701fe2cf60848dd6910b393473280a904b616142c488852a92399c34d8b3d1c8a0a942eb8e5f1c32041c029951e9cbf0164a8f4b3daa92399c726858924c238641558b3d24c238641168e5e945b1e4c5164e5faa92399c72682ab051614f4295817b08122b42442c25b110a498470c954b2a9a553c72f9551821e08e2aa7ce611cce174c72682ab1cca18c42d786a50b0a397c1758809100e226444585fd0ca2113424784eeaa9b393473382ab2a75552e2c285872a9922167328e4d1cc21a9412d85850a7a162429588851c32040c084823502f654fa442ce451cc2548c72642439c0e3934732825b0b0a161c44295470486498470c954b1cce553631d85e70d25552e2c3858905562de2121ce4d1c8a08ccaa48e670c621a6c1528242aa9316142c3863b0bba1a4aaa3c5870b122d3aaa2c10b1cbd22167038df71c9a3994145853b0b0e14f42c488851cce0b2c1638e5b1c8a0e2472a8365173d22162c38589052e096c318869b048639141618667880a2eea121c5d70cce221412155438e7a1ce4302930caa7b221c3f74e1180ba03fa703c1b92a7e06e42b5853d0b1215742958e07076205dc1aa953d1c2e38443b887611699381e29e852b1c0e05daaa0c1772a7d381e1a78e072a7b06e4a9e953f8b122a1aa9ec1b90a7a1624295817b027a243c4f180c3269154ee2c48b3ca5ef4bdc17455398b122d12a9bc5e7261154d601981aea4c316142c492609d5b0a5c2c2858905360a9c7568e2f24c302bc032810686e30dc47768eb7043239528ecc38f237946962a8873c9d970ca4196911486e30dc4765821d1c990dc610a82231cc10ad61b891d922ee0ad48f6437186e2498414f919a86e30a6c15491a486df0dc4292836eaa67086410f8f44aa6315342a88096aa5f00b4937552d8b7654a49688650aa57174ca51c5b5294654a6019926eaa4f118c97355258c6a0a7c17692f7a5ee0912a91c0592a454bf697e80c0aa471754a90c2a32a3f0bb498881e09093162c2c786508f6f21243db547987ce51e225dc65f0975)) (q (ReplayFast.packedGroup 6 0x393472a8209044239143bd8dd6901707fc1008215042e39d43bd8dde8fe7080c10d81ff06e239cc3bd8ddc8f7f07dc0fa85e300c237a23ddc06103e91dee030875d8bc607e235dc6bb1df61d6c77c46bb8ebe1d7479046b19d761d74769439f8ad615743b74003873e000c20446678f221e4c62743a18f2231421cfd5390a7a16242958a9327fa27ba1cdc53d0a565502126c1f9048700742d541418b0e16241fd853b0b0e14f42c483f9059e0e1a081c3d9174102762c48b6e8007000c29e852b03720d3caa04003813a0f14001853b0b1214ac0c58e3106a6395473587390e522eda04ec09d000606ac05c8290813b0274188825b000654d43ec87bf259606ac1e281030282090c76782ad1ce6093470f82c524c10ab602b880a848705040378243059a387c126c09f00aa0382121d53b2a92552c11a41418b0a161c2c4829707f63afca3081411d9e18ec349954b0ba237647394141852e0af415c8e1f24c239ca081c31104b6000ca9a87db100e20fc156409d8622096c00195350fb6201c0d583c501720e6c08182910486050404e809f25f6161c2c4829707f61ac43488e25055238ba121c7db100e09341cf82431bc60a5c15486911bd9090e3ed88070fb24b2c12d82ed0d42090c6f6439f84b6161c2c483fb05960a5c6f686a105d909362c38589015e09246ea83fb073e378a0a0c003017206ac1cd83c500660c4412d95350fc21ef414881030fb6201c2c38589028209241fd80c1091e12541d0839f1dfe3bf4231824c873f0a9c1cf424d8b12161c1e2824907f6096c2c28e1109da0a9c77e950904990e8605785851c52389ca848463049a13b20a0c3112a6a1f843de803301820c44a9a87db100e123c24a81411e1254240218f130d4a0e8422684350b32096414b82ec874354aca518f170baa1a441638e80828312542478141089a11ac2318f0b0d4a54aca518f0f0baa1a441638e7e82831614276869505e5040e00180330622096ca9a87e10f7a0e6c08187d92596161429c853b0a7a14ac6ee8e8d0742030424784951d8e3b04a84846309da13bc0c5824d081e010c2198e390282051c03e953e849b16142c38013049a092421a85970c9b1a4c35743a1813a002404f8e1f0d620a5c16682c507423b3a232c3db17750ffe2f381f887370ab476642b386ca077a156c31104b6000ca9a81ab078a02e414887db100e1f64965825b055a3c7423285870b120a5c1fd954b1e0a0a8474242ad84b6161c2c486a105da0a5c15483fb1e09040e0d580b91ba1000e12d83110b0e1624703800302060f14156839b05161aec3ec92cb25ba0acc1ff864d1bd63aa478286d907f638b43f9889b1d0a0b4478e43ff9d1a0ffc75f464d84b61aec3ed88070516374c97d42b386221aec3ed88070566193433392fb1d51199e18886bb0fb6201c3ec92dd0cce1b6497d8dea8ccf199c97d8e2c8d77068c0d981af0ef606c2333c3110fe616142c386bb113618bc2c6863303623c7474287db0bce201c70786888c9b37747668e8d0db216ec3198e1f03621eec35d42b39ba6377474686d90566387a1cdc25b1bfe19343ec87db2596201c6e88dfd1c16199c1cd8e129c17096c70584651c25382e12d86a105e5374611d82908d770acc0518244855b1aec6ff86bb0622000c12d802d035e1f6496e92cb02060f142c2858905163b3474683ff1d7e382c1598297055a387c6e88e729c1718cc188802d035e1f843da87d925ba09146fcc00900e10ffe2c3858907fe0fea35dc3110006096c01681af0fb6201c3ec92cb02060f1470386bb05220ba46e9c5850b0e162414b83fb1bf20a6c15382a11ba537e614b85850b123a6414e82991c4a374473d46bb84b60a2c35d8e130d42199c17646bb8736119612182ec8737161c2c482972a960fec6fc82a11c15040e703829504b60e6c2328311000600b40d787db100e381c14782e90d76040a6ecc05703c5245e05486908207096c1cd810308ca0c44001802d035e1f6c4038f1d107f1a9c17944659c0e119414746d98b0a16240528e0c88cb040c1cd80031c0e096c1888585052a11943ed8807073e1aec6f68f1d05e61a543528f1b1e2e11ac08784f28d7702a414b86908d6316142c4805d020d11960d886b10b763be21cfc25b05d1090e34a85850b0e18ec34784650d120b342e885dd073e1a9471682431d090e7e74182431c55040e1cd800304b60c4435d8917107e0e7c08186d905d61a6c6ec8dea8db33874176869b1bd51ac60d181b3035e06c436c80370b6a1ac270ec10f250137662c286950d361a7c78684f308d63c62081c297054a0aac0818e2d0d360bca081c5850b12040c93081091bb10e7e188891704b616142c48e1d052e0aac1cf810302163c34179439f805a06bc3f187ab1c5a388c2dd8631073d3876188891704b63874940c2eb1e1b1a6c78a4e1d8622096c01681af0fc21ed405489171c3a1134786928102160bb4039869b00aa38b2940c5851c1e13c2786c02d04b616142c480cd05da01cc34d805300aa03fc7164e1d84b6161470880cd1c1e13ca708c58509da383e34a82ec9c1b04247084dd39cde38746e8c065172b029408349178346096c40487dd036606bc0d8802d0ef700dc2da85bf0d6316ec3588f188d77381c14a464d835e19340d84667852e0a941558df924c237ba326c5bf1c2e) (q (ReplayFast.packedGroup 6 0x10442a8854502ba247270ec169071138661f28f729c2f06e411c4e138dde38462a893789c1f48b488c8315241138367068e0f220e0c6c9134e0f862a0c4c8894e0da1f247e419392009c17262420b89908917039c24584d08ab31964a1543a98a2a10da1d3c3a90ab20e9a6fec60b27f53776057946486e3000c1b88ddd125a16247058dfd13c9382e0018ddd1c150dc629c83710695382e2c48a8886e311943bd8371287a1dc26eecddd1c1609c47074e0b9c1a3932232c0030bee11947058ebb1c9a383e13f8ecc9c17000c2fb84651c16395c706c2791cc9382e00185f708ca09c46ee4e098cea19bc2d54e0787f6079c1c34e018022004c0834cf18f261e546784dff99ca1e4c6704dfd8a7a14ac9fe4dd784a2094c0098dd68ccf199c6294df39b92372e3c88dca9bdf1cb454f4ded8c8216aa6f5c5d700b25482446c1a51119378e08780d09bbf095c2d380249bbb3be475d82751cad375e2cc81ce9bab02a41284dd38b8e330602381ce96f301b40124b6b9d6e09ec77849a78bc607da49cc21904e624b2448c3530e71202e49c93488ff302fca5047f58b8e08bc02081ce8ee308b45b542499016092472a46bb8fc21ac63da80708493377c10f8eec84871ed43f041f3849609240f9824303f50e762f381fa86970d2c1ce8e4d043637721cec221042a375a1a5ceb71caa085c6ef400588d60252001c0050812000a04ec56b0ad219bc3204003800a0274001834b0d763afc1ce86b10fea1dc21cec5890b0e0d2c35d8ebf07f2001475d809d0006096c1888dd50a720b0c16782d106ee3a3470f8ecf1d660e8c1ce87911acd1aee3fc8003000a027435d87719ba614e235dc00508cb22441aa87710d7611923fcc0030696269c29d853d0a560e143fc8cc0934f161c2c483f916f2269a6eac53b0a561ce43fac53d0a560d543fa4dd385860a3a660ceeb042a396a358c7710d612de60ff85870b120fe475f8eeb041208846f549a79dd6088c78048918a7a14ac3fa41f38b4607cc01248118bc607ea358c6b11ba51ef6030805d05b50d2e05b83d50f7a0d2c40847718ad615743b6434b800a02742b5853b0a7a15741c4838503e20c0c3b8834b0df233041474811816e0f5400280030a7614f42c4852b17722e841dd8ebb070a3b9c10a8e570ff30d243fa40058a7614f429583c5000a0f5405b8385068a1fd60bb858915251ef62c4891c85372ecc20b8bac816f161c2c480b702062eea05bc589172502865bc8464800b16242c383c505360fe404e800304b60c4405087bd0ff239346ff828b1d9a3a342dd80b70a720d6c16782d106ee387c76780051d6502de3de8dff05163a3476680a11c9a16242c383c507f20274001825b062202dc76982cf05a20d4c70f8ecf1c721fd444d47f9853616242c383c507f20274001825b06221fe410a8811016e0b3c16182d11d263bd47108ef306a6226c71d8ef10feb1fd43ee841e9023000c10a80a10b12161c1e283f9013a096c18881410b7e0d6c16782c305a20ddc7498ed51c423bcc002c6b911361fd43ee8811036e001417f47f985361ef405083c507960274001825b1bee0a2c7328e491cbe1a543fc85b702820b3c1688e191cce226c3fd87ab0eb64a123fcc29b01420f2c1e287bd1bee399472f8695051639242c4858707f2027414b800304b602dc16782d11c32399c95c889a8f7b028404e8003017214e416182908a73050475b8e4d040639ca0a0c1411c8a085473a41418412080472a40b78a7614f41c383471baa3b4a050c5890b0e0f141fc835b013a0a5c12d83110ada15a429d853d0aba14ac0e2828706860d441a7828d070e0504097931f05a207bc05b8025081e12bc0508ecd1c723b4c6ff85391d8502862ae852b263e028470b8eb11e423c8c788869b0ee716e444840a18aba15a4257856d016e14f409780a11c6a3aa46fe8e9d0a73141c24a89a681431dcc0508e011be6384c29c8dee8ee73b8478e8e411c5a14e635c811d11361dcc17f40a1814218cc12287f50ff220443de8539006a125406045399dbe38f435c811d05fd0a6e04e8297000614e429d853d0aba14ac14d8e5b050e0d441a7828d1d7e3a647828eeb1e0e4c7c704822304421a9c2db8f011bc62244a8a8efc8537000c14d8eea9bd739ec6f18b6b8bc61efe03081fa896b18cc122429b842a3afa04ec0030b0e162414d83c507f6027425a87be813b0a6c1e2809c8f7f14ec29e877b0f7e0d0c1c244b58b1212d41ed8ba0896b161c2c48bba88cb16245dc429b896a11946f5800303fe2dac3df82a905420a6c6f68e751d0e39bc11195491d0537b615487f71d592dae232944e896b1194a27800308ca2dac3df4465881212d46f681c71bd6000c2c3858907f607fc29d853d070a11941818eeb044608847808de3049b3cb412644b58a7614f425a83889bd7102425a8dea9bdb1dec0014deb8812119475f4dd38b0e36b441cc7931b5111962c385891ba6119404e47f78bce07da1e1c6651b710e7644d87f710720f0c1ce83a31d7e0ddc7594165827a05926f4c06503e9375677a82091d11374e2c48ba096f31d643cc8e5c96d7161c2c48b6b16f11efe0ff8ebf1dd6082411082230f7e39ea6e8c79119c9202e405822704363982405cde9043a375a3f9c03f012909362f1824c8ef70dc43bd880b0fe63ada3bdc37103fe) (ReplayFast.packedGroup 6 0x4c7e98f851f0a8e4b9a265c4cb0f0d568e554839115c5568601685bb0369567e76382312b3b04a40258150ab37482408843a9809a0ea2accc2370462184c0e953f98a5e4fe2acbc4e901b14c4698881dc907b20f43f7559582c20fe2ac9c1432a99564628c8707263d55762c080cd2ab9563e02581caab1b044408d84e1020d562e2a7814500a1562608880dd0971561e33c958589d21acaac1c20b0559556e273955aab031d3428b557f81e619ec26a557d837255aa229c43b08a555ee0b0934caaf301940fd41c189ba0702abbc08b023555d61f28406aae738bc137827b22d106fe047861f037e518aab8c05d004955be0418172aadb13a408d556b811605ec11c823102be50faab4c0872acf050c0b955658946507aab1c07b2412045a703c4e909551bf6703838487df1c841f78786885b1bf4216851e8dd31ba4363556189d2045aaafc87f1065557624184dd0959142603280fc8857105c284941080a310ac46294ab296e0142aabc6592aad556e066811a91671464459931eaab313ac35b5557a8fa1f5c4345533a79a05d2284d5330a11555651b838d148d554e6a0838d1a29553e3a6887b07ea1e1aaa6d34902e5552e37c86e70b55552631f848c9ffb491424a8ffc888b104422255478e420fbca2355458e421e12aa0c1b9292554fe33c82daaa7711f443655398df21b9c987529189c24a42a99c86510e154b608d84c7022154ae2e58290aa4b011ca154333a4520ccc88455238bd607eaa90c5a30b521c8c913551f8462209411c4e898b4610442d384131d1154161f494468e3b0e241c0871d06194e0e04693828b9b013c2e648818f8e2202a7dd4fd086153be95a94ee875f012c0e841a988d618aa0d3c1a703520ebaa5ac1290619529e0fa81f700d217aaa51c0b504b15266966857a80fb01f40f4549380fa07ac118431da36e0c748d35471847208c42f1927ea7ab06e414a52ab88c24aaa260c4c10af54b3e298852f27aa0e1a37fc5990b4a1bfa91fc3e5259d1d0e3a28743185148ee8df923b0d3e48fa21cc5c9009210e2a32d51d2146418ca30c315212d517e390878aa88314ac2bd540981ce5022a1ec86f110150ae2e581d0a82f138c26946118cee18429fdc67b01e6134a9eac1eb004918460d994a70aea122430893d4a7e308e49f88092a7db53ec35753d387ca100a9d5c74d0edd4e6e2e586fea6471664a4943b387664bee11e83aca5ef23140ba52818cbe51f2933c70928e14996303861326614986872826522e548ce91986cf0d9a344a919cd190da6367a916c2570b32074a913c41109fe151290fc58709fa15fc3a69276a413030c0648024a33f152c09f93aa837f06fc11c511fa23e467c13a825d2345467e8f5826922ed45be7f385071f1d45868b0827b04c2467a8b0d1db04de45ba88cc5990b3e18a2848c5290a6e05da796c52f27353c8e0af806c9e43138ca2f4f1d9f323e2413a8f8e9e3714d42808f19861a0e1a763c1611d8e05ea4d4c08d13523a02789c05d007a025243dc74d0cf21e12436c4f910f5190e436845080f3051ca02407780ee000403c44978c86106424b435982c24ff21abc35906ae1b041874f1192320092787c92900493c3608781729e1713849e94f098e9a532c5fd4f0782d20fb40cf4f018aee066277fc2812a593bf610695229df70874a9942fd86320bf2765c163033113ee1988eca84cb0974132412389f6048a767c5871d9d3be61e38ec4875317241d44ef580d252d2779c0a92a09223e0b493ec8367161c44741a3834606ca3f8c0350fe13bb61aa93228853151c21444cb8e3e1c6c998930b0f1112de21d84b6816315ec05884ca9dbf05740bd92e126913b5623e93ce9da7266c3cb89989d9f13fc20885510e2a1512766d2251fe2125490f4ec78a5e0e1a322c645129226b432489be9353168c2ce86291c8218924a2c08b0c4d250627484a88c8b2504322864b128925064d4864712813b0e1e284089d830f542034eb18e2a4692756c3e9080d3aa691991dd0412458274ec40f0b5216742a58519262e051c37f4e838b461c547414e9982de1512749d26523ba1a6c9334e8da11e429418a90669d131a2c26b4e878af21dba742c5530a893a0ea0b87848cb7197c32d89589c8313ac7204e81881e10442a784749cff526494c4e7b8c3a08da73ac3c9081139ce00b802101a203640a9c4e902a539be18a8e6b9cce462413a91689ccf097413491be9cc31f5c0c94e5faa160a3a72ec58709fe1044711c7211c45395e8e39047053a463a72ac4db02a5257e20789632a36257a722c40f026214642a5890082a7103c20981529c83103c208808d0a9e11c271ec4e31c5938ee4cc8e398f26267271ac40f082638c62c084ae9c5f3f647fa82631f9138b62098411286138861e5876a9c3f103c2089440921716ac3cd87990f2a387c48589fd1332267470989009217270c485899a9c3f1e542d5879b1c42387a715c5490a31389e29785189c4b154427f84110e32388e0b085449c431e543cc8e211386242e4e387151252242c0ae93349c43005c20984ff00460084710858726aa101c3a6830b07d6061c2bd857f02a215fc20383eb26aa249c48d8915124624644798715076a0bdc09c855121221d9c39c4e218f2a103c00b8023138a546c0a8892b2576243270fc999133a24042c384ff0e2a))))) (q (q (q (ReplayFast.packedGroup 6 0x302ab2ecce30f2e3382b2dc6a10d4e49a2b2cc0d1014e0662b2bc01900260252ac9c7970f262ce2a87c7930f2e2a12940c6b905fd3da6017928100e506d62da81b48f6f0d7c3db47fb840606d23f7c7ef0ff609160f08009048906862bc81a0988321cc9ba4c0b8b8a18a249bc86b28990ece5588b4b140e0ecc6278937186a564c0ae94771816309c49b8f69183e0f5c6278c1705ee310462883eb298e5244a87830718861c0436a920a988324dc7b48c1f184e31044689341270d564eac983eb0741564e0ae92e12922564a7b4c15d28ee4b847b443b3940e2d2c61a815d25c224dca3b83b3183e3da6982951107c63da40c19593ab26038a1d9c15d28ee302c613964718a20f6c3a38181081231041e483c711a224b460b9341076531060ae94771816309c1eb89370e8e1c3c3be87950cca3124620965381e2138cb1446b580ba1ad2b1dc15d02f63b7cac5c10d27a3060c0cc4f6987c605a49d881832c761c742979309070a16841864c9382be03a40cc4445811a153c2be84251ed2139cac58471027e111406293d08f5305dc64981728db70a346e9465584d2195209dc11d0a0e1ae409d87a90db55636010801701a955f600d801f0201369e3c98da69cc3398443a519f824e061a439d19f011a4a640b9815b10e60324761815090e7594c046919f02e64a640af815b10e6153c1ac81112afa595c11882cf080d55f6046854f2afa56340098150acaf06e40dd8150aca726a49a6815b02be48249c18e7502ba594cb2b5655acaa1e6c3cb8c4aacaf2f6c3cc8be0acab31243cc8c4eab5f2f8c3c88be0a33f02348cf88731cea24a43cb8926a503090c0d1519f811a467c94095af2411556e0578258a50339d4046811b09c2044406e9383233e556c94c817310e605840a3814501ca10241d8965317362f1c5e68be117b62e9ca468b7525021d140c083d7075620d443456538f2e59463cd8bdcac9f0ff4203564d847208ccb25c06103f91ede9658a391bb2164417f440d8b66113c03b87b70819592614981caac8f0fac2035645ac76066ab21c15d0e2a4cd2b20d3350a5e58eab1fccbf28ee28fab1ec5512c7705ec0bb805d007e544ab1cc0412c6f171c0e841c38386101a201c3d3080558c63c98c7083870faca2896312c5a1e4c67f8d3507ce0fac661963703ae306420483c9038558de1f383eb08120f24b1b8c190387290c04596330462070cacc56379986342c638823d05c24484b1ac0af04a158cea02808b258208c2b18d62d11ba101c1f383eb104a1abca28562f8a0613f40a84d358f261e5c69a562d87c6101a97bc54b028a4bdab15c0cb023558a60ae92e1033204640c19348ac4f1d347a153578afe532c9ab8768875f0d541d748438b66223420688430fcd3ea6009810084fb09f47d454238162508a22ac52308a901462a380508567082415951fb8c7a095a18dc31b21f6480c19391fa86370c6c88a831524510c6e189831b2211589617b838b2275255649a895512fe588e1c581d705ee44eaae9c7170e2616ac93c95d2ac4319dca00561f8aa21ce2b0ec28704a1586e24a809f0181586602c82a303c1585e0308229012d585686d9103041a42faa86d05b064a442213ed61504fa09c4139900084fb58547f1827d2a19585613f828104ea3f6a7d4d6151f523e8c141950c9f5309e47d45615a1ca3eb413b9110ac2717ac96156118c7a094ab07ce090d5d58361e58ec4ac1715fc3a68768ac13049c0a5560789fa140438256058e42096431e8784ac0715040cc55c38cf6570ab00c15d033d210600a8013050e210412b55ff889e1032afec3070612006c2d081fcabf7426c852833520b5200e40181831dbd57e638a940eabef18fc12a55f582d60e12af9cda10f2a366aaf8cce30f32337aaf7cd410f323512af6cd470f2a350297cd2f92b01182630a860926614ba627292e8a947367c3c88da0a6cb36043c88d8291831bc42a488c0a6c30fa49b24f1382123c4a765c1831d951e8e31f94a28f3b0ddc161879d0f4609629aed36126b9202e045880a90cf1c3c433416782c6059aa09c7212825541638a9504a7df4fbc3c555eb890a1902af3c5492bcd57a63608704abcf1bb45fa53dd8a5a4f72af2ca6d0f2a299aaf1c60f0e753ea613d8fa8abc31c5c39e55df8b8e49ca185c5030a020c2aaeecb130f322c3aaedcda90f32368aaeccdab0f2a368a59ecb3d1b5a1e646d34b3d8f2a2cf2aebc7911625372e6d587911b5134be53d8799150134b66968d350f3234ba696c7950f2234b259bcb3716661e6459c4b378f2a1e445984b2f966e1e545974dc99b921e646e54dc99b921e546e755d59bfa08e2992c5492649574e3078736aba32b8c1c68af2a86b13fca1a55cf8bca1a32ae6c4af0956120c27955cb82c21bf2ae4c59d0b521c0aae3c4e5094d5716535920d14c9570e07995c189ba56fe24184d2ab7b140c280830ea6b316149ac55bb9ed20d3498e55b98e420f943c554318906136ca1855b789c650c2adac557096d121e243934897db16045f655b381ca04425fcc53702be2fe2ad8c3bd299956be0af934cab5b34441da8d5cab571d34a65939f2b534ca498555a7876e17daad2c15b027a05d2ac4c74d25d522f63a69581117a1e129ecc0b92b1122a63a688a88c1b49dc06c44738b02139c047931d084a1b9423993d90c19) (ReplayFast.packedGroup 6 0x1dc4b7691a7054a44eab7bd64716c55bd6b0596eeade72d8c3cd8b60addf17dcb238b5ea8771c54a1d8f6d2c3e2b02a1dc6ed0bee50ec5af47278e4e218ab76cbe923f21c6c1844635805e18d2b75c66b0c815b1e37d960aa8bf0f94a2f867128255b063ac96c72d8217dc38a96c72dda5bac39e56edad8e5bbcb7656f18b861ccca1483eb16a22d845ab8b550c3a4e5c959892d16a61b04b6f416d803a008c0b69226addf170c2fb88f528520fac54456ed8bee5b1c9bc96eba8ea2a22b74c3e507115b9ea3a873cadcb152439e56e38e2a1534304873c8433452c10c912eadbf0d6c0eb838b05ee5b5489d56c7adbe1e5c3ac85f72d8e286c5b156dfadbe17dcb218910adbf1c54b0f85f714ea590c758942907ca5b7cafc88ab2566299449686c116aa2d5c5a996e185ee0e2c8fa56df8bee590c3cc8b60adbb139c25654298e2a5994a148786adb71c54b3691a4ad2b1c54b4a56d9808a229ab6bd13120660abc8b556d58b0e1fdca53857127fd44b68909131074644b2b69c2d10fed5b460268432ad9f4c548964c4189d631029f4c3eb26c2026c2bc93e8a6874d0c1b756cd92961e4c4a356cb8f362bd2b64c1f70fee1c7c5f456c792921e5c4a356c5833e06742a1857928e55b0e417882106dd50d60108023030e50d2b60cac70f2e2b12b5fc5a10c515af6a78876aad771e4c5b356b982aa51daa19cac50f262b2263ccc790f2631ea657ccaf0f2e1e4c6594cafa86632ba654d6b919621e5465456b98f361e4c65656b78afe4eaa940c055089e01cc44e86008f8b0c649404105855e016408280e10f8a1fb2b5ac4a325554fae2e293eaad6717541088059055e54f2b58c0472d5e0d3c06b80d1094a007c0a8814b2977152c98b47b7823a1eda3f8c57d29751f2628380350f921fc24ebc0bf13ad29be05f8a6ead5f0d4499056ad81164a2ab55c0f511255aa6ab48024a82b153438c9414a64b4c94a2654bb809e52eab53c3c90edd5a9644785790f195a8e0778f06ad431c642a8938f08421ce2b4fc72107114f6621d847d27b24a52b4ec08b02214dae2a8936aa6d31c549b4569b900221a28aec41722b951ee3a793d6a4cf233c93387c6a8df15349bc53ef87b64bea57ac96f15e94c96435936f282148dea3d93eea2c71bd49924d518032034a6a0c6650ef933262bf857a983b15444014b998e6e587c525c5ef2cf525be6a08d5112de30745cc8a4b02ba06640c18d491991353e0ae946e9a93154476f4c1d949635046a88c1d19931e4c6a74c1d9a8235444b785511732057407780f12c7605ec6648d490d1e022c3dd866522c630748f08209246d35065cc96471a815a662a8808d01164d2439e87390a06170ca2d8626ab170574970958b26915a5e2af8544ad2b0fa42a88684ad2709ec7b153f3a7e65002b48c6e10de24c3ab47c08b02f102060408474ad1b18e4246568b8a9a1cf2b44c15b260d1afe35f857a884f15dc2b284e7084e032c25455ff87b619943a3877ca37343fc8a382012371531625194c4875f172c1d7445f8a8a117c0bd46358b6657fa122c5d70c6a0ac41224837a5964b74082858f106d54f60f0953d0bf55a1e2be8425094d0e5e18c8396ad0b1e4454156838f2229b2af4c7190aa24e3c39c85c32bd15a060489298acff056c09e9306abb7576c3cb879b1b4959f6767899cacf73cb49fc813100de4b6ab3ccbf710f559de18a921aa3ab1b3c8ea566b80c21fcab20c15d033158f65c48ba505ee2e62afdc95d13320e344b351d78d9e2e2a8ead5fb17191b3e3678be10daa2f52367c6cf0da62f5a8e9d1d323ae1a5c8ea55fb8d9a2e1a711c5871c45230e0af88c2a46709bc865445da46636a46ce86d51a2d018e22e80630895573e2a2929d2b9d53be0b0815d07e92fe60ad8bf88983065426050d189d24aaa2efc5df28b6116421b85490c55289631386250e322892132d0d116da09948b550d1a1ba444413190d0a5db03c4a8850ed81ae160493b43378e9a53ba199d5fb066e0cca19ac33521d50c7e18f831a94f329e418c832f21d929e687e832323dd29de20b8456888719b42214a75a34a170c7084a738aa25052532c6ab2cd90e5e1cb92ed250129562dd82812a5127ce152866893b31c641c248eba6064ebc01f81508cbb299432e8a7911d627644f98a1b87d605749d89641033d197632e8a650f221e4c53b8ef914e919765328a1b0cba29cc4ec966b0f2a29e251dd63d033d1a163c593790f0e1cf434285c326611976532865d1452197450d8a6513e60f8c51d89d8949319b42774a3b8e320584b0f91a5281e0e241c2860503f2006c9644a2987c2101a50dca75143627ca32ec9f30cba29d450dca652c8e1e4c53c465d947629544ec89f302ba299452482f72cd61544983817b14f24c5401f874707b21c3c9c381512682060ca4888d103320f9c3be8a290cb21974539967714361e4453b4a1b94ca0f2450d963526be4b04a6c56778812299297dc181076e4bea1dcc74507724beab3ac745077606041d556739e8659c62bc888eac8b5914b00566f80d607e2b36d2b30ea64ffab35d64313e559a60af8081253123164629590818f031c0678024accf05a40cd4c7798ee20dab32c7150f15598e16285e3261137b627f85010ade15c46f656618b8a10daaecd5d90f36369ab2fc1c903f601a42a2446788ce)) (q (ReplayFast.packedGroup 6 0x3bd4321c8b72c2514e620b843b0c8512ee20b9004849b12ec4e596ed143e1544126961f0e6e4d8c38c87130a72206c6388c7b0bee4ff4983817b125a49c43b8838b0fea45340eb8c5f28ee2d9a40dc539143e272c126961f0e261c5c38c93630e6e1544b76894909761e542fb93fd260e05ec9a6892d24e2020c3fa87711036227c4b78627071617148a6951b03ae054462d812728f22d8244fc81b143e272c126961f0e321cdc2a893630a7205ec3b887f50e265bb4983927127fa24b44a4889f127a250ea8d840f0df524f663a8c8307160bdcb1288d9a1d608048d3489f939614e42fb840707aa252420483b1143e093439b860f2c3e1c642a8936302f61dc43fa8083260e04c49fe892d269a1c5cb76850502a2008c9d495d322b615842c090c52c761aac320823b113e31fc5cc8c80913f13e43a38181075a20bc419886f0faa21fc285819309222d6a40dca1f049a4d8c4e58539269a1e542a896ed129212ec55c8c6b127a31b463393a90b022e6463445398a7212ec5118795143914e650f89cb049a587c38987190e6e1544b7689490c36501c307892d11b2283c5088a170df64ea41c5865d0b0228642188a130612105c17b91f2849b12ec1268a23049a5bb45078949143e1bb4126865d0d92287c12688d90bee272c2a881390a1a21ac41589e502ba284c0bd9307270e00fc44f8a1088df186c237424d9292287c37686c92dda272c25d824d0b46008c00b894b128624f40a890e107624aec5aa424d9292287c4e585510976093493c8717291614e45b18b6702ba4b84b4c817a8a7325241268a1f139649e42a8948b103509362fb859f1396287c2a896ed049a0574a3b8d492c7652441f193fd03ee24b4a7890c4849b12ec5b38949049a15843a8876f0762167c50f86ed0d925bb45a98b5516bd09364a48751143e1b7cb7689cb097631bc2fb90e10ece206c2038c7916ae3bb4a5a8539049a0ff229cc9490ea2287c4e596c10cde24b432086b3049e0b2416184e9233e14e4793857b0222140c9a44b578b3e1544a0293071e5a4c0c84881730a7a056cb2f83fd01064d2433794f896ab272c2fb840707aa287c2a881390a1a21ac4158b570e8e06041d5938705ea2d540b0871906b22b0c1c34c798b12352428194849037272c2fb87951292287c37686c92dda12ec6518c6d103604e4286886b16c220ac6a4949107c64e1c4b74c6f929231bc3b390e098df12ec4a48a1f16c61d444e58c6f0af62d9c0c18d4898df12ec4e58a1f0aa2140c76f8b6696c716245b34abf81965982237c551234a14fc39b846f08ee1bb43759436943f2afc25d85f71396287c5b18c891962101cb768c6f2d9a057497083e3115a31e45ae8ca696a31b4c5a84b63897617dc65489cb143e101cb768c6f2d9a1e4c64396ef193e310464d8b6302ba4b841f188ad18f232949c38139105e21bca2656ef897632a42fb8a1f0f26321c20383d52dda31bc27486b30cb220b463c83e3157d5bb62fb89fd129120b63878747270e20b43be56c1a81e1874ae9866f0d5d5aee2bf939d08ce1bdc98b424d82c2154438c938f2c3e4ebc1ac83870b861b7c12656318b024a3a8a6d14d217e0c8c89d54f981ca50ce12782daa1c310242fb4cafa17e0c8489d4cad91860252655c16116cb0d341c34ac382c205ec5148f2a929312ec2fb89cb195e2b0c6558cad129128860af817a9293438451089490aa258ec5b250e18aa2522c4968a210812101c870943328764312a45c7170c0a1cf2a19d433275e519e1f08f2aa8770d44a78543383ee07ec167807b0231438620485512c3e1cdc5fa8f2d27f2183c9608771218b32cc8dd914904024402659ccb321c208248624cb3840608548994cad9956272c25d8caf15861544a07854327fa2882655c4bb0f222d9c25d879112962b0c2fb89cb195e15440ae8c89260e2b040bd8c5f007e227c63d8ac7125a1eec0eb8cad2c3e1c4ca7c8caa995b32244a5834d195758946388c1d14452b1ea0794070c3a1c5c776964c95872b0c3c8879919592b0e65987951955272e25d89cb15921e445634ac187ce101a4e5c9cb0bed2afe25d96bb16c52aee2bf951b0dda1cdc7b6840f0b8a1c5c5ac4ab998e224f463787950df631b24e5c409076227f455c84bb159223d4a198ac3156e2aec37d8181270e1d1c560882f106620d427c813910de1f542ad850b032611ec05c849113962fb455f4c5b98be1e5462d4a1f94461e4c50f4ab9957258b45444c6fac6231ba642c0a524d92b0e56487951585206e644879519091bee2bf85490dda4ea225dc5f72c8e2a24a1d85f72c8e4d545aa943b0bee1bec25d89fd1036591c5b18b5716a62d76369838d29152d469b383b50272519a40dc6952c8e3ab49aa87151c22469448896f0897750ec2fb86fb2d825bb43cd840707aa591c756935516c62d444888b5516ae1c54a008e1114ea384c36486df16a6060434182f7076a04e45ae850d13ca21ac43a882b26de206c3eb92bd067a064c2ab838b017212ec49680dd2d395bb62fb964715115b062fb964716c14b4696881a2a8775b04a1d85f68df717dc37d96c128772d944a48a1b158d1beea1d96f52dde17dcb2396f30bee591c7568b512dee161c2bf96470e9a50d49aa86fb0f3e1b9437b930b0d5e2d545f485430a5e591c9aa8b5715122d4c17b817b071a) (q (ReplayFast.packedGroup 6 0x16740e8836312ca590c48a436386b6168c00e81fb004616a418782f706c624ec46c962486c71544b2183e9004616a41ad830f121e5b7c48942fb804616a41ad830f0b4600744da89c119363ac41f48f710c4207f44aa8960834f016c63a8551034e0bec0468e4127ee24920d3c90318fe31d402d818106b6168c00e879118de10241d88ca503f6069a17dc791133d069e387890308761e440d3840f002e008c010801d1246546c78741a78e8e1dd41ea89030b4e00842d183e70a4e096434986652bfe2344469934110ca0eb425e80dd053a0abc812405b8302240c63f8c7500b6069c3c8835b0b46007404581fb011a01bc2828017004600842ce82fb02a227f4761880b134626fc0e78409218a0d4c2748b9913590bee27c8903260e3cb40aa91a50bde329c64f41a78a0a154400b802327ee05cc0a889fd002e008c010801d0f223c3a02dc90318fe154402d93f71256141400b802302e6054470883530811016e4818c7f18ea023402d89a52c86247a02dc08b0b4602342ce8505034e189c204806f0bde0f5400b802326fa016c425815510563b3c983892b02a2149c4fe83c5049a31e497d41a7802e008c8d2873708123cb41a9815080b710ec1ad85a3003a022c0fd806f09f2102c00b937d10a2212c42688530e124dbc301961f0d921024286845707622564098803908364c1c95d853d00b6155c3a084b7286a19643b393ff18f1016e41587110e1a21f40d383ad075611fc240859505f60d8c1b687a7100a44bc85f805b053a09741774ca78e1e2142561c5510e324c0c5618cab17e932962a8940f0a864ff2651c0170046008400e8f10933f103c4cf951b1345327e0b992bb011a247a64dc55109fe104401085a30b3a00747088eb12c86388c74186270e9a022ca02840708120fa41a9810716b60f4c146811099074d8c9834c7f8b4e16a42d1859d1906103c63f899b2a36264427c85a70b52168c2ce818119124dbc485899302a62624a1394110e821d1c32c93ff133932262d385a90b46167442a886b1216264c0a989911312382ca4e944c990f15e43b44c83930e3904640c90b132531fe48e815d0f2259f263dd60d049931e63a38745138d31d62d385a90b4616744854c7182ba3b3a637c40f136a546c4df4c6d89d6387a4d9c3f12759262e38a809a8a3b1bd428e49039206262a4d7c54b0a312486364851d8a961472481c903135e2484b238793136530268478e8d062e0c8488449b1845e58e2481c903136231b400b8023181224824d8c92113fa26c420383eb0f2226ca634c71918d131b6207951b1362240c3c889b32c862482634c58902d2489a606cc0d04e6099c8b64c0d9fba09747e64c078aca3a1a56acad51b953016a2c876e98031a8434c91de97ff1e6c6264bfd8afe2fc498b840f0b552d862bf931695b346f439491e695ab1e5c6d64ad380960d3c0e54acfa532153c99e4ac7850e0d0c9164a2d850e5aba1b4c52706d20f9c515836907ce0fac3ca8a3093ff05440088fa8939b3f647d3825d1f9125661a8942a8a4f149c1b483e707d621e246dc14726a121e65168a308a4f10241b483e70a4e4aec4e6452786d20f9c1f5852710f2236c1e38ada91b7053455d8ada90f30f9c1f1836907d6149c0ae855102f600fc46d8a2f1df21bec1e48151158e006c0c189ff0f76072c86280950332137cabe45278f2228c2229c43b09f2105c3d088770a4e215c425886508a50da61f583e706d225645b0887906d20f9c1f58acf15ba2b6c565874703024e1c1da88330f2a1e4c3ea8ad715b210241e48abb049a2b5427c813910fe064ca66847b01722fb45694b6186d20f9c1f58409078e2b6c4acc79115b9255e4ab87930f2e33da4abccf50f2233ca4a9c79312ad21e61b483e307ce2b321b4c87906d20f9c4a983eb07ce0da443c8cf512af1e5c4fe8cf692a71e4c3c889fd19e521e61b483e707d630744ac879113fa255a1b4c9530a0a05741f183e707d631a45aa8551260e4d340bd931501061eec6008c6b2c762d84078836910f22ffa1b4c36917fa21e6862963728561cda1b4c4f905ee5b848a091f5180a301c606836906ce10ec43c938698d7008c0a84c0182ba05ec3dd8083198a253c65a8c012c760e2c86291bb229258dc1068ea898d30f9c1f58c6919aa1e4c6694c6987c60f9c1f58c69199a1e4c6654c6992a613e40ae83e707d631a465f8cf50e8e4d346738cf10f2233cc20483b1030204e49c3882f106621bc3ea887f289a064c23d8ce901722fb2634cc6907ce0fac3c98cc298d32d744a94c0982ba0544983495387ce0fac6348cef12a615443c98cec92a70f9c634895319a20f8c663815d27fa05dc401963b18124c54b708cba98d3057497083e307ce0fac2c4854b18d222b246cc38b11b131a620789592a42546c3c8895698bf20bc437850c98b752940e84b6781162d6a5b1d51d21450b7e2c480ef28f251dc16f8573030a14c42a1965f0b3e179c12b82dc85bf03bca3c82d705be061465c4b61ac7658a25adc231287e08e25abc1fd25512d560ae96ac96a703c426a4ab98c3a1ada50fc20323792876373947a94331c64a064a178026074a28ec1470a39284e02692aa94230fcc507c0ef2c01272e0a39162929705740cd819901de0fda4a4c7a52a5d114e229806f27b124f6b6893cd02e5227ea5b93209037) (ReplayFast.packedGroup 6 0xce419691a70f3e470a388c18b1fc90ae6159828b05723f940c5908a8573524438e82b3078a0a2c12d8711060e1ddc15c818b1fb90ae615c818b1fb20cb41b282030fca0e4a3bbd08320fe3e3c83e880f040600cc18a87e70fb606ba38ec2b3050e0a2c7d1818b20ad1c460b4871c85670f14143828b04b60acc14b82a1054a1ddc1e2828b04b61c441f18827060e0c2400f92a2904f219c10085bb107e3e6c7fb8fed006e0cb41af926f104e0e4a41fc20114aa1f6c403883e8e23401c0c590b085670da4a4882b30e22214c433d00b031642da429c20110a6315c52a48538b7608047cd9007006e49bc3ef88291fee0cb41b283928e230804a4885d718ae1c442df869b14aa22147cb835b06d60c1c7c845bf840242bc7cc952905d216fc40490b90fd24b240ef836b212d1c461008037035e49bc19685bb03163fd2159c7770566418c0c58fac8567175c1b4869b0e220acc82f4777a0ca062c7d742b385de20243f482b320b51c46388820903163e9a388c5d7110a0d6c183818b1f560dac7d245118a221c12366cbb917661b345db452787e61a1c07d9236897715449fb415382a200940af88ac80b71c4402d897702a61e4c02d964713090626a08886110ae11f420b932510da062424c41538e22054c02d89852c8e25da0a9c1530976149c38888531206016c20785a70b52168c2ce890b0f2225fc4bb898318da546c4fe897912fa256c43386650eee253cb5c845290cf04e4992485380b625ea428c08d25351c4602d891a8977054c25d852780b6238a25dc05b11f6016c2a884bb18d2246a25dc05b081e005c2d385a90b46167400e890b12fe12042748ca5039e07ec86289308837266c3c8899c82a7260402dc5a90b3a016c3888153137a169c2d1890a82a7106c428871100b6240c49385892c8e27143a3885302ba58b44b8952107b2153c2a589a1136e12ec29388671356054c47644bb881e4ec42b285792d4e251c7398e35135602fc25d48538e22016c484485180b61c444e1841b0f222714b2389268e23106c38888508747161c1d148518b4e16a42d1859d12161e4c4e0964712492136207841310991c46388841b11e6591c3c9890c909b15f44a043a3ac8e0e8a425c15d28ed1c46388841b109621343c9892a909b106cb16871108360574a3b858900b6212ca90854b00b61c44720841b1096008c2d4830f109a21443c989a490a300742d181fd1c82254c428940516ce0d3c20448518b461674314879312ea24ec0eb838f0bf2452a426c017004616740a895c9280a07441b1879312c9212eaba96470b0e212c651891516ba248c3cb89290e9a15fca1a484b8b46167400e8ec308123ab40fe96331946169c01082571222244c487823d0e191c4620d88d70e221e4c478471180420074388480b87d64ec2388c3eb27d20404b62470d83ae0b84890465b8f262ffa322c54f1c4516560779640890313a406684aa88af11f421d94110b2a12e220dc8e900b638ec02d89990836115c48e8481130e26a448044819da616742d1844d0c5224cc4cc85f9003a589c738896703f654044a8441b80b6240c20785a90b46167447489010902518c4c38e3b1da61914409891d0836259c64480790a9615fc5fe895d2bf61b2417b83b51c8a0cf2322c15313121d342079463130e10ec9b788cf1daa1964aa286451ce22472322c5a70042168c00e895104b207f42cac2bb05560adc890448180b6266422bc79b1325106e71d96271da50e8e3a6943485f70fc47a1816903410526169810080b7016c0a482fb121905b600b802302da3dc40a542fb80b60becb2388f282db1c542c3840f0a9214642b1878728e60f940b643639812423c18c83232a190bee02d89008293016c480814900b623cc0d3c369080d05263ba805b1206169c2d182970cca1a4c0d382fb01ba58b433283db052e16a401185a3003a0c3c47c81fd0e1e57fc469814906c608f447a841b22860bdc1d188f7078a455a20dc29923660d7c8e043638b4e008414b825905820d8c8c042fb8b4e008414b82590b52008c2d1801d2a220c3c47c81fd08ae0bec8c0912b06c70d7c8c542fb855e0a7489c41a791e6016e02d81a706c6106cb2188f107b20bec41688df0f2227f447742fbac8623c4481866506d20bea22bd03d20860d7c815441b80b6235a205c3e908010dc660690df21a609847d5433586360db419a8a7886db0c6c1958a7886c7016c47441a780b623a402d85511206169c27f84110042168c00e81a706c623847118e250e3231a41f0940f01fe0964349837109e60db21b8c0910c423a021b6cf171c523a8c32d82b714550d8e02d81a711c215442078017082616a4011802102c2389438c83850aba0c3442f800301a2503c25784f10c8a3c5217dc021003a05745608101033d069e02d81a711c2005c2d480230b3a05847128719070a0c3400181cf06e20d1498141a791c216a401185a3003a0584712871926060f840fc8387061a0d141a4837080b715444818c7f18ea016c0d382fb15ea31a449242fb8b462b0c17d815d19450bee2d1801d03f624bc204840f002e3b3c983897505f631aca8d879112e50bee7208969081e14741a9834f12da2e6486284e912d5069e2a88359194a25ba02dc90318fe101c63a890318fe103c02d81a705f632941b1851d1376590c4914363802e)))) (q (q (ReplayFast.packedGroup 6 0x98486a4931925e3eb412e8fd2925f098c13a8fa0923f09cc13d8e6292270cbcb3b49118b2e166434544fb83ae17e48af43338e4a0cca19ac01d004203f2199c79315a90c7e1fa954507f5090e199824309f6417419790ac86370c7c53c831a865705841c3431f863e0cd2193c5c30e05090e19984fb064e0cac8334075805a06bc1218074921b4a341fa4479834611e49244909a2de3f7a481c9cd1206436c13090ce920709cc133916891f323e48f286a323d123e634c869d23c523de34194008293029408584c700ca0522421c02f10851036017840c917b211c45e48f588765172416c3d9105923b63aa96ea91c70584b4f48e1908e4be246fc71514e919562dd8654901f140c40744238b82108a1ccc263073123664208ac691a7042ca6244438912110a460c0412c2d21061a18840916f3a2402d40b5816a5522451c0b52bed21b62be88c090cf38b402d48539c7a016a423ce5500b520fe02d935c9077567c0a6482786b255aa407c5371e351f9e06682948fcb1604ae344238076108a342c7e50e2a29d475885512cca1f9c343805b0d091f9e4a694288fcb0fa4b218b688f87513c0fe8069116d1f062f1822d28ce1dc23c7c7170bc646923bbc5970b421c5c30596e50e091c761e3945112ca0f245788a4302ba070c970962909d2562c9c681728e2300f4647463d807a02a46f145bf87ee0da41fe459385a654da23cc5bb24dd0e6614e80a3096908761a3812d2591086679e929c842703bcb1a42078412065e882827b1f4d003e1cc8565001e06740cb819a83cb07941038f370446088479f420783ca3ce48978225229507960f28207041608347ad420783ca3d1410991bc83cb0824108820f1e9504760f2811d2c2a082410890e283cb079410c8215043a44d20f2d0bf2176088c863411d8402081c50f400f823a07fc007836907ce58d41288cbd1bae07921ccc00f259a162423c839907ce5844b1a8251030a15ec29b8198873352441cc8ddf04a2007407c92a088f3003c00984788a2302a423ccac104a1107e2c083d283cb02a40f280f687bf415c7c4906304f609321ccc013004202bc9504397839a072c2cc8846872b58d4128818503390dae7c98f9d06323e4217cc5bb2a5d0ae632d8c48855312bc277411d823a101a044c54f011205d208ec00f06d20f9c1f182532c6a094465e85a50026007c054830f03ca03dc516811d0552093208ec2b3023a44da159c2b322ca0aac81442b3854a0a8c82842a9855209ec15982a505463e1a159cfc105563de2154c2b9023b0aa415d91c1211646cc08e91ec85534044818902f206e047608e835f0e520e5a0f2c24d034b069413a82811f663f9415d8f7a834b069489b91e9057640d20d2c2731f7e0a9480540f781ee06dc0d2824c836f42ec87382bb2031069613d8f9f054a3eba07bd0e521920a8c81140e194161e44504400f850e0f141548659059a003c07081a5036e1a4400c8013003e00840c288a3060e4a840cc83d507d60da407b85310a860574119873d03ca0acc60b8c51183e20b461342b385660a8c80e872d20410ace86d872d21c507960eb96150412425456f41b7878a0a1c145825b052e0f9c7839491036e062c7d182091f4d06de183818b1f563e8c7d285bf1eed0696070800f05520f14145825b059a0694165836907c603dc348801f060e062c0db8f7d1efe3e1419094f4836f0a8c23c8fd70eee53d47f041a5806e0b34a48819d033e06140ae81690d220c1c14b818b036e07947ee81a51fad079610082e910121f743f4926f0b1658620dbcf831efa06961b5832115bd038600782a9078a0f24143828b07320b340709491033e05a41838511033e05a40ae818b1f6e3eec7da835d15bd038616682cb07d60f8c07b86910466007c0c2830703321444298854302ba1cf4070818b1f6e3ef4396950281c333fc67d878f19f9003e15483c5050e0a2c12d800f20d20acc829400f859a003c165836907c603dc348801f060e0694151900f202a404c0709016834b415c83e907f210e03861af83150729003e0d282cd292206740cf818502d21a441838297083e3e3c82b90892022420c83e80330b76027c02c836b01c21f043e187dd0fd220ec0db81e507be0be42c9800e883f107c82f8f89201e416404f805906d603843e087e903ba082482d441f8402107c7cb8f911eea16fe1b5805926220ba220fc20100660ba440487dd24de29542c585be859b0b3496340f78bba18ec16583eb0d221a4c7a480130042061407b86ab02ce0662159c28b04b63e2c83780330b7641ac10a86a727750aa6143828b04b60acc15c82a920e2414c7c5906f0d3600cc2dd93bb042a41aa154c28b050e0acc15c82a90733062c7cf42a98516062c7e082a9065a3eda154c28b1f7e1a6c12d841f0fb6201c1cc8fbb05520bba1ccc28b1f7e18c434d825b0b76107c3f187ab0c9e1f7c41483c507920da41f382ab1f6e3de410a875b015e0e647e182590e4a1bfa288c32d195d0ae67d9818b20d10ace1e283c90516096c2c482b30e3a0ae41b483e707c61e8c3888e3720fe3e3c84590890d32080c01982bb0c6216ec77f926f202212543f180af032a42143d582590c9e16642d2863d0eb615ec288908c8e231c4415d877703163f8c7ec8f7b083e080c05787df04b220a42d2839306120d7c7eb47778642) (ReplayFast.packedGroup 6 0x3abc39d872b16522ac428381b91d362b14971830b1bf609ec753402b9bb600047238121029e38cc294853702f23a2c110856f09fa157c0158dfb037a08ac556827106a23abc2838e9b0b9a4b8c23084ac84e337ec0008e470ade157c9958e9b095e3a9c24a8aaa829f13f428185370a52012c1a7814e837b39b402b80291d16088403887b1037a078c74783170f6d078e2808503061906f6745822102420004723831106861edc747402b8002391c2e38ddb1d1608840908047051a1b6c0e992c104560c441a18e331cda3a3c01587b700ae1ec4038412183c610240de81211d2a3a2c0008e470ae2157c75382791d2217dc0dc876f1d1613fc2818c37041208847368ddb00c2482453541e39d2a1d7c75341bd9d2a063c6fd41918a6e14a40bd41218a02140c1868121032237ec0008e470a6a14dc1c382a71bb60104114964883233a3c74a80011c8e14d429b804705fe3a441c38313032208acb1b41918002391c02381bd032104862808503061a3a3c74a82710a02140c1868e8f024237ec74882ff1bb6000472380471d1608840f196370541078e74a82ff0002391c0de822b1cda0d7c0f141bd9bb63a2c0008e471d4e09e42b8855f1d4a06bc1858d0d18ce5a9c0de96071a3a1d84757430b89fa14cc294847508ee128c2e642ff9d163a540008e471d4e09e402389b112aa3a9470d86a504e23a441118191045239b42ea82a306be22120c8ce8b1d4a088c0008e4728560bfa090c2a71bb63a540908190854f01bc74a80011c8e0a9c0c8c1911c650a9e27e85030a6e14a4025814f82f6053a150cea500de000472385330a524cac74d8475089e304a138c3131d21078e29b8529062628cc9fe8ade83bb1754b0c41b5821e0a420d8c2a52b0500060008e90835f13f4193404d8666372a01bc44f108500060d580011cda077401b8e951d1609c410a81e303621f7c3ed8829100e0ba414b804d1c360a9c74b828f0bee24b43e081ae809b013441241b19d16085401b8e9504e207740da81b083c73a2c10a80371d2a09c40ee843280a7113c6bf403783ba00047368e8b042a00dc6fd82732a6a1f6c40382f300a60c2c3548ea480a73a2c6fd8273042a0774a9a87db100e0ba414b87e10f6a1f7c4148033000239b46ed81e3072601c42f1835b00a607f201bce8b042a00dc29b8529054205ec0d78aa9078a0d9449641af9bb600b4745821503ba3a9cad082750fc206bc3da805300e106be10a81ab035e1f7c3ed8829100e0e4c174835b052e2d6a150ce8b042a00dc0ee80011cda018415083a5045a10ce75285b503621f6c40386a905e50e9627f8503125a0f149048a0486cb09d47534327889a113c74d95651d410c2e7458dfb04e606ac11682911259078e7528e8b1bf606ac11c8291127100de0f19091006d0bfe75285350a523abc39d872b182d00de0ee80011cda00dc6ed806109fe140c7458ea7064e09d455b9209139d00de0f18e3303ba13f429b852900de05e457480371d5e141c74d82ff06160c9e74581ab1d4e09d41488ab686170124b5a8ea085ff3abc29a85291d4a1cec3958aec806f077429481e30a6e01bc0bc8e3304362a9c01b80011cda06ac75395a10fc21ed417f8dfb0616386c187c05500e10c2e03785710ade3a840a486410a0213fc27e82392baa0c9a17fcea7035602e414082fd852209320f1c4fd029a14dc294850302a200fc0bd41dd8a020c4419683151c6652d4747400b808a58ba000c1d500020c4440782fe800306d4000835f1d1e14041ad830e8003002c6fd830b0fb24b2c000820303aa06ac17e836503c6376c02b8dd903ba175c75583a51c360a8c74543a5874a15cc1188ea1269e131c355868f111e28021d2c10b1d41078e74583a503ba01640f143a58546078a1b2c29703be07742eb80591d560b5470d42fd9d4a17549db8dd900b2376c0f1c9551c3501361ad83928017080c000830b0fb24b2c51c804d0fbe0e940c7800a824300fcb17400b9d2a002c7578121031638ca090c03f06a658ba005ce9507aa13dc0c58e3306ca3a3c1af87c50d720bf408f800b0242078c2ed85d90f5e20cc1d687450dad0d962808503068a0c32102c5010a060d1c186404d8616013474d803b0fc21ed410182051bb501363f087b506ca37ec02687e3110e080c27e8ea10866376ca8a84631d4a50642ea8eaf1d4e1cac2fd86a51d1510ce0198203040b015c038404d808601346ed8e3300ae08121b2c7e3110e080c750804909fa5ad42518ea5087210cc2ea8eaf089a1cac2ff430b840606d40d882a19d4e09d474541b58b763a9a000c0010fd620a429a853703aa0e2417f8e9706ca080c1c940018a6a14dc0ea838905fe3a5c1b2820309fa0a8451c87d900024edc0f18ea50b161fec01d802d1d3654546ed4001840613f400080570ff606d46ed85c11d4a545474d42ff86220c541858e8e85433a5c1b2820305fe0a840ef42ff9d2e0d94101859112c23a3c17f800b12b1258629a853703aa0e24ade430f8a060c3a4acc1dd05430a847454955807a13fc28180a52ae1254e2949440840b0814016832d0d761fea4a8c57d095919a641e8668929f097c800494d84b609e41318fcb25823e32135c26b129a3f141368fda929b0a0c137916a84d73f8c8b9826b2399251eab98e2f04c246224a0d573237d24c6498827304f6)) (q (ReplayFast.packedGroup 6 0x108e3c086ae87571dfc0c0874108660eec27380670136164417b875306120e943cb857910161ec45ba83d7075620d436789270d2a1d348fe8ed907a6156c12d86af261619dc2d68bcd240e11fc23e875b0ca2482c45287012736172496b850521de108c90247b188661dfc1dd80670af2202c04d84e70b221e5c1d2946d0d9f249c17b81810eaa1d343a0856324ca2d2c1c5875f16ea0fa433c944701d614bc3d78bd50d9e04e4a34475f87ae075c9a145918af2202c3a989190f8a1e5c5cd44e78866019c2bc880b01360e943cb8b8a88eb55d403343a58af2202c3a985752a0a3ac419a92b28137026c2bc806710161dfc21987530eaa1ec4492879717b63ac42a884751bfa5a541d28af516925b7c5b9440d9d824af204dc43300ce1e642bc880b1711019e033809b081a11d43a695ef0e2a11d44b387530ebd10362c880670136154438a874d079e10cc3bf83bb0ea61d542b8858706b60bdc18487d918e205743cc84e70f020fcc90085d9227a1034b6d8cde8fb310cc04d80670ea61c5448e8799176a1d7e95991a488eb161c71284748b23019c04d85510e9a0f3c219877f07761d4c3aa85790ae2161c5bf8a3702ba223c9d88c9325c22d541848cf90f020fcc12c8c112a4632dc0eb912522ae0a7c896409b813615e42c8409b8ea60d6c18484330efe0eec3a683cf15c60bdc76b80670e2a06043a08a930f32275458791ff013613a42718ad116122c2c1eb847d2abe4af2033c06715c61f6403387530af21d7c18447d980ce1d341e784330efe0eec2bc859105ee47bc1c68b108f9304e458645919526223c579445d80264ef2033c45d0ac61d343a98591028a04fc2a58e9d08661f642bc85750ae2158c0ae93b1033223540338797274229a222ec74d079e10cc3bf83bb0ea615e422e87010fb2223c18492030f2e1f223ecc797176d1f2668b82f71a851dfe3bf84330f921e5c6b147c988661dfc68083bf12ee1ec46b0874d079e1d4c3aa857925662bec5d093b10aa257e49c7898b02ba1e0461196d51a6e333c0cc81d72ab6455c892829f22611dfe3d885790efe2e944058afe866b104402d8853066a19dc26b477f88661e5c3e487d92c8623ec3bf89d28fb31d4c48d87c515211f262bc8b0110162e9a3e2d2b31d611ede9599402874b1c543a9874d0b0e0c24af4873f07491ec63cc84328eff1d4ca82967106120facb32930b0eaa1d342bc94c7033a51d4202955b26d20f4c064952a8ebf223c54945ff8af2158c0cd94910a6252ba2edc2f7071a47c2219c5790ebe10cc40585db0e9a35941da83cf0ebe10cc0ae85ff0ea61d543a085710b0e5a941848d4505ee48043d883d50efe0fcc9448ce3081a20bc89e88210bb20dbc2a8838d1b511ec621984e70ebd10ce3af85ff0bb61d4c3a68bb90f620f943bf83e906122e743db8bdd0e9a2ea45bb87530eaa1e6c5f084330aa25b7c5a647b78e9a2ea43a083d507ca2e7495e882f10420bdc1f48b7712525b6c5f0838d06de47e415291a68f63176c3a68ba912522ee43af85ff0eaa158cb328be12b722e745ae8bd70a9603ac3cd8bdd0f5f1abc3b0c5c50b864c5a3afc5ff0bb61d342bc8b0316262a841f59665166a1d8457b875f103e066c4ef815528f22a941eb8ada8ebf1d345818aa10af21d049a0875f25791d863a6967115411d7e1eb8adb28f2277a39fc5790ac615247b6873d0bba22ba36dc32d21dd17fe3c084070f021d342bc8b1327622ee22edc74d0af2176c5c693b115dd176e3a68d1907d62e322ecc5eb0f85016602c85d5054654f22e9c1d7228916d69a4817488eb11d43c083a48987130c22545918a9622ca2b7c023002e103c0a58e2a89ef066c54944e78af24ec223bc04b2c6d11d63a9855102c23dcc231d4b502ed10ce4948be1154237f48d242af855e0adc8ab440d85760ac481d955b22f50e963a987550ae2161c0b08551271e5b8cb6d8dfd28b65a821c9d40515250d96164963486671d140c0955f07590c9e15582ec80570a94015430b8b721a6c31884950ca10bfe2f382c71e55077610681dc854f0a5412642a1878e5762138c5e7058e077e0fc81bd80321a420d7c50109fe50820a7c233023a24b2018c5d30b62088c39580308243179c39f402b84120d7c2eb81de800313f40008e47024200ac0a787f5136254541468351069e0d0c74d8dfb1d4e3abc7488e330f923a3a0a7c0011c8e048401581bd1d5e053c74d8ea51d1613f429a85291d221cec111872b035e0d3c71985070cba310c0458b28835f00047238121037a3abc7528e910e5614a429a873b035e37ec0a78e9b0ade157c75384af03c6125474783191a3d06f628084fd0a6a14a42e583510e7a1c0a0d7c1af0002391c015804102420a34b578eaf029e3a6c75284fd0a6a14a40058e331d221cec28383310e5634920d7c0011c8e00ac0208121051a5abc757814f1d3613f41a78e330a0e19740878ea0829f0004723802b09fa4b8c2318ea080573a446ed81210002391c29b8529029e38cc0bc802b1d4a06f41388dfb008e0a3418581af2d5e2b941988eae84e300ac75280011c8e04840a785290a6e05e474584fd0a6609c42e692e308ee13942738ea70d4a276a138ce8b1bb600ac75282211d36103424a8ea6837b00ac7528ddb0002391c090814f1c6614a429b81791d16088427e853506a2) (q (ReplayFast.packedGroup 6 0x2aecb23895b080e0f541b483e315e2273c3a38ae915be060497d84f90e1e20cc9a0887f11a21e5423d877d2bfe2bac32c8ae701e2505a221c03d0e2259620e1d64712b60f241e3815d038612ec203836907ce0f8c11e8c0f088633fc521808b0f761c3460c4443a57612ec01f855102ba14140a893d109761544203836907c614141f38b6109ce1eec2218b010e1a1e5460a44438976110c38ec10904cf24c413344438976017495d803f02a2008c20383e709521fcc4ac84df0886574a273cb610aa22d543ca8a3d2916139a282c7250a0a15fc3768f6d12be1cdc38b876116b1070e0ae964712b60f1c38e896306d2067c0e1963e92c7258cb168c4692c70f6c4b1471dac8e0f1c38e8d3292c71d1c387879312c64bec3ca93411a562344aff8d212ca628fa623ccff0f2633ea607c2512c6a2b86059819892b70f1c5be96471a16256c3c98d0692b70f1c1e48b7d15c228d40ae858912b624b425d85511a922d541f18b6100f6562c2818c0f1887548c8624c3b821206625b0c0410fea4c8439b489f8afe2fcc44f8b608a3f15fc28f4c2984f6459a613cc2720ee46341929178984f309c83d83172305309e198831920e9308618c8c12983f41e460bd07304f63e32609d1771faa09ec8d14c0d8476250418b8feb04c63f5a604cc0904c209bc8444c099f1e098c7cc4a79a65e29e498d4a17a582166ca5a49ff84a609444a3c599142d21064ff884103a525064a3894084d326dca03426784ce09a4140923284d33e8c1348fc496e739ac5b94bff9cca098c7244b47869a2d1a5b9d0cf04c644125b1c97104c6418a5a3d4b502521b14a68857f0ed1268612e8e6b04ea0cbc4d091a296031e5457a4ac7878e1d9c2bf8a7506c52b165628ac71bed2b9613a951d28c22d8a56ac2751fd60c547fa4ac7958e09d477083151de12b1e75b83151d652b165b58ac51cca09ec7264ac5862a0a047704ab786c6053422e857f23f61da2558c74f276647ea556c48527bd2aae82b83df20c653a41319054954f2a9c555907f0642469a555c32d062a41f2553d0db212a415a53cc01f002a0342028c57f00a129d600994da94770c647274a3984f63ad24b9c1e312e525fe11d825d12fd28ce3029278945b065c86d4a2b84f6441250fc32d211a09d485c43398e52287c19c907f04ea428a50fd0db220e441413d82631f4e53a486749ff8b32166c9d98256939b171c96049b78dbe1bac30e960e935b172c997499fa59a094c12893230166267a36dc9ad0db6424a4d6c315062e417a4d5c041039526a611e82e320e526962a88bf493470c2418385a5003e095a2b5c55d0ad61da24d0c1ab23120cb418a8971069a53624cfc4fd0af525fe4bc832d20e625ee134908892f3399c8b44975a1b6392c82b8e4d212a25ce10e857a92e341e4839827520a925be33d8ca092d7178c795896a91c70f94471496d8e2a5a2a1abc17702b60d5a4b5c161275e4a6431549658702179c4b249698e4205a41c4865bad4a164c0cf45f3989617cc61d43b38cb60eca4b3c3af13621cda4b2c1f703f21c84afa4961a43a442c4b0832f065a490c1a690a692c34874885831523f925662c485510976469495d815d007e58bc22f8cac92a310345a6493b8e2a019c3c3490f8f32314a10dc90f04360884871490fa37a085c88147438f2e243c20687430f22314449d8c1d14151d0e3cb890f0e86103449c8791185124e63c8815d1842314449d8c19257604c449683d5257a20bc4378a0b25c222b49f38c46925b057451d93b0921f591c206c90f150e1e5c3c8879907662d3c5a4855126f23ac445586c925662cfc20686e1105e2d1c43781390a1910365a28b430e8a2d042068b3e87730ee4323882b11921d8a48cc57d192d23ee04596330462171c11b47e78902033427487e705264b8c3d189508d870c243cf86c32c3d12a6abe89fe808715dc2b280cb09ba03c42548043022523562418ec8916753840b9488586d24ec2133c93121ca45cc1338fe290bf190c1c34843a99e53540a848299d5a094a405d28729311fee5b78b9307ae2e823f5c53528451f663ec87eb236a0c5487447eb865e0c6486c47df9fae0c647f347d9a386436c19191a68f8b14d494e933a8f6f37f439b47b18aa2217a080c0af02011b1e36f86c68eff1604256475f9d8e2a4a39fc57d26b11b3e2be93a48c5b1cccb4b45ffac3e2a4a2e4ccdf0f3633822d6c76f0b02034a23ac22b0b2510ce1318423853a100e316839887570a3c132824c813715d42b1951680cf026c756806681d71d4c3aa930f01d5026e1d5809b0efe10cc3a08423080611d42d68799164d16b636a81390a1a1e644358ad715ea20ac2d6440388060eac04d84330adf1e6454e44038136019c3a987550e9a158c2c383eb0ade15e42b1819b292206742ff85312ab64e6c459814b29560a44201442380ce591c211456f8e2a59942b7873e8757019cb2383aa8b5b0f5c95e45918ea61d5498580ea89cf1874b2643ab813610cc1d58797153d108e04d8a8c87570eac3a9809b0ac615bc2a487b68757019c3a984750612026c3bf8575029a0eaca828335151a2a6c5478a8b09ce04e417b83d70846424a273c753256511fe1c582f70ebd0eae5468a9f15362d7454743a580224f8204dc4750efe10cc1dd84e700ce026c2c883a50f2e15e440586cf0756) (ReplayFast.packedGroup 6 0x267c05c8a9b152e2a54a258a98933f04440378a9b152e29dc54a45c5815217124bfc4e9259a1acca758bec92eb133c6ee867b11461342200c2cb0801256e77981108a231acc6ee94e9022d084e00980b308ba254cac8400f9cea02c4109800f0ee21444088494f86521a4248ac6b30bba1ada326c57f0e9e1b943b643398822233402d432d97b21e4c5ea43298cf6016c704431d8dde510a189c60722b509ae189826b20fd0c4e18e826b84d60ca418b91a884d74204189907c822b045416686b282d709ac0b5832d04c2253a196c16b232a09dc7e9416b84f209ec1318fca81634d5420383e113fa02c420483c902d6256c19680850fea074c35b86af0b2e16642718692865b046408884e3265e165c2cc85c70c9905ae20483c9080e0f8c0b58a88840b268454f416b881200040b58407079227f41f08205276a37541288cbd2c222adc5628ac70d5e18744cf420582d6101c20483c913fa02c41f182671ce608140a6845d265a2d1c8cf800b008a15fc45d84e9284a046435986130c0e1f0434283870a764a72102c3c904ce39cc3e38001101e0ce419683170ece1d94a6c820506ee087436082310466043c30986070d6616ac31c929d17fe25d20b5c40708120f244fe80b107c20f8c48a8a89000205ac08c811109d24cb43e38339101e0c5ca6c92c912f3007c00a80d8901f25c44bf81ec8673447c407833103db2d8c82b416b8812101c1f183c9151200041f0891502d61f1c0f68a9e82d705ac204840707c60f24544800107c224544fe95e7029a0ce43e345c5807a036219cc80f04ce447c087833115561aca0b5c409080e0f8c1e48a8900020f8448a89fd0f8e099c087803d0d6e1f040f68a9f0e32511404b801b02d64b241c341ed87222a1a073c2a3224902c6204840707c60f84058897904b607b41b293550672041c00d949300ca05ac133810b0d6e1acc2ee80e70d261c642d28f188673029413340e792f2101c1f183e10162380412d81ed06ca4d54133810b04b61adc13385dd27921a4c20f84850b32169488c8bf12d0e1c0a058c40712f2096c0f6836507c6138c073840901620004a5e86b304ce183c2e185c50cb22a7c88f96311e4e0ce24d0c793154502c62718585080e25e412d81ed06ca102400080b1159639cc9e4841f09061f1c35995190cda1a148ad851712e62a9ca6c89a1062e2aaa342c68502992b2e4bc840704b607b450fc36504cd02c64bc840704b607b41b2871d080e25e412d836503da138c20480011596039c1f18015030e005c08d80cb008a02c2407c32f143d02c62c2825b0f8e52f435985dd0b26456c40780b10ece447c198832f15552b2e042823102360ddc0228947954e1f1ca6c89a1062e2d8a0f6c3e107c64d5420483c7159607b42718947265e53240e949478b8e52f20f6ce0103a6171c56586af0d6e043411b81eb03da041c4a3869295972fbc0e686af297a165c2cc869292f3101c73a83e31511257e27e8cc892b7340c0e58041022124566ea82512c6a045c0888019002613ac04b48cd89c6134243ec4eb26e91f1e5b98ae68d0b456c9ab41c38aa20d64561400183860f1c5468001080e1a140b08793171615449818719275e4e3c5fa834d0f431f041c346858d0a1e841e381c300022a3476087c7080e215448a877507fa1e4c5c586fb170e20a433786b309d213ac2718b8317022e1405f927c90531544a4592792ba6587a3e3c8cd10561a141e381c3122a2a344ad818100021d1c1d892fb075a2da411d879317161544514948b0df62dec5c3870f09f21df443e865908f64d7c8ad864124f2574c39c47a183860f1c4f44685878e070c4af8b888bb305c4b178e9886c355ec20383e106ca32f46ea82530d5e5a742cf8ac3223103de756840726aa0d944148cbd1baa09444ff859f003207f407b41a5880e3ab49aa874d0b0e0f241e39405011623ec9fc8ef517d2176446e81210a965b64b4e40019892101c75693550e9a070c4ad83c9078e06949ff8715197a0d8411e800113d22a347088eb10aa24ad43e18c5111f626b459f836785c2537c890820312f10d863428aca834b0f1c0e18a8d1d5a2da41e489e912be06945c4836117d24fe4628810f0d650d861e381c3151a257c5c483c91d5a2da44f481a512b608f49aa8b7b0cee1f1c5c08c690f42461c1b38361225257f48be47c7a7064ddcb348b948f430f1c0e18a8d12be2e2433b8b850cb20f247568b6913d206944ad823d26aa52e420383d5087631a474f87a10f8e4d0443195b525f531a61e381c3151a257c5c48677170a19ac33883c91d5a2da44f481a5171624543a684e918a24d5c5c180b929422e1a633c01b0022054262bd6c90e1931469aa83c9078e099c282808b11f65a749fc88dd17d10696756840726aa0d9465e8dd513fe5a74b6480f7834a03da624c1c3078e2e3a4ecc55117ea0584981834d13b1311e09c8e6126cd30668d390eb04ea47da576c0f525412ba6976805b01c52b9e4bc90da95bf01140238362947b06b417390da92c7152c44f495f83860f1c4af8795171d257e0e183c7151a256c1e4874d26aa101c7568b7b16d208f4171879b17163ac42a893ff0e2a1b0c2ee8cbd22ce00048b4835f0f8644824acc57b126329d48cf450583962b4cab744e7a6761ce20e1c3c72c8e070c2738af10f262bb2273c3c70386)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x6141284c799b421e4c6ce4c7589d2120406692f118df1adc971951518db04541484c6b87ae4bea007c00f0cb931a61e3958896532cb43c98b2898a335343c88d4a989f2cac3c88b2c989334a43c88d26801f003c54d840707d62cb2007c00f0f222caa60fc8290ea215444148bc325d61214337864104960f32606c06727fd302e274938a95fb212c32e497d95fa25f46af4bff82ba3dacb544bf589d2038c041962a92fb2e8c4be8d6917ea1e6c6b54bf5ac862fc63ca8d6e92fb2e8c5f88d6b12fa1e4c50d8d6e97e32e8c32e96431ade018c3c88d6c97df0f942a8942d12752fb60438230972b1544a45940f1729248e49188aa9787160437793a8946713a45194abf8b0213a45f68abf094d2e560fc8f2b002205440bc4b8589ae016a5c1cbd70f2e2f525c0c8b10e6d2d0e5a187910f26370a519cbed0d6e145c2428a3296e703149c24b6d83ae0b848994b69a67615125b1cd9f0f2e36725a3cd9f0f32366a5a1cdc50f2e371a5a0cdc10f32371a59fcd9b0f36367256ccd8715b236d459f87911b652cfe56c8db50f2a36c4573c0630cb92b665e196471b0d2b1e9d3893a952b08f41d345f38be6313a1bec37d06fe190a50fc1452add25fe023963691f734041dd8d18901f49e43b5416781e209fc271816709ab046401e811689a709fca54811888df346c3c98d16888b575c58a43618f2230e2190d09d21fe0c848f84213a0fe470c19291a6840f19dc0d2c0f109c6134c26a85772c05059e078802502ce3c04076414f986a1e4c61c41219ace1e4c6b140b192f25342031c409079209341e4806312fe053ca1289cd001e27f41338b4729b2002c00084e9122a1acc42385810162101c3e38319223e0ea42539631090a20a422281a511f5018e0a783c90162003c4fe840704260934000846f06c2287c42583e1262a2a5428889750596138c3578ab7101e2b14041816f02e258bca2d80630a8a2b1c12b91190e621f645658c19229a04840d6820695972b2c405827512252b2e18a831929c92b1e0b8824f14ea20a4b5d4ab781523c9a54ad31504ce1f1ca6c8e7312f20114a6893c90632048437d82db223e04742ee86f70c51287e00789fd0792053c2038213049a11bc1b08001143e099c3e38e7312f23c9c0058b4729a22b1ca6c854b243e0c6476f911f07fa1d940b083870a7649da50fc46f13fa02c41e4814f042609342038cbd04a609446ea86af223229d440795092a350d8650f8a9504ce0d8454c4a9592f22684a6881f503f2152c48a810f1919287e1f082d105861abc13389a1102111be00789fd0792053c109824d080e022c47d82390bc6184c4078e7312f23c9ca68846f22b602a405582d10c824d5a407ca1f022111be4bc89a129a24b640fe4213801e101c0a783c913fa27349608505009649d435b86af0b2e23ecb1784e3034b0b440d28692829f0f2423786af0426053a405cfa521b209ec87b414f901611bc357880f001e0f244fe94050a0a101c0b996d3021e099c0a7480b901e003ca0283c913fa0d84282880a88df203c0079405079227f45f7846f06c2202e0b9810f155511be00789fd079250145f7880f0d56138c02d80b1156e000454a846f06c63c3455b800113fa0f24a028bef0eca1d9c203817321223cb4562958b10162fa41fe824f22325a249a4446f801e27f41e4940517de2adc2378a9593461e7c54a8266956f0f2412649478b365afa407c00f280a0f2405886b7122a144440784450c52166c4fe83c917de101c0b98f2d0f82251c0b08387061a25e4555c2670499251e1e48bef049a0c24237480f93fa0f245f793030d860934237c947000111162c086291816170ca4b40b1801e02340b9800f270602c44fe80cb088a05440ad934c82432d0c17b8b408163003c275846f1882003e73a824d0242003c05882668d0b535ca6940b1816210241e38685152a0004090800f040b447c10294d88d0b10240008121078e003c058879f29b21a143e38317101d2a666f487bb02212a5618483070e9e007c00a851701b11a1620487670eca39cc1e3814d265a1454a6584e9094e24542428684840b0c643e3412188120f1c00780b1256e04841028ad315292a5e80683251fd5081620483c7024202c495b800f040a012c54ac24d00022a546048c1e952b062c4a08317181a3f1a102c409078e048405892b7001e074c99085970b32166c2ce85c70d5e1adc3db84e3040a591cad58a95029a2a5a102c6af040a1a4a54bca890002309c1308c0d18112a565448a9515b22a7a54acdef1281048620483c70162011c681932f0b8e1abc35b9425021e036400c84070242566253bd3210ed52686008801901b1133e02b85d5290d0ce68cb82ab20590a0e017928084ff104c19c42798456178cabc426d906e2012132c4110826133c02d425f84ca09fc136825f04f24352136d0e504da432a13fc26516da09fc9304277934209dc7ec82791fe909de1418277237d26868db8ff104f648924bac4110826016c2718974933f02a48fd876e801f003c20483c71cea02c44d1897f0426101c1b2899f1de61abc4d88110933f0f1c55b80010499003e73a800f042732f41658406801f1abc00784091cea0f1c3b3876512fe4b3428884eb0426094475686ed040b2b04102400f881239d428884eb080e0d941e3814d001e17bc27186c912fe) (ReplayFast.packedGroup 6 0x190e09f814501e9122e310864282cf122c0b34c4f9c4a22b2624d50b07551346268805a988b15243769378983f1c647b74627a63a189a5fac05b01c92fc69e88166852b55040dc920905292fbe99d9542913b022c70b40778c02227403b4bed8c36556242fc15d0b12154476f885f0306514a1f6c58116b10e2609c8aea83df0fb41c28389060207bcb554bd982be01ec0bd4bd782224a5c04294a9277e4f425e9c56501ea066239dc3870e7608b44b545eb8a8a17acb3748eba7ee020c071963b27160fda42fc15d0aa21c643c6930311d64e4c281812910bd2e8e1f6966688431ce4210873c972f10ec9b79394972b0574970819903064d240884b878c3e55625a3c0671e85196e0b083f1168e067c32d80f100b601b25c1c41717792dc629785432d1d1be637c851696c70f2c0dc828f052a397c05485ad0b3e00440fe8bec95372a6c4414b5f88764e425a3c72107e23872576c3f30a4e524402d8aec968740cc993916a967f158432041a18f161e242a181a09657062c8404b298b660162570c691059a2b82593c28f12fe0a4a573c01b02b64b0a56cc28f2a4a0a4a12fc28f04be0932567c5871c4a22aa563cac71156214c46b4ac798e222aa19ac41306692ab639b86050c1e4acc99893d6953719dc02d445b88b6190a4dac5a11369283e343805b261d276699893fe9377075cb679068937315cc0cc49b58b4a1a324c8c011037602145ad41c181e2070249cc65f096d24b60ed87a680db0d642969405011605849709569027a038c967802506ee03a403648a7811608da43bc427167d1ffe2138bb289131224320449b807e229c04a442789362b9c3ff849b2c8e24b432e8427257612ec01f8551291621dc2c1815d0b124d3403d893902a258bc01181272ca658ec22586b70a8a183c4bec7c50d6524e695d84bb007e01ec0ae92e1137259fc3c889ba925b1ffcb238b428fff126c5738ba30cba2f5c3ff879117b1217627193fa8fff2f5c213849b1d5a214caba8b9716e22e0c2a895f911565b542068b870d86588a24dc42709361ffc6b489b52c8e327c49683e712711ffe24d87ff2c8e2fc23ffc65d0936109c0ae94772c8e24e23fec0832acd126e24d8775194d126e5d18bd3165625f443b8ad917b22dc49aa8b97050a39d45af4285817e0edc324823d05c60a143fe87ff1056217424d8c6a92fb3ab45ec490d817a1e9a482c0111aa1109e4be84271536591c573890c884f24146278b27084e2a6a4becc971651223e033923e90ef123c19647a186d224b21dcc745077116460468ace89971644265476dac224ffa2aac1610aa24ebc38c9303234a1ce41a687a113b1109e1f58ac6865b2b64007832d188a15543b684268f1b16247128c1c884f2d1c21395f317de2cfa213d5f307e221dc4c8815d0e9a1e341f88581111e3dac32e85770d22033407184af084e2ab243bca0f0cb91db62aa800f188a0cb456c89910eda528c1f88bf50cb91db60ae85892c4e264463c94a30aa21c646508c1f0b0220a4a45940f2c3e1d4424292eb12e60e1c5ca801b03f11556622832d001e25f456c8b630aaa569c69f85f72be62d1c59f85810e9a50049e18e13197a337468983cd047a0bdc3b6879f22f515565b1897d065a31140078c4915b111062aa874b0f4e05642208876989334fcaf98b47167e1d342a8960d2786145c6898cdd0f3e31245aa865c98935b7c6184b6392fa0cb4622800f15b2060469f8c491946528c5b1898b18a12d060ae84e9090203345a04c51a9462d8cafc89911b3e337461888ab0e8a11fc6894c49989217dcad388471a7e057432e84e91816337460783d7047a46648c883f7117a0f32624cca50cb931161968bb297df160470983cd27552d069a68c6e965b0f2cac44b0187ae08f4a71432d95b225f4196800e8087060c0218024955b4b8c14849b9937230724ddc9bb0049248e27484812a2a1ada196c32d12462ab4b238bd30f362f52556c923065a590c57e8aad165525160468944955b590c7088ead1c263224a00879f049a32f47568b8716e22f4c5cb823d05c60bdc8b34923865a248c0ae93350a7e50c402d8a1a9247248c5738b8292470cb4b21892315592bf62a88e5d17dd2ab619688e10cba102463a83d2865b0cb45568ac1194d2ab657e8ae719350cb61968939194d2a561e4882b152a093249ccc9f257612ec01f8b412c5a2c040ae855118fe19744fe8e75165a1b0c0a8824d181e0bdc011823d2c7645f2196c32d15ce2d0a3a1c82b25790cb61968aad158612ec95d855102ba197420484e927fa1eec49c834f218a1d0c622493998a232a43928c490d865b8449c8c44955b4aec25d803f0aa2522c2c48581108e3be4b17815103064ea441486eb15590cb61968cad9586593a655d15b25d52b0e9c7861d0aa2522c5614b0196023532654c7470e8a371a595cbd30f322f5a593cb270f322caa653cbd30f2a2f62650c581108e3282652c4e909020334a1295150235328e1dd8d9e994328743778b8099372f643c88bd6801f003c64d8b0c993f327c3cd87951b89327e6e087931b79326e4868c97ac8e2a6a644c58107924eaa5a0cb410f2a1e446df4c7f99de1e546754b2d9a461e54694490d965a1e54593400f801e2c3245ed5890796560437386f90e9a161c4238581117a132c985853517ee243424295eb0af6)) (q (ReplayFast.packedGroup 6 0x183c30d92b309964cc42808de10dc24b8c3e54de190a619c43079331256619ac0b58de312fe374cad493d7060a1fdc1fa920901d2039a3e5cde11c0e160c3e546e18dc23db23e5c0b50f95387608586b692f710ac615446d808211b439b930d285511b6020963712f611b498693789c3757c453382e51409385e12d82529c170eac31d8c489c131a9c92647cf8b8e1f3a700c6a70d5249423bbc7770e6d28c65188791145d37ee4f0879113bd37de2a6948a9be74d9420b94a29bdf491c8238efd229d378e98695249bc30a24a1c4ddb816e3bda6ecd68314d5375e355811a9ba31cb4958481b8cee016c338866b0b0e32bc5fb93310a02206a073c0e7205a0a6481340e7853a039a6e6cf29053a3d026e5c5dd0b8e18a26e3c2330bce5932628c63b0bce3142678ccf10471267e144899e9b8b22ec1c34dc3892a471c63e91c88fdf175c3f7489b804231fc06947ef891e18c46e984a304b60a248e3916b0b720ac432888a10f564b743f7889b041e40cc7898f469b8330dc3cb8c349b7f1ca43ad8da89b7b4cac2c0876b0ede54949f14db5a5c612ba027c047009e12ba6d9ca7f0f2229f22b8c5350ae21e126d8c79317c9341e6838c4a80e700a40394509a0060a947dc40af815e14226c3cffb24963d74924904704f6082c6f54d6f9b1a1e446c74d6da1563e5424a90a88fdb1fb48ab82a3209d282eaec8be92bb5281e5038793141535ae8ac914f0a0e41b26b4cf251ec612547ae416b852605ac1264d51ad263c926a6d50f2d0a2a0259ad48f1669352e04a80990aa2230a699cd331a3a089492a4d459e82098c7b14d339a3a1d6c11292509a5736a46cf8d811b2e52846c64d2984123d52693c221228929ee53d879314fd34966f987970f263732691ca7d0f2e29ea55ac791156909167a08f651e760a641758809100a1fa496e824480573d947aa8f3b00563d32690ca6b0f2e29a268fd249208e0e648c74d1d9ec61d6c7b34ce39ba2338a68dcd1b1ec208849114d1b844a088c7aa4d078f22313267fcf411ec60e647944cfda0824894219918486730ce414f829d209d31568c992510866412a36cc10f23911ac62dd848f0946194496891c6819f09f424f83ab0d5e136c02d80cd019e02a435886d900ba3c4c07f80250202181c30e86130306329c20493df0099255679982751ec51fb615282ab204d1f6e658822d1eba3ca40d182ab0cd11ac64aa8de08cd31f6c40382ea8a130b1428442a7a21e0be4926427d84fa0a9a159c6610d621fb2156c5d70cd20ab20eac1d518aa4134159925725be198262ac24d04ea444c0d887a5854a4b7a23cc25b08f21a9c12d8c5508f3495c88881b1005a1e9423c4c5584b631548898cf583620a949894c5584b60c9a3dac7b521811f8635386a124ad16b68ad85ac8f6b44c413a91548b83411c819904f208a068c62a92be864f4ee417c4055861e43748869113203e00bc193805510121ecc038430f84b61a54187802d24924c048e3430f84b6068c3f087b50b8200b434a830f005a096c67a4cfba39e47143bc82bd19c933d69dd903299e7172c1944b8380ba2e0a632c46b18c9211631d8f59058e397a116c061045a001231ac8450c692cee2e68b3b17e531f623092e698cb1aac4bd4005807a043c0024bd5910e1fba41ec10b297e13d22fac1b1107a17d25c1c10d012925ee2ee822f18f9131e2638c6483430fcc33c81a092e32f1c5c18bd48f97036c12c425d8f461f2a0f6c1ed12e209744bd429b85362eba678c03d27e128ae1398a2a99df096c00083d299db26ac0e5804b02e517ae3bd85ea99d71e3cb504ce9862a3f5a324c12929a1191e67486470c923632674cda50c963622673cd0f082e343266acd7d082e3622669c0bf14c112b606288ad02b6057c5b9433b83560cea243c4ad090e044a668c0cd2ac1333624a92469997042c1484bd789065a1a269c6ed02990a56a138b0a83d705a497081990aee060c6038bd72952134c14692090d5607ac11a4165852a0f2c6038164999317bc93d48b780b603c413f88b6860304f41809370998f1c4405292d3046133162fc8417293d330e2c484110826016c91380f109ae1e0c0cf4cbf90a6328a312c7610c49231646281748e4f10ac39394108483075c1b741d98e9609041d6415983b205621bac0cd2ad905660ac8374921b17bcaac45f18be22432636d563023127ce49180cd18d917d62eb89f2827717d48eb4039807204ea4b4c3f112d1285e1a48a16925f09ec4974cbb8e425ba216fc3e705bd22a603188a8996b0d1498a4ab785162ada363c7130d8d1c46084871099630124b5a4caf8ce219ac33b805b0b552fe6a00866b0ce2588402d927888bf153c22f45df8b2e177a2dec53d17f113062c284c0827716f409d4ca990ce52ca16fd6a305bd041614696b08147028c08245f58e4a47522f9c5f50be5236e0ae88da994f0fcc0754b59856e3b522dac15d25c216d204dc57f09d2145c04d891516b10a561e58294994705746454b858822104c5c24bfb87e63c22075c0eb17f532863768768993f4de464dc71518ea1bd4370930b1819325e8e986a90d424972644d22f21fe0c8c8f84c7f80b6138c1324c758a921bc4af1451d8dea1472638d3492b6514769b1851c98df4c34a034c51858e1a4a321c64307ed147637a81470a3a272c50695090e6d) (q (ReplayFast.packedGroup 6 0x16ec8e786b309d2042c06c903304b6252433040498006080c024840900bf37040a794570e9a4ad431484eb24990126001805f04063d8c204827d075602a46e0814f2b12034c06b924d0d560122101c00300be102404f404984fa012423c409f84fa0eac05480b9126637040a7876b28ae5624b5b874d09961b246168c31256a18a43088c2f193216e420e809f140a13ac06486b3059652b204fc69501a60364275825b2776443a02fc4091b82053ca2b874d256a18a48e484eb1409000e0019131013e1024107820d0082080c71689b10b8e000c89891550d4e39e473b805f167a264c6d28f710eb654546cd9159229e1b8c5878609011a1b5c4a28cd51d5e4ad2304cb3d0e2a386c6a58a0f0c124ffa106c0031d6d080e02f86f48007000c71e820d0412488a001c20f0406010402f800304121bd471692250d4e1b6420489b1167a1c547b895151d9a36242558eaf18ca1e1236cc6a70fea1b742048a668007083c101804100be000c37a8e2d08123f6c8e689b1167a3dc4a8a91c7092a472463291cf27fe1a647578d888007083c10187f51362010402f86f51c5a1b642048eb900062cf438a8d4b08d6472237ac4091b91153612d80d0841f083c2a646b98ed62cf20b8c1712101080634c91ce80bf0804898805f013f454c111914480bf1ae402f82011d6e1fd412d80412262455436b8fb922a21a5408686ab21a2409c3f6914f013e0bbc01a849525f91b5e08791508d7308042a6d1311a4e3cea157d4ad0cf20132100c20f00be1a5410082af041a082491190fd244a1fd402086dd0dae38b4204861b008226c43fa85c7244a3b9c35c92290eb6266c37a854d2cc24b9c86887390afa3a9c4be46f59c0e3b346c646b98dc61bd4a8a89231d9a1ae236bc40900821fbc36b84e921a2426c76683af0ed63a9236ec25b051204248c280e720824ae41cc46d783163fc2157c20121ba46dc10891cb081226c42e38041236e47341578e2d0dae47443ad899b0db205ac7ed86dd1c0e13a42a686b30c762fba36ecdc31b191b5e4d887f50dc61bd449186d91fb6370c35ccd6f13124aca157d1cd055e42041d791d10ed636fa157c6d902e3062c7ed405f9d82017c3de8f3b008239e473b913122aa1a548a2822322a6171c3fa89b104b60c440b887250c36026404a8d4b0a3a0074398933b2a2a4564317875b0b6e193c45288b50dae1b7435c8d6b069244f20b8cec100be44c48a2822322a61ef479d840902e241b41d7876b1a4105c60b882af22a11ef602f8d27226105c60c58fb880bf1024760805f041e010471687bd02e208341049223008226c430d8099012a154400e93971bb105c60b5820f1c7a3ae475d80410b8e1fd430d80951a96007402e87190e2a4cec819863b04960fdc67d405f9d82083c3de87ef1656083410492230082171c3fa89b108d6000c04c80950c52017c7f88ee528b605c40c5909a9657083c3f78fdb1c7a3ae475d80410b8e11ac04c80950c52017ca2d817116551fbe0b589150d661adc233863b136239842558ea51312552c3b547bd9d82083c69487ef041a082491182af9ba61aac00282890f7a0abc51347ef9a52083c8e691b700821a5410891cb1d0e1aac23580d30fde473a694d1c904124882107cd291e8e083c8db4d29841634a2760c2031d6f44c486082152289080e10090dd041243f2100c203040246da039c05700e53ad6b0481989d67242c49a4e818e2a3ac47404e2d9c5a1daa5c1d64716910abe0208c6508d62e0c157454d8a92153497148b98ac622e2757c56327c53aae3ca8ce49d5305cc5494ea78aca50723bfd2eb0aea1dfa752cd8d1d471e5c6c54ea19e5a2fa274fcd8f0f26362a74dc673101d3a66534879314d93a5e3b586ef2d79341e94c8a92921f243c6834e9587e627ba748cc330f3630d2741ce8318653726aec83372bb534966e48d249d1f47ec9754e8d99564bac2c094fd0aea129a745d3ab0e9a2fa42b0864117ed3a265f4945727393a1e2359656921f1e544874e838f3230da0efc5e703bd3a0639e854d013139b62e387b89b931e6c6e44e6b9cd6494434c92529cd71a7435192569a5f1e6c6974b698c1e15445b44e678e5a5aca1b0c361186d0c4ea2b83129cc7568c5884e619ffa493215ed113203e0af48854e5f83ea07dc00c92f49cbb58443c24ab5956a2aca158c52f294d0abe1579157224a0adc81342af9cba0abc158904e9cbb465c15d902c98ef011c77980d701a645ac12d80a50c6631dc8194e558c7617742e38e1f0d19388e16580ea8c2b1a1c1d58e231c3e185427946cf8d9e12aa727c76b0dde177430e8e479c5237da722c5d50bf5390635191ca9c7b472c10891b69c6b0d7c8d445fd8d2a47341d5827d21ba50e421c85bb04b6471c0d187e30f56221c327858f23921aac8e585fd089a113c277810f1e8d38ae35591c89bef38ac3b5499f9c5219cc4cf4db584fa043c11a499f9bee13bc2c08e0b0f46267c6da4cfd9c0231543968cfc9c67008442380d29c5f1dac37785dd12fe58dc0b580171c5138b6377942a9c570eac56c96bc9c5318ec4074e238cfe1a1c1d5827d1c3e02a430a8257019a13b270fc68700b60b2ca1446cfa5ce1b3c97147cbaab21adc27492e710a619c433b866b0b0e1cdca018de3261a326c294816b00ce1f2a6f0c8530ce219dc38a866b0b0e) (ReplayFast.packedGroup 6 0x1abc10680470146096c14480d1001252f4052805d0d6a016c01280ff05aa5242004c0e702ea0bac40488050fd24b740ee8837209a412c25a85d5001207820eed19303ba40b2068c0470d6e1a5423580d1014a234c069848f09ca18d435882992326463c2278a5e8d63015c1758809100e1fa4445888d03c221249284635a39a45ac8e591c70b5e18cc31a40d1808e11ac07385d7239a40cc8b591cb01a216bc41b86332665175e2eb8c5481a3473463b85d52395028e067820d008e1abc35b800301ae034464784e50032008405480e70cce024c051866f0cea19a43048c6f16c119a63b5954b14ed199e11b80028c3335147a3420d8466000a067c0030c0e184c30e80cf008e10041448479014a034c1068ed3009a49942fe86ab0cf246448e482992cb917f63c295eb17ed11e60018047080206e4144861f0c3a184c30380e708f217f4304c04d0cf259722fec0470bde1dac1068e330d9232543b7857f0e061af42fe887b144d17f66ff8e9f0cf6298c52f85390cb911e616d8b852cba3a2c6ff446b9e8e3d8c7a0829905d6202440288070fd24b744458cff096a029400480d303c2123c42444018c3a181c06b8cc701a20834054804d01ce54fcb2e40cf8006187c30e86070d2a07fc1d580a905f201bc01e947f08160344769804d04b6186420086b3019e06dc82691cd1bd6495a200c04d0d5619e48e4965d0d6a0a8c82441b780061874769804d24ca096c03783ab0c3e184c34a81ff0d66033c3c28bf70c5e092cb2e87ed0d6206da17cc23100050ae634a86ab19623d947ae82a50cd2068a122c9551e8d06a63b587372bb5028e05195892bf25972051cce31bfe4dfc53b402d805a1aec17c405f83463d72024c69b19e9000e001804900be028c0d4841d186624d41228401057211ac4878c4b0e2a382c020873d298e14c465d840c88d7107436e824485731074122840105723a0448742b99c1601047164245986618243b58c070dde1bb4a0086c9182a109c62681390a1a21ac4158b49260a30949c38af48353028c02f80030db1028e02f80490006028c20e82b8814706a4051820f9c12472202fc409041e1abc35b805f0092000c49982450cf219ac338880f140a043c3e5827c848b1abc32c87bd06c1083e02f8003041e0912073c0e72dad091623c805e813f186c2f789330489017e024805f0d5e027c001846b0cf219ac338867700b61bd43b5954b1c161746020942a88d71abc33b86591b8230bc3b595892d6e1b245028c2d186255644bd4175a39a44c48e591b7206645ac2d78e668133552c6fb405f8092000c04c81750d56027c335886700be11ac70585c728be199c265446b8bba1dacaa589b11c15017e35588670cd619dc2ee8dc10eb21dacac48ca92a9628144d8805f0bf9102e13e83ab007a0834a6041758132012400186b308d6446404f8e891b8231243fa8ec31361027e0018409029d026602480030132177435586790cf619bc0a783a100b6018c3b58e8d2a9626c46fb948104f9026602480030d6611ac04c8e890816370204cc0490d6611ac14b8003029e0e840318c07013222144f14049800601240ba841d013e17444878eb1155d174600180490ba205d404f841d0dbb1b7438b91a5155d100620e8c330816243c3b586ef080237da04fc09f083b380472091cc82eb102400180490ba210743f783610e2a19e45548b450aa2057439a8175075e382a3f7c6b70cb21dac36f86ef0dda1bac6fb83290f7a018c3f78e2d002e267a3f7c76b0dbe1bac1948e0a8f7b1dac37686ef0d6e30445028c312ab250942718139185630b49928c2e883b000c20e8dc107421bd620283e50ccf0fac4a84661a39a3d1c8e591c7099f16bc227802f099d0e8633387970741107602486b70ba21964001876b0d921074aac806309d2138c615814f185a30bcb5b842b1861175e989888c8ba3012400186af1cd60ae45a484bb155d0ae6001809f98662e0c15c4049800601248aa91310d4e027c0518661186624d42ee86dd121e312c2058e0b0b8e50a4a0985d6813f012404f83378d564542193d13122aa1ed419390c0813f102435985ef000624cc04f861b048b2814b3684e909c60cda04fc04922624554001809f1b82053c122876b1d12150c1d7929b1551012600180490ba21b6633085dd08121b6236ec76b0dbe1bbc3758df70c763acc71446d99d0624cc3b586ef1c8d19861008409186518264878c4b2b7210341f596648ba3000c02485d1041f083c20486ab1266393c1b08679180647246f08e0a8baf0fac20645d1809211e630d85ef00061acc20e8c7f09d2138cb368409066f30ac6168c2f06c21dac37686c90a7230c2024c0030092372420380a304021f3c10083ab0596382a100c7e104024732051d655066e0ae2024c41d0092171c0518dd700061acc275939d081209166e08be9029d028e20e80a30092171c001897f08f21a546e9825b05e620243f482890b8e1acc12284eb0216015c31480e70ba20782122cdd304b60a2412240a3883a012405186ab0bae04540b545d78b8e000c4bf8479881237040a7876b0dce32ba051d1cd00061acc27480a31fb6370c6168c3d00c61e5c61f40a3a39e175c0858ef32066028c8b5441d8006083e2048a0483ab09f434a86b3021632c423c81d480bf027c02f420da8ae38cc6554203a39a)))) (q (q (ReplayFast.packedGroup 6 0x1c406684dd265e016c7628b3d26621e1c72a80e72be219fc1f9930d0bfd01c6001841d0c42185c10085dd041e13b477980e700e2242c2d4880f167a1a1caf840718cfa1a04755402f80b200240038003132608c411b80470c16185c02f802f019a03149978ec5167a27649988787006a377416a8cdf021609148e4403593b200d42d5930d26524de49b183050a5a2de201ac63b0cfe00d2017c0090006001c11b86210c1608c44c980591de600bc276810b01ce337c16d86870d02203c59e402f932607fc30586170c424fac8e48f5f249a49142dc8cd5005e366ca8d8b3d0c8e36944ec93bb0eb6443c9278ef32d22464414c8cde80b300240038003004e1074107862109ea129402c405f8e621c5435c40598f3257949d58a6a804f001c5334009800e576c6038009004e0424087820f0055009e00182370012001caed95d90e9a1dbc2bf85810ed610e4603800303fe4ad4a2b927f089a009c0238ef3006e0804107810b09c2039c02d85c90cfe19a412d80590d4e0ba48ca826d209901667a3916b238e40cc02b802f106e525201bc74d0ede1604779857f0ed6011c43b85610172264c6d18d610302311c68a81b92a961b9c9e48641141e00d60738cde804f0eac01382010c76242c35e878705964a94270820e804f009c085802b976a59045874027889a47247af924d221e491402b82751ed1002600395db2bb21d343b78581000607fc06b825b004e51fca6180a9075608bc20e8008804f001c533841d0006001caed95d90e9a1dbc2c0857f01ae1dac95a945724fe11340138047051206e40698703014a1af407387871d2a1722013c003000e576caec874d0ede16042bf887701ae299c12d81ff075602a40698045004e13c401587e10d4e520c343904d05461722015d0dd1e8e420402b813900e9009e8e48e0914cd001e00181ff0d2a001c0b5827d004e2e1c01587250c3a2ae435784e909c618ec973805b006a022c042810d280e172c99d873d0a6200dc02c805f24a24134594924880bf09ec6f78495161100de549817103320d54b0440358cc2017c01a8ddd04b60bcc40488990f6600dc02b802900e100de7b08f5d0baa16cc2fd402b804e001c13e8695000607fc015822f0d6e13a4086952703aa016401b8def05e6201c445807324a23bf482640738b7212547518656806f09dc13d80bf04064942015c003005608da01ac05f006e37bc17980351012201c3d984b1014601cc22792512c36412a051c0d11ec100de6a8827b017e49448269249054600da02fcfff20023c942678ffa8057009c003956d000e09f40018613004e2e1c0b5869503fe4b9c08d86ab09c631fc05a805f02ea028c0d882f310121fa43d981e100560134b2e82c9099507861528f652496015c0178070836309ec15687a524ad028e28492df014505d60018007004e2e1c13e92e702361aac63f805f02d6138c05a869503fe361c3f682f110121fa405182ad00563a946b4849503c100ae34a81ff0eb21dac6038313073e257c957802b00ae06c40ba9256855b028c6a8827b03c306c492b40a39e4a06c4801405f84fa47348db8fdb238e12547528e9f0ed60c4cb5b9545255e38d469d4027800e09f40b58003004e1adc357863b01460784a0385cb00be136c02d933b281e275202fc27d03c2501c2e586af02d618ec02f88e92675017e979805e83c31adc15381e080b33ffc8008f8129e616bc02c42a79a4229a43c9958914d9078613e952703c1080e3968d8a83c3298453481dd9d9a1cb49288ccd1ffd07568e691b723963f6c6e891c68147009c333405f82d61abc31d86b727da13bc4748e9b1bb1009e003827d0006181c309861d0c3e017c0dd802703aa001c001861d0c3e09f402f81bb004e1aac0dc92e711d234845348a610f260c4c7668a6d2a8a5552013cd210ed61dfc383802680bf000c003827d045e187c30e86130c0e1a540ff824d00be1aac05181d589b6016c6558d208147334c2778fdb20023c9480184b30a1218c4156405f84fa18744748d210efe0c4c59d80279cc22982003c695000607fc0518b87004e096c066805f05124b9c00386b7107a043c073866118aa175c068cefd1e51001e00180a3004e033402f828904b61a540ff861d045e034435591c905e620243f48007249a015c34a9191053218243ac817583c2162c2c78de681a3000c5c380b90d66042c27180e705b6597466c8dff19c2335c66d96b72942337202fc0a3000603440518027019a096c0018b870d2a07fc9f581750212042c02f41758146009c06680030c3a0eac06480c304b609fc0ba808b2952043c359863b03aa182414b8e0a83ab181c30985ab0ed60c4c9ab954b0d8205349b88a9282eb2e1c9f5869503fe05d4355805fa3920bcc40487dd054e017c79941758d6605d40ea82b91e6505d686e82031e8d009e05180270d6e043c3334027804e028c001861d02ea02a40678ef282eb009c001861d0c0e011c051817501b213a435981dd0c1238ac122c299232107767398e8c82eb000c30e8607008e008405280ab01ce05d416d86090cde19a20bad65d1bfe23b433440278146000c01380d19b6a1ada013c0a3075625d405480030c3a033c4bc94eb29521acc08583ab015209340ff824503aa40cc02b80d9004e0acc8e740cf89d23a3c15786b281471a5400181ff019e) (ReplayFast.packedGroup 6 0x1abc11685e30bde05c4038861d009a3a7c3b58c07180a1b242ae855f0afe03440ce8dff00e606c43ce83f706fa154c0b2846f1c1a19940eac7931b2906c612d86af03fe1acc1168cb10d2a0af42e0830f19f60aac7b2407393423c9c03981fd089606da0cec04d1de602a4161819d00e6092c2d5954b0d8211bc706877912c103466cc8d830a723682039cf27072501c635781710d6600dc2758c7f000608b42f1862900e21d744d3806b00d21c649d784450ed60e7c3168c0480e3000c35786b302e2178c01b84eb0c5208b403896a300e501c601d800305861abc35981710bc600dc275862909d231fc0e488110022006c03489a103e6092c2808ddb101e2da42224037807602a400186af0d6608b4038803701a206c416296052a3d06c600186af01a200ec03886b3045a184c30e803701522e1493284cb2a8a0b0c5ad8011019d034601b803b00061abc3599663170a299405794571a4102beb318b850bc64cc426595450586269a01bc03b00e202a400186af0d6608b42f1817101a2187430f804d1c76301c1cf8c05006e16b42af85610afe13bc02281b1058a02bca8f84c5036f05a40cd817306fe3a120d8c4d726e62752068c6af02e2000c2f180e701a224143ae4171a8ae183c02640d18076000c3579663170a178c07380d7049616ac6ec8a6d0ed61b7c06840e78012376201dc0030d5e1acc11685e3075608ac02385c72c6e37b423280e718fe13ac314966d007605c422241759e8e373407f4171a75e15449fc965e81ff3d1c95c8cfe81cf1abc00183ab0456011c2e380e701fe104402d9431113503fe2f193310bfa5514482881081cf1abc1d585c7000608ac2f180ff0eba007407340ff8d5e000c1d5822b008e58dc2f185c702e209e403280a501a600244b7804d083603fc38c88bb03dd05c635780030756171c2f18b8501cf3764536803b01a31e4c53440c198ce285205ac5e30eba269c00c806b00d258145129457167901ce9d78a9280b31914549403d967a38b4aec403b980a456c59f880e806f1604602403585f627ba014d5d91106576a013c9110d1e4a4c3dc400785f62a4a001c409004e1c94003915522621a9c00181ff005209f47dc827b006a454c17985af006d00d600380291f7209f40b5802722aa44c435380030c3a188403980b51b1100a6003915522621a9c00181ff006a00ec01e823300b200a40848a6680b30164038403d807600f401a8027000e455489886a71cf239dc00181ff0d6e1abc087820d00e200a439b94bd014a0174a6185cb00b61ad401280ff093e129419481830d7d00ee3338035804e001c8aa91310d4e000c30e80350dae299a01ac0070006009c8aa91310d4e00d401d810b22a100ee30e8a66806b000c013861d000e455489886a70462011c4c986170c1607fc01480a905123bcc9978cab006a2cf201bc809100e226444586010bf6113405a8848805344c48928263204e039c20140278812001c8aa8003005200dc13e8fb9004e08bc8a986b7228a1cb45348b8709d202d46c540378052001c8aa91310d4e000c01b95d92bb61d343b5876f0b0215fc43b8439229e454466a810f0122276a01bc029000e00dc8a986b7021e45143968a68806f00a401e800722aa44c4353800303fe08bc309861f21821ed42dd824d006e03349dd84350076453a01bc007000600a411787b5049a0eac0548607007a4554069840b066e06da014c003046e001c79d915522621a9c00181ff006e09f47dc802704f600a430f82f31012201c3d984b1016a37e406040b5891e1254973914e806f001c79d915522621a9c00181ff016a5764aed874d28ae4ad401b8326816b000c3098607000e08c402380b5014a4544355810b00e2034c20084db001206e402d804d00ce17f2067c2a701a502d6003915522621a9c00181ff204e11e4219912501523bcc14480ce8147194c2c68656810b53fc3b7407181520a249694009908e32aa003c4090006001c004816b04fa009c038822f083a06a42e580850146264c9ee8c0719561c5c2f682cd0055021611781a9010a028e59e87150143469458740859b121bb47628d9b0b9a345409c8d6d14ce022c0a64071800e0024013827d02d6000c0388201083a083c31d85dd0c2e017c48585010b521b844078b3d014239549988e1f097e01d42c184dd0f3229aa03ac57b01661a42038c0070012009c13e816b000601c411b80739326182c30b862114ce32ac59e942913b20b2c95284dd0d9d01c60038009004e000c53382371b12264c13e816b0c16185c31092e71cc235a427684b300e22cf4a9689d880e3264c3b586ed1c52203c6cd862f19aa471c2fa924a804f09f400195d92bb61d343b785810afe1734013822f083a368c0ee8d88804f576caec874d0ede158413e876b0b9605ac0138201083a083c31d85dd098e188c48586bd0f0e0b2c9528f0b005f1e6c534402784fa05ac0018a67046e576caec874d0ede16042bf85cd1b12368c4c9876b256a3b340138d6d176a012c1aa80e307e2554a013c9932bb657643a6876f0afe21dc3b5813102722c3c68a8b712a9618ec5054009800e000c004802f004e080420e820f045e182c30b83ab0c76242c2d48e29167a18547054027805e001c001802700b3022c587402f8012001c0018059005e080420e820f0bba185c02f810b05f2)) (q (ReplayFast.packedGroup 6 0xd600480272bb22ed401e8009004e576459e876b1d8a1bb46cd8d150272000c603803500be36f41d7932b1ada362202fcbb52a4a00f65aa8b0e806b2ed44c983ab00562c3c162806510be2d540fa40278006009c0b5827d007a102401a403d84021074115827080771d7402940278812009c001803b0456107401a403b8076000c42283aa806f0ce45a140358012299a013c003007600d401b87f727a6000c01d85e7006e07e44828009003a006400885931222009c2d6841d1b6500de01a8003006e00ea01ac0030076164c2f3800900be1fdc0fc801103be0eac01a803c80bf00ec00182c70756011c0048055083a083c6e485c712fe39b402f8e2f08d22cf439c86e3141d015600182c707560b442f380091866264c02a8e2d167a19fc075846d0b8e014a02ac003058e0eac00487cf2bb657640d495391bed014e68d91cb236e089c7a3403b881200241008a66806f0b4420240098812000c01b80550d6e00ec03484e900120b34029822912b5014e01d80550d6e01a4aa8827c8013015435b806909d2556401b80090cee016c335803b03fe000c2f38695075605ac114804725ce0524038806b18aa33f40298c6f280e4c8412d817505e62024402889925ba18042278d1e80a71a5430480531cad01ae0358f4680a7315467e80531b9901c600180550d6e00dc0b5814900d2556427483ab25ce00ec0238229001219dc02d866b0cf207fc2f386950ed62fe4334825b02ea01ac62a8cfd00ee33842278e5680d740cc8db91c723961cb41414069806e002433c80030bce01a416689ef05f606f40fe4069806e002433c803b00aa1adc00185e7075605ac023814913de0bec0fe8019019e57e44ea40098076015435b8003006e01c400484e32ab213a462883ab02d608a4973814900d201346718d6f1cae37cc2a4873d27f21112034c00900aa1adc001803709c631440b581492ab213a41d58047007608a403885e70d2618dc2d2859900b61dac603876f0aba157c2bf806b1d8a29dc034938f03d62a4a034c1fd003601a40a883f7141a13da035c2290e0606e41aa89a1280a07f422581b7152500266ec8003006e00242f388e900d500266ec800300aa1adc01b816b029200ec1d58047045201c40ff85e70ed638cc2e580090b5a456c04280d7120a1dbc0dc81fd0afe29d4039880f282a2922039c3ab0d2a37fc2379323255e395c135869318aa33f46e684df00a501c601d803700060b1c337867b0756016c038804d280e172c99d940f088901c601b800305a20b1c0b583ab008e19ec02d82d3254202e401d8229035619bc0f385e70ed626dc3648cf32a960484237864d03022a4c0b9813103261f4c40b886f067e143417b8d3e8077015435b8003006e179c2c9803b0cee19e4335805b1e5607e40fb81df0022006400d82fb075605ac4f7955909d226840388073038e2a4c0a9817280e7179c33c81f9003219dc335848d0036164c0fb82fb030e1c84008805b03a216ac998881b0606254c374858280e302643b5403b800600dc02a86b70bce00ec0b582c718a207e4271801d1bb201ae7148e988077015435b8003006e179c01d82c718a207e426d84e3120900ee00180370b26015435b85e70756011c03584e32ab213a408792e7007607e40fb869300d216640e88071009a338c6b78c1f1be6395a038c3ab0ed6301c1d781991d5100ee02a806b2ab20eac35b84e925ce000c01b859304fe043c0238695052e0b44950803b0b961dac1b0936500e2186407f407180e234cc5dc4071a38e113c8e5403b806e19bc001859300d609fc02a83ab008e00ea035c3ab000600dc02a86b70bce01ac0fc890509b61a4c2cc80e680d701ac2e5876b1bb101ae01b867b00b619bc023800300aa00ee2f381d1065200ec0268de30e6d015601b8055000608ac02cc3ab058e382a02ac03700060154138816a80ab000c01b85930d56179c02a86790cd6219c3ae89a703be004403582fb075658dc2e39331195e4f5c2808de300b2372a02ac03700060154163891680ab000c01b85930d56179c02a8f2b0232000c02a875d003a006401b85e70756011c0b885ad1bb101561d5897f08ca374c12d804702e2000c01b85930d56179c34a82970cde0ca433d85010b5200ec02683610c36378c99d91c900aa01843b888c12a62058441f405581fe0884910403b8dce1daa01bc0030d5e1acc2f1803702d609f411585c72cc602bc5c2805509d613a43148c7d013e01c401d875d134e0044b1b8e2d183e35bc6f98ecd1ad208848e3403b800609f411585e30b8e00ec31440718456178c2e386290ee226c4460930306aa269201dc0030bc605ac13e822b00760b0c2e384450aa201c4125933b0b56140403989a502c20ebc0bc40739bb6597a038c5c70456073c008804b18e6204202ac00302d609f411585e31bb23a6402a8e2d00221d7202acdd91d3200ee74b824b101d00de00186af0d661a54658822d007600dc63f84e902163bcc038807303fe184c93284cb2a8a0b0c5ad89a104b601541168f471e661f6c7b2407380e200ec05486af000601ccb0289a680e700dc63f86af0d66000c0388a6509d63a246e0803b015e170c2748ef30216138c11680b9058606843c587890a5e158c3b08d2b1a3a1b348e88217222901c601d86b3006e13a4779810b09d6138c63f80a90006) (q (ReplayFast.packedGroup 6 0xa45f281b101d607ce3ca8bdc836300a469281b101d600a42a881f30f2a271c4018a8483e706c42a880eb137e200c53e41eb8aa2260c4018a5a836303ac59880eb00521e5459c41a1a5c222dc9a4418987c61ff4574412f80522c52075c0eb0f2200a43cc8bdf00521e644e08b33183a29fa075c0291a4902be379942e805302bc01480eb2c8604bca828335115504be057802901d6590c09789ed025e03ac05780291c223ab43649643080e06041e283b107aa279c4fa89e5077227e2097c0eb015e0f140148e1106a23ab41a98afd11be590c7588715280a24fc9838173134e1ee40af8e5d049a099c3e3800519662542057c0eb031202bc56781b1176e03ac0c480af159e06c432d8a68815f062407580af0aa257e438a961f25e60d4c09787a910a622aa097c017115502be0d88bb7034202bc2fb81b11b520624075812f03d606043a28a69028e367427c8131040e4e4c5a08d951afe362ca13893683d707ac5348d4319c230d40eb89992726236c0b98d7f1b3a2d04ac587bb1b1624f48ae41eba80a29a2097c0eb036204ba0eec0b902e106e684491db0a0e47aa0c4c189177206243cc8bb4834306c46b1418981d6576c0ae8715260e0d4cb0f412f942229a2075c1b9025e03ac0ee95052c8e0cd40c48aad07ca0d1c0d04189825e591c548812f03ba591c1e281b9151203ac1e29505031207ac2068ab283d72a2c547823d05c21c344e481f5153245c427489a083bf0b848b441dd83d6591c097ca93025e06e44b44189997a1db2097c1dd0e2a2bccaee8f7125e62a4c58684f9160e2c4caee83b113162bec568874503020f5c0978b0913aa081c585818908fa54ec199886116b104be09789d4837306e4aba8a9303ba077c0dc93e5068e1cda0efc1dd0c3a57720dcc1b901d6077c30e94070dc61bcc0f7ccaf0d5d077e0ef81eb8ade2a820efc0eb0e2a5b9c07583eb0e2a51cc3aa87530c16185c4858907285106e61e88a93037207745898799161e18744c58dc70d5d07760d88b10837b0b34148412f89d204ba0d8c725015e1e5c126802917722c4c53588db1b3e4e4c6c095db040e2d046cb8d2b1d4a10ec0c58cc5272230dc2f7889c823332f460785431cb902be12d802907a102260a381b080530f1412680eb005202244e18be115021ff4a634089805203ac0449575015e591c75680f917520f145ce8b77047a25441c782e103ae45a472f912e81f30f14a02808b069e547c5ad8119022200642748f26815f591c4fc408981d602243fe80290f3626fca638bdc811300a452d80eb005202bc4fc815d078a02246078a7d07d628bc5808a4e811300a453e8029015e27e4075852700b60fac0ae819f01f252445278aed17fe050c0448a090c5617cc0de40af805203ac1e283e51c321c844718161015e0d0c4fc8f6b2d4a05cc9b694e704cd00a63cb80eb0052260450d8ba6805300a43cb80eb03021d140ee96472aea3ab45cd8b7518d620bc4188833105621bc42d88c90faa591c7568b752aea2e6c1d881df09d207bc0a381ea83df50140b9840d0f762db20f5c42709d20ec409881930a1602e420a84aa83c3153c9c1808d2cd256945b941df978e310405f864b093a1d8c20a892112e10776b2389f680531e5c07580290ffa1e644de94c717b5071e11e8366838b4d8405085631d3906f617391d8836f0f1412640eb81d6591c55040eb8f2e591c54f40a18cf24d841f4944701d6158c05041b18afa10b20d4c41708761c9a0d0c9652b7106763a1886a82eb04c499f87c882e3509c42a929482cb058422d8386825f0f4424092e313e5040e6c58d7f2672367207fc7470759039eae88b1081a30f6c5b740cf95f60f6457940b59776040c5c940af868a0e12050c52f0f5d027e0a78063074102669fc8a9280a7014c04acd830f2635fa042caf10f222bba03bcb1500e71e54587406b8a021d4c035878680e31a1c02d8e22805f00bc533406b8b0e1e0403a406982560c1a013c0271b65017e93c84e680b31e544f0405580c6035a029ce9f082e31e201ececb152500ee208841309a100de00a8306804f1e5401340358c3a186c04a40299a5e348a013c79915090026597879b0f262cca003ca7b0f2a1e6c54140038812009c00480030052080420e820f006a08ac23a85c71b9239b471784e1167a016ca1482d12da625ac0034035800600a402c8200805300240018035007a00a438a80370456028201bc03500521c5401e85870012000c619803702d609c42b887852cca019c3aa82c304a602d412c81c50e7a0064a988052806f00a401e8035000600dc14482710eda0b0cb324037801200a401a8027000600dc2c9803b0fee0bec5da403b800600240138035007a00a40238055006f30ccb32805f19be00dc03281090075017e1f98bb4805300f401a80090006576c6d1874d0ede16042bf85cd1b1221dc014822b045207740ff80b9008e3bcc6b08181188e34540dc93c919fa01aa014c03d0012576c3b580350e9a1dbc2bf92af0abe000c77a8c070b0e264c0138c331b920ebc097805f02d609c40148a0b2a8a0b0c158405f8b963304904806100a500f601a800304fa0eac054805f007a0b1c348403d807a0eaa02fc27d075600d400480032bb6301c42295db0e9a3bd40148a0b2a8a0b0c2f481fd00ca06645da403dacca4ffc16187551891) (ReplayFast.packedGroup 6 0x3a600283c7117a35da072c005078e0f2c2fb823d02ba303c1fb88b7033e03a40ae819f2922351c5ff83d7187237a407c40df81c600141e383cb0bee0ec46b18995132e36746a18d7f047a060427c83d701ca1d3445488bd1b2a362c21d847d017e105c24c81711932215442c874910564dbc427886f24ce0e9c25b84b908a2142c292811f0cc6037c2d88137088103966b18d4307ae0fdc6d5819f0e1e03fc0789341041a3652071c005078e0f2c2fb8ce119ba335c07188a9117a336c3fc8cd881c71e4c672406d806a00141e3806d1ac202be3cd8d6280db003c01a805d00da00141e383cb0bee08f4906815d181e5764970939310ee038c3cd899315ea0394a029569027a009407480af1b12335449e8f27017e3f3a072cc571d21038e0368005078e0f2c2fb823d2bb24e4c6d18d431afe0b8c1eb82851b16038c06e80f11b2a10ec32f807281c700141e38999015f0574970819903064d24002874d0df2200c296852f17d205cc0a18353004a3c8c2f383ec80e70afcb4d84bc80db00141e385c880bb00d400283c72c4e3a64002805d2c4e003c18080350796057460783c70bee48349c992e1116e01cc0578da11ace36ac6c1823d04023b7c03681730a5a30e40a185f9004a03a46498577119a36646628d8f09d22afc8d040af82ba4b849c980052c4e0c041e383cb0bee48341d88793024231e46bf823d07b6060410080ff02e620bc4198131028621bc3ea944d004a064c6c580e901721604274848680e700141e39627006a37fa02ed673006a0a840024035800a0f2c007815d181e0f1c2a893071c264fdc0a18345069e01cc1fb819f00ba1c4405780e3006a4dfa071c5f712060dc4342835d2bd902be0ae80051c2615449fb967f034101ce0ae9307068a15449fb80050dde1c640db873a801f00141e38a9313aa039403980af000a0f1c1e58b150232038c00283c7079617dc45e8b09017e22a45858afb15a208f4588818927962c1ca5096c7001d06265798ad115525b240eb92ad2245038e00283c7019f2c443cd8b0e815f01cc0728005078e2a4c00283c7079617dc58a8ad115f62bcc08c823d015e506c06740af800a0f1c57d83cb0bee2b4411e8af312021bbc58780e3015e0a1439b8b090c160fb2071caf315a217dc067d6c90e1a2aa2039c005078e03ac00283c7152603944ea800507960f1c3ba83f7072a22dc2fb80cf15a22bec0398af3047a038ca0d801103ea2aa407cc1d7224d039600283c71526039400283c72ce62c52072c0e5000a0f1c075c7931621039600283c7152603944d98b1481cb00141e38a9302d21c6437783cb181e2bec50e89d50bee1dd445b807328360c745c0856503324c241c3834315a2071c554402983c221f2002c02901ca00145f2802901ca00146d680e5000a00a4542802901ca00140d28dcf167200140148d75078a09340758ac119ee08f40ae818901f2303c6ab8c53071e077a0d2c02901ca00144e38c1d1671039600281b1177206c400289f9034a06c40fb80e5000a07aa072c3c501ca03aa0fbc1b1000a2ee400281a501d600a465681eb8f262f820d8c1b1000a2b045358005133606940148c1d009906c60d8802903d6013400281f70f2635c20fbc1f7005235320fbc747034a00141e2824d01d600a43fe88b703ee1e4c6a993ef2ca61c3c9a08db9041b2344aff41f7916e16fc07141eb8362001441c81a5005206246a641b1834a00140f581b1034a1544002802903ee09341e2899b041907de0d2815d260e0d3c1a9855102f659fc00280eb0052096c1e88c0f280e083c3dd861b03ee1fcc00e87a1038e28220fbc15d034106c60d281b701d506960028b13042e07dc0028b13000a2a840758005078a09345818af715b606c43a3870f18d64d0446895ff0efa2c8c32c81a513bd085e0028ac1154107de00281f7049a0f1458941f7800a07dc55041c99e422174abf80f30cf6022c96681c905b508361fb815d2c8906de98193af06a60d140db40e58aa21ff4203967f17b2083c10687c10c1e039442e80f30cf64b3416d40e580b600940728bef0cde50ca04bc4e32afe03cc79084d50892025a002c029000a085c113c7911755085e3c88029000a29743c88029000a26145828c1d0f2e35ca097c977183900160028029009a04bc3c8800500522eea097c12f0aa21e440028029133a200c53641b78aa205743c68719118e4e8c1c3861d2cd504be3c8812f000b00140db420182c25a8c0d0400584b60f443c88029000a27ec0028791005208043cb8a82840308040ae825b1582303c00284bb2576110c1a78266800b08041138245042e03ac203802907fa1ff412d820d041e022c3e087f5081a4314307808b00f659fc2a884e3021a1aac002805b05b631c41278bee848b00a41008791044e03ac203836902ba096c4258c0f01f2091411e92e10ffa1e5c1d08d5505c21c348b895971531091642588b7183908a60b9834f2a3d089eb1680eb04022b0c10bc79100521e5c5f1420fa34a1cdc1a98f2c841b15449fc889102e5080e0ae844327b605ca100c2010f2200a4551420184b60f4456081f70f2e1e443a280eb00522be456e8b3518d62784418885b040213a42718b1f164a02fc3259380840308f412d80eb005214448b882e115722ad20fbc25b2c5a0f420d8c3d907b62b32075c1b101d6))))) (q (q (q (ReplayFast.packedGroup 6 0x1e7c84b86a720f9058e3108aa8813702141208ae2810b591c021c283010a0904571821902ea07045798b151202010c57d827f01364e1c41681630a5e1c5c389882f0cb22fb43578b0910de4d7c583873117fa51345864283810a111213fc5f703920ef40014277836e000c47d83bf076a35920e0c08504321c6404dc085088a0904571821902ea2c54480804315f606043a383b5000607245f68b0701362c3427c81631612513443580770529058e27480cd117228ca04dcbed0dda4cfca8d809b18ea232a042c04300c6058c042962d048201dc0e08b05164a2b04031827703022ce43a28af915ba0f5c23f92bd156a20c430e8865170e1abc55c8b190cb213a4a088b1e8383090403b80630f222c8ca448b0315ee06041ec8747105a4e1c32c8665106a56141b48b1d292211f41838ed90ab502160218063048202120b3cd351a61058eac98b3480ef138c03b854102c6059a03bc0f125c22fc2021c077158258b459b824100862bac5998af515ae2bfc9c3882d105e1964332800910de2c840789291162e2aec2138389289a570458d404384822cdcb1688b70f2a2b745828af915e20ed400183c915920a1458f858104fe03c426e81c12b7e14cc223891122b6010a13fcadd160a2b2411e82e315e22be417b868f164a197c8d989a322e909e638783dd1a8109de59c83bf15e10906072824113a9094e6b183bb1b51045600280cd090213a435b89150526094c233811484e35b2c6a1426d819a1dfa135cd890f2a363a120c24101ca001413582191622033c3cb820716262c2cac48e2103ba5adc58486c90dce32bc58686b30d5e13ac2f78539160d09ae12080e5000a000c57d83bb2c1a2c4a129c00527a9091624084250fcd090607285f7000a000c1db8afa8453351c3c98d4284332c443c98b14842f000c1e0824c813f027c1d9404984160122107c60b0eed03fe13d80fe841b00147624201800a33ba0fbc27b0615025e37b809683d748344b141e78e261b820f0c005083d077e002830c83bb0014a2441d5800a0f4a0e4c005079906de00283ce83631d3c363400b800a002a0d2c0051a05054e0a9814a8137211c04d418998d222f20c2d29f06ad05fe0b08c4e82e3140c5734143807e176209ec0050a0904de1a38972823f16243f541198a761f1207fc94d125d03ee38b937a81f315fc65040f583c60862077c0fb00b603d2076d28303ce32e416b40eb871e0902074ca5d076e288a06fcdd52dba037a072c0050811038e1db800281bf160496680de8087120c26e80ed26b2061402140df84a609446ea80b3095e1664009895f086d02fe2a194ef0f0d025e217851e80bb186c9bf405383aa3662014cd8b0f363622007c557127100160298005078e24741e585f7152648344f7800f176601745da8029175a025c5d880bf176e1e4c3fc8bbb2b0e2eba05fc005241a0f1c5d985510dde2f0c5cc8bae812f1614ae1957f09c6217407985330ac215d408b84d50c1900a600283cb0051017600283c700a6017400283c700a62a4c709806d8f2a2eea029c005078e003c03680971ce2014c4748e9902ba1544377967f260e4ea40a18bd280a7001400780971ce201b490683c7079617dc9c980ef2d4609fc0e480bf012a048463c84f900a61e4c6cc8c0b0ff2363a029c595030605fc077827f02ba4b846ca8dab0e8e4d2460581111b16014c0ee40bf81de09fc60e4097800a0f1c04b802f000a0f1c04b800f2786579204bc06d000a003c1e38a112bb2003c0368a11000a0f1c04b8795133a307204bc993183901ce4c38c1c80db00141e3800f00da2c549e18e71019d01b600283c701d600141e3800f13aa5a8c579870f15f61d1c0c080ef12021bbc3ca8b0f28362fb404b8b0b0df62c1c21d8b0d09f200e40cc853102aa150c44084530e6a11ec55f8b088073159464340358e9a0c7c441400f807200141e38035174224744f783cb0bee003c9068bb300da2eec70988a9176e2ec445e8baf0ff22eb4046854f269a32342a1954e80db00141e383cb0bee2dbc11e81810762034407f88330faa1e4c5db85510f623cb45e18131299a2eba01cc00f000a0f1c01a80391c262ed402ec79b176d00e65dd8795176900d600283c70072294c02e83cb001e483401a8e99144e17dc11e815d181e1d64ae288bd01ae334c7e8806d2d0228141708fc480db298452f84ef082e2fac7e7852f2da254ca02ec039000a0f1c01a802e80730014007920d02ba00d402e939300da037c1e383cb0bee00e46ac8d5f024222a445e8d5d0ff2356a01cc005001e48340ae803500ba4e4c03680df01c64b843c980e5007206642b2818310a64d24002874d02e60d4c3b44039801e0174002920d02ba00d49c9806d01c6037c3c980e5000a0f2c0ae8c0f078e17dc11e80f901d24e4c08c920d00e602fc3fc80391a7d01ce00283cb078e17dc11e80f90876214c69d83d701ba00141e383cb0bee200c2978be90cb201cc1708c2d011608a207cc005078e22f2074c005079605746079393078e17dc11e81191a7203a445e80bf00730f5c06e800510a606049c9920d0eb20ec41888803127a14bc07c8be90cb219c4335947d2a96218443487d1268220040c983a7058200e41af918c8233001445483c7079617dc9068d911af222f46c280bf082e03e42e6941f04cd03e67e7810b2339) (ReplayFast.packedGroup 6 0x3e1d8802900ce3d0c01382770302010c50880731332367468b8da31afe350c6708139001e362c47a944d1b2a21d407887d7032602e45ca400f87ae04e46d1802b2aba145c6ca86c90a1a21ac415936f001e4af2039c06701dd017601395d9005209dc02180832bc900ae0e495a7000500a6039805d0e4a009c00280032b4e0eec021802903ba388460386c90dce00ac073854f0226589c3a68e71275632bc081856117d257144748a61148e2d8c0d9853f0e122fdc5028a6311da0e3c2a7815d031a063c0cc934b193204042f784150101044e9c98e9881cf010c01380050006569c02e872500e600a40158e210dce301c0ee83bb0862039cb13874d1ce232bc5f4852f0206571452f8a61148e289c5b18417140a5b249ce84fa8207214c40140e78e4a057471c8e9912964b84649811306020e0a015cb2d16823a62014c79b0e4a001400180270086369c0818a6710ee56246be8029004e063ca508d9301e2301c015407380ba1c9401380050006569c1dd8d21004e576c02680050006010c08a82072726063c695405d804e001400195a70086039c039810300ba4e4c5344103a72600bc70995e480e7010c0138119000a0574039960d1c4226645348d8b1afe301c36481990206594c06e886b172e3652039c005004e010c0398e1314d236746c58d7f0086009c6d1800302ba063447a8d9501e2301c0cc4073abb25794af9826b26fe1ec4525807282330014b06958914d23294aec40e78776039c535411382ba4b84b518301116e553207cc15d25c21794266819903064d242da94d118ce130c08940ef82ba5ab438a855127261cf495a8420810703a42a8815d27ee05dc04188eb0046103ca8d815081d30574970858902fe389442f40e784a60eec1da85511a32266c4014027ac8e009a070c3111d860902013c0ef01c2009c52c879314b9009e07780e1004e010c56088792c5a03e407381631a9a05741da83d705ee000c1e48c0f049a08f407483a72682234408c8a8316ba0e3421391790a9632d40bb411982ba5a041e4824d047a2b0460787930e8e09e453893890406099c0f592b725c63f1cb188a6e81f329343c98a5081d309345038ced035a433c1c583911499039e0028ec30006093407483b70f262962070c0ef004e58b4021815d0aa212eca458ac12c96046436180e11cea303c1268b610886039c07c83690246291451a8a0303ae5372091c0e30d0a071c17b8a0081f312ec95d803f276252442bc80f902a1038636184bb15821544a45964b1462048c0b381c102ea0384b118a5d0f22296a0e0c8f10f2223ba0b3ca4f0f222942091ca430f22290208cc00513fa3b0c0018217049a0edc52d40ef804e010c08c8043004e018c0f2962d024603940b3884b12ae01dc45b815d25c24e4c20483b103aa070404f808b280a4ff41ba8131050a22b42948b5b084e012c5ae8151030603bc0fe82370bde083c6dd8daf16be36da107c791078620b20f2cb911ae21e446b941c1830211fc3a287471b9e22b45ae84268247048c3cb81230f22355208cc0e500ee018c42588b702ba4b842c48551257612ec2048bd9291600fc04681d50896050c456855102a22d04b1d81830b061adc359860f023105d60ae968125761024107861d281e2ae4a038ac103aa593438983a90b960a342d587050d5e18e4289866d055103be2c485970b3e16840e987571682160ca354027804e001c0ba80ef004e58b4021815d10964b8445b8289004e010c0f2808d0c56212cb1687bb02ea027c0e089ab02390796021802702ea58b404f884b116e0574970939302e618ac0f2828503e90a26b40808b280a0a145ad804b16ae165c73a81d2850b004400d8152838339d4077417593fa03ba086c69723c103be0138d24813716246f489b9294d009e02184bb02ba0704013809b02ea0ed400183c908864aec25d803f021a0f9c6a7949101dd043625d831107922d84126815d181e099a04dc84b116e39d4126884b02ba39d460784bb06224aecb5689671a92060c38e8198804f010c95d84bb007e0704188962f0aa258b40ae8589004e212cb568bd9121e548c4b3809b021a43120e0c0e51a5a07040d0ce750481026e0cc81830341010e021809b13a90a0e57a87950f363552120c0e30499070668587951a0905d652e879514ad038e10080e282c7290c3c98a3e8247355c3c98d5281cf501c30e964d0b96074c5b0801103fa39ea067c4fd0e7d026eb23809b008637ec55d80ce8137010c04d89d2819f27843c989dc8137026c1da8003084e010c6fd83c9049a58b41da8181027227844e89387105e20cc43787d50a1a142c0c986c9082a02e44eb8eaf0a2d026e0218241139d0216339866d101d010e04282410086019c7a18af311fe23f404d827704fe2bec0c083b505ee033c3e48b0d02ea2d745858b11040e149caae893b02c62c3c5688b0907aa2c1ca26886b10e221d4415885b0fae0e9c94481d9032608fc2ab8749017a4f1c24b86a3278a148c21e843f02461e9a067c09b010a090402180671e862bcc57d82f704ee24046228bfb0afe039c0678ad10ed21e7c9cf91a70d5e47e415582a52072209489d417595e62bec17b83b504ee019c3e48b0d029a2d7458893ff0cb2058c5839325161223840ba8b0e82c72bcca3786c928d20e2c0b1896c82eb2bcc57d82f70a2e)) (q (ReplayFast.packedGroup 6 0x272203bc00d0f222a8a021c3af0ba205ca015c00d00ee00ac5d2879b174d00ae01580e500ce4ffc49d8077001a27b45be80bd0086154446f8eb1010639d406bc3bd049901de01580e500ce48fc213800d01ce2bd403b8b8916ba2f6a03bc0d70056384436480e512760f540738067247e109c0068b892c7a01dc09c80f198be59d2073c02b01ca109c073879b0f32019c91f800d1716523405d8139076a3ab40018b750792093407b823d05c641cc98a916681cf1e6403bc0d70056384436480e512760fa41ea806727fe3ac446f8551084e003403b80e7034204e41da82f70a1a000c04189e7152a21aa073c0d70056039403393ff1d62237c2a8893b247e00345bd89eb076a020a06bc00d01ae02ba06ec00d153d035e072814d0056109c0068a9d0f32017449d83e900ce4ffc0068a8d151604e41da80030792093465e89a8817b2e943cc8ba8817759445f040af953a1e6c54f409b800a1ff47619405039e061204ac2010811020e1f48067256a251473a8173000605ec65e89cd02b60934a68826680ef00ac1f48067256a003438285a50b521a344fc8b8d128a0ed45ec800302f607540ad92092a5901760068aa0805700340158ba5001a1e545d5402b884e0384015818109f200345c48bdf02720ed43a387910f26000c5ee8bdb07920934013855515ea4e1c417883310de1f5443f850b032656c423d8415017238c45e2402b8f361e643ca800d171e2f944fd8be302720ed400183c9049a00ac2a8855517b22e7c36182f700ba1b2437592e507162d3ca0296332582101ca6c878f058607f202ecb8f2c3e1cdc9b193f913625ab484c8b4e80870034548402b801a2a8a013ca9d001b010c03b805d005600340138121197e294a03bc07700ba00ac0068027008604846b18d5f1a0209fc529827726ce04e43698b41040e589c3018d5b1aba34dc45f808127ea24346ac4077800a000c02e802b001a009c02181211ac6357c529879714224e4c1038d65031235646ae8d5b031e528202ec00d004e3584015800d004e02ba014c027005200346b3402b8052003401380430056294c6b3812f188a09da015c02b008600a4006802714a6359c3a6805d01dd00ae0218029001a009c2a8815d12ee35945298d67036e217c0978b551422026c69b8d011846333c1df838b0ba500a60218027001a1dd401587750051014e12d80d680570484529812f010500a6013804d0052009c13b40298086009c006812f14a5003e02d886709822e12006c029004e00ac13b800f00ce3d0c6228043299615fc0298e712756582c1d886c90dca32bc4418be907aa1c2403b8cbf146e29a4aaa8a47144e0bdc04a80bb0262003419e8813102a207445f80eb0e5e332450240bb82ba4d1a04ac029004e00ac13b8043001e152c03394cb00a6582c3728caf17d23d0c6228e71110632fc4748bf70c5e29a45138a472aaa23944738a370afe4eac3648077012a1c241ea83b102ba297c05d8131118902ee17b8181067a204c40c8815103a20ac3ea88bf06e60dbc0ac92bd074e064c397815703b61d2411f85f0812b05744c48c8b14c101de44183d50762211cac285fd146e29a4523823b05ee0e9c357882f0bde22249fa40538052009c0158277001e3114021854b02ba00bc9708cc3115900ae00780270086483428e8d210a3a4834769854b100500a6021800f004e00a413b802b1d32010c013800f005209dc0158e3b194500ae2bf815d267e1bb4a8d89a50ed2103c2bc93b10c860662014d20d0a3a0132007c027005209dc021800f00a6589c02e8077272600aa03bca690cba28dc5ae8a468057009c13b8e712c4e00ac0218b41040e01dc4c7898d1af636746898d3f065a33746c8870b071a0ed417b83d708fa025405d84b7279e0adc15d96c3074d02ee1eb82f7076a0e34385818110c2218c3e88815268220840c9833d03b22a941b78159017a02ec36886cb02ae24b204ac3d705ee0ed4021802704ee0604098813502663cb45f4865928222184431818b2682215c41081d9074e4af494a836f02b208fc3a48419125901de03b8139012a03745ae8d7f0102365206ecd39010234f204acd8b16ba34ea03bcd171a1a343c68881a9010219640988ea080bb15445fc937880a7009c0158029001e0604021805d08de31e474c83b502722d0403b8e9f00a6020404a938309d64ddc05c86b301ba555c0c94081a64a15645af405d804e00a4007818100ba186ca228bed0cba29b451b8a4709f21d1c41693870cb220cc97486ad10fe298426f847d14c50176013802904ee003c0c08043010619745368a3714be13e43a383b5027201745239387105e20cc43787d510fe142ca26819308f6105453080b91c6101762a88a192606126c9d7400f804e010c007805d272600ba02ec05d0052019c7a1800f004e09dc0218715278629ccb6493930cba299c51b8a47144e2814172813905ee26ea039d1ad0d4e4842007c029004e01740338f43001e1c943cd887704e22d7468a400f80ba00a40338f43004e09dc021815d0b1201cc508800f00064baca7d83b51a26345c4ae8ce719f232dc2a88b550e2a5004b648c1101f2075c73e854480e7017401480671e86009c13b804314d2197451b8a5f148e24ec38a83d52c3e500432c813911d21b2437586df0a1a23dc4358a6310564dbc25b85572579) (q (ReplayFast.packedGroup 6 0x3c0068926801f005c08a85a70b52168c2ce890b001e04344df87930afe0e8c4e0400f822a016c2c285a909fe1674097857f003a04cc3a68caf1536003ca1a401d825e211c04d80632b1a044a00bc7970076169c2d485a30b3a005c48589bc802f035404d803b00b6005c20980230822008400e8791138a56dc05d40d58076266205dd43101aa02ea08ac115026a048cb238118826b00ac099c03b1c7504667568334822b00ac086403b8246026c01d94f70227005c0118021003a02ee6ef81148077048c08c811300b6005c2d380230b46137401d826501761a2c0978581074504be0138123801a247208cc41100b6044cabf8853116e23cc208805b022655fc42988b7195a247208ac09b049a005c2ce816b04ce00140e94113801a235a086c5a70b52168c2ce8c80820f02ec08840f381e63a4a081c2111c89040634c869d24b503e604589ee81ef477408691de81e71a7c93440e78d421a9c935405d804e4d5402e80f30aaa003407340f3804e0174b16806326aa1554057c0f913ed017601380af004e018c02e40af815e579c01540ed813603b2078c00d13f103ae5f984e91c0e1adc309932e81cb21b431340e180c6009a06ed57b02c24c0cb56871902c233ac5b289a481af007414240bd8afa52ea05dc0f317e902b60ad90a0814313645eb409b9cea009a044c25d04b1020e18d9315048501de30595e080e701fc510405d80ba101a01bc03718b501761f189c8804f00ac27e800d0112009c02e807301362f245f080a1171a0ed403b854b01062e741c682f701ee161c0e28b7707ae27e46208bbf015a207c411881526821eb41d3823b017650144138131067502ee5bb8b9d169a529c0eb8457179e138c8a440ad87ae0bdc55280eb02aa4ff45a64083801a0284013888f01050286070807281370174013800d017501de006805d154101ce02e800d175101763cb807300ba1d141dd8181004e0224015800d178e249c54f8b8b13ee152c041879901ae000c033957517b621cc5cd948d01422ef45ba83d708fe4a245a588310116209c9fe93f910ca0a1c77a8c5908ae2f32039c05d07760014001405d801a0404013c089005613f4006854900ee3dc4033893b01e21c549ff923f004e24a45ce8ba9171a2ddc02e82f71d62237c361810303ce4ad43418bdd0f86588c5a68a7309da01ca013c02b00ee3dc449d83d500ce48fc9ff80f10a920224006809b0f324de40f386f1004e02b43a281810cb20034b1e8bc5124a59d43418831106a2f2c432847d119e14842ad4027805601dc2a493790f3205b464d8026815b0cd4081409b805601dc2a4800d1236327c05e4077801a01dc5d48077001a089a03bc0ad01360604015800d00ee2f945ce874707b21c3c02e851d0d862e341da938705ee20b44178659109e208435785ef0c3618745df8b4d07164d141b791a704161152056c09b001a01dc5618aa081370eec00181d5000a1e443a2800d00ee026c4fd800d005615245c78b9f1546522c49581e717b22fb42038cad17820f5495e882f109e02b4378960f0b560ca430e881104961acc0218ccb05b502b67b687370a7e4fe42f7957f00de4df45e8409b80561524006948b13f6070c5514089801a026c4fc80ad0136022406e802b0afa00343cb80e50b0e019ca1a89f70207326c70840e58f22026c00689fa815b026c00689f9001a1e644fa409b8112035c06e800d01c602b405d80dd0112035c04d80e3819a13a4240958519a255dc99581bc815b1e643cb800d17b6022406b80dd013700ac00680e50a962f6443680cd0afa161c75680671c223ac4a1a93ff256a2514088952d020e02b44574089805603742a58005139602240a380030136038c0708a5a81c71e5c1dd8a5881af075406b80e281bb0174015857d001a1e443cb879901ba27dc4fa88d713f621b47b8810281bb1e643cb87910056003408a800503aa0334013884d01ba044c55141158f2e1e44015800d042e000c1dd80bd174e2eaca828244822721b42be8103981a152464d94b12b51039e073945517c5035e06b800281e30fa449d40e383aa093410b80e31a11039e3c9879517b50396006807780ee07cc5f240af801a02ba03bc7990f222f7a015c02b00ee00344f6891b00c62ea40788bab01ca2a4407381018f2e2e9a073c0670b0e018c38a8c0d0aa2384475895f925e6316433886ab02e2039a078c00d00c61e445d4407781ca01dc0158427001a03c403189e913ee2d744f5935501f31e4c4fd40f181ca01dc0158427001a04ec07b806726c248fc0788797171a2d745ce40f1801a2e2c5cd8be116ea523409c83d701e103de0068083ab5e1e5c6d840778056109c00680e500ee1544a458ac30d86020c2c395050e2a30347088eb12bf20cd4b6a92f30cee1aac0b8936b0d86254407389e913d6588c4f340e78aa210245ec81d5008648240de8c6c8107003403b8ac30302020c03181a113f6235c4f58139076a20a49c380030ea220bc41983c910de1f54126850d299a1b2428b89f0810701dc0068ac30106060427c8be513f22e345ce874702720ed49c3882d105e20cc32c886f0faa21fcac2850b032612445e44083801a1d143c88b8f173e04e436a84070a1a0f540ce4077801a01dc041893b07aa019c91f8745001a2a3454781390daa317c95e407780ee0034041c05d00c6) (ReplayFast.packedGroup 6 0x96c31e427f84b62b4a13cc481049909c612d96ae84d7096ca1d426984b65af2132c25b17e5097612d94f084af096c997425584b647ea129c25b2c21094612d88a2836706cc126424b84b648b2122c25b1ea1090e12d8eec8483096c9da423f84b64cb211ec25b258108ee12d92cc83ab096c96241bb837609320e9c25b03a50736146824c83970a2c12641c9850e09320dcc24b049906b612d8250833b096c12b40d584b60952066c25b03a9032612d81c88187030c126409781920932041c0cd049900de00b89f48003026c12680050002017404192d529da07340e5958f29e20e5c01b809701aa109a041c08300c6005c02e800d013609340008a87033a28f454e419d87162a3a041c05d001a026c126800113c606b404190db071627aa041c09b049a101c000800d00ba278c17089e707d2272405780830055056625780588107250c04140558136015402c4157873a067208cc119219a435c18c90ce81ab03540dc815902ae2a5c19282611825027e04f8a06818f18ec012400f801e031a042c00f0109017e007805e844f003c2fe4217801e3712108c00f194d083e007959a8417003c6514207801e2dca101c00f101d080600795a883eb003c41441f3801e26da0f5c00f2675079e007826883cb003c2654153801e054a0efc00f07d9076e00794a883b3003ca0441d7801e4efa0e7c00f2cf1071e00785bc838b003c9ab41c3801e56aa0e0c00f08e506f600786108367003c90441a9801e22ea0d2c00f1bf906860078ede827b003c9ef4135801e544a072c00f27e503860078c9081bf003c8ad40cb801e22c2053c00f24f102560078bf680b7003c9984027801e224a012c00f0b55008e0078024802f005c010c09b012a093200bc02708120c440318059080e005c2a5802a802f003c010803b0116501404d801706b24ff4011815b059e2dccb4e40218056003c013805b01c2008465180cb013607ac50f80de8107483404d81eb0dda3db40418737014e1c5c07240df801e026c12683bd09fa000c05383b30dda21b4a8d817f26c61cdc2ef83ec819731145a4879b1695016e02d84088157026c977405b83fe026c09e80e1015602ec2c0824d0002101c002805b259a032cb08877b01bd032e04d824d035a07fc1f082df0596268c0658af5071658f460c40cb85ce04d4872405b801e026c12680bb000206b4002803b080e07fc09e80e10156099c3e38b730716140c0ad805b1d5a0f841418af50aa20b9c0bd8e4d021e310a02dc05d001e07fc04d813d0ef603840558005007609341338b7302b64d3428180bb00021f1c1c584ad019606b42c08af500b60b9c08e90e50c56598434c8551260e03ec46a90e7024e4c620cec8110d5d065e1c583911a8503460688bba831f02ec0db418b831628ec734418b862a0cbc771418982c22a4a0c2c1851ff20c8c7f44185862a0cbc7f741839eda587c0a6417f8a5614ec39c41198232463418a918282330cbc1919178822b026c03181d481b325040ba826304de1f7a02cc09b03aa026c055805903d600aa02cc00f0136001405580d92582166c02c927502321edc0a6960b001103660158119013600140558bf30a3e075206ac0d5182604542838c1681ab098c137890880b3026c0558005039600540e6859b034a563c08c805901aa09341cb830d128203646134119801e02ac04d8eed2d5e004ca1d8005002a22cc02089ad02fe27fc14b840706d20d9408c417f8156026c7768005049a016496289ad0b960354ab980ff81b205d418b80ff20e505d66148fc681b33024131826f062e3f5a02cc00f0156026c06c8eed2d5e004ca1d8005002a22cc02089ad01aa4b1404d824d080e059c4ff836507d2044402c89da81b3036406a809b000a02ac0aa805d256d036604d80ab01aa012c00281d502ea036450b9275049a095c0b1417594ea07ac22e416382c625020b3c94102b20c5c0ab415582aa059c8fb8325248105b6002884082cf055419883172435058e0ac831923d6403413091a282b346c47f5826122fd055e604907882ab42e484b8319214504ce40591b104e63faa055c0d5014f04cc05580a7000a026c0ea8979061a4b2436287690afe02c404d824d028f07b488f83310f8d04ce05580a7013631742d2897903bd02ae04d8005014e02ac4d18133080d05065b58e048267026c1f093b48157026c55540a78136093409982670266001404d824d29b21f1c7378319062e447c0f680b11e4e075405380ab0eca257c09dce491cca098c72641358d32439a099c4070266026c966824d03aa1d9c3b2814702ae04d409d89791baa171405482c307ce05cc118818702aa15ec0a0839a82ab394c7218209150d04ee04d824d101604ec1ef4135813609340a392cd156e2b1409a815482af026c9668e4b1c9a2a9c0aac57b0166467c1f38250828f051c55b815502ae0a046748fd882af46c418a91be82ab09cc56a414795ca2a9a09dc317032d04d6725891f1be904ce1b18ab701360934097c7d9159630645158ff906463e9a091d0f3223a0c6488041198222272208ad1611f9d044e147824c821b16242bd40d58136080412640bb8136075203dc00d16fd016e01181f4807701ec00e81728047026ca02808b003a005c5ad81fd0b2e49ca010c09b049a0004204401d801e00641424017846e577c118400f8076)))) (q (q (ReplayFast.packedGroup 6 0x1aba02fc0c904e20054009805f035a2b040c3405f800a0a444a040498bba031a019cba3011100c6019812306220db40c5836300620124019880a8093012400e805f156e536202fc0c5094a127c10394d9024e014e12a857a80930ab40298a7508ba128c05e4031806643dc3ec86a706da017c02481cb02321f6456f8363006643ec188803121ea01941048221217a3cbc116812280cb0db40e581190fb243ec87b85b7014a42f4032829f053a43e480d81490245029614c80659bca0372018d0f70c6616dc111872b006243e403290bd0532040c2ea8bd480cb17bc87b8065014a108c80d40a5821208e42c940658bde43dc0608601089a037445092dd0732406c05282d30b26019409a88dd099a03f411c8cf102860dfc9d840dda1ee026c9428759036d03063198895112e4b7444583990ca2406c2478c848063088c14f8031110e2034176405f8172017c17e40b1801a2ed202fc03321ee43ec3ec805f016243e406090f501ca1eac40680dc81cb18c487d85b706c619440fb848f21e2284c09140dd85e60bbc0ff8209055642f4b31901a818300c4443880d04460bca058c033016243ec87a872b0fb2088c31d809b06c60c4439b8c35047208cc163825908ba022c53440b180be00cc87d836306221ca405886ab024502c604d8da303061c54014405f8fb200cc35390f68067244c01986a70fb100ce058804900be244c18a832f236a16ec10a8033277502c61b6805f013606dc197831500be0db448987d90396046410a80b1018218cc2dd87590d4e193a060c5bb1142229496e87dd073254bc81f94c31ea502c61b6805f1226072c08c87d9042a026c18a832f091e06dc3ac86551142229496e87dd0732068c81f920f11a6484a02fc315065e1f6413a921a80af1da428b857f016101260c28224805b017c01680570ee2012202bc02d006e0014021809b036e1bac3b287670dda017c3cf8551056e4694a0185350a763cb40f583f9016a24c494e857b1c1e27bc31f81b50d5a04040144049805a00dc0028043013606dc3b287670dda017c3cf8551056e1cc402483f50ff60374070816f126227bc9a6809d1186015a04ece5b1dba0c54775405782de15440a180fb0af6112c05387a309921222024c02d006e0014021809b036e1bac3b386ed0dbe017c3cf8551056e03941fc80b501ba03840b78931020e06e40fa80c0805b00dc0028043013606dc3b287670dda017c3cf8551056e4fe40c8817b02e6469429e815b02be24c440894d10af606c407283f9016a015c04e802d1c1e437c79a91170092430a0d8c7a305f9041e07283f9016a027416c402d856e0c5489f8f4f2356481c104802c80af43fc9158f572372451c016c0570059038636d832081bb3b6c77483151cb10306012802903ce516a04ec0e50dd61b7c2ee8329014e00a40f3929c80bf154401b80050136058402f81b70dbe1bb43b286eb013902b6600965b2382439c18a91b2813b4e3c04d81b702c21c640029303296a319c53a832b070a1d7416181b105a257ac17e809d01ba49b202fc3af0ba205e201bc03701362a4c2a8809b13de0d6410780c1036d00de01b800501362a4c4f7855100e65014b56808b06b2502c02f815b039a06ec1d481510046041c08d891903b213b202fd6810122056c1238e7e806f026c02f8a93000a00dc3999307253e02b202fc09b0572017ca0289ee80bf0ae4310800501360ea402f82c92a3606da02fc2b9013606dc0f4861d0c161cc43998617000a026c37687670eca017c49882c50052572c1fc80b513de038416042c9837626c40a8812525150b162c3929d27fd07a6398800501362a4c2b385330a6e4c1c0a1928a836706cc0f491bf23620c5c84441e983d20b1418b908b0d2e421a162d1bd0d2e47020f4d1b30d2e46ba0d9c1b30d361a9485a9217062e48f20d9d23b03660c5c859869f216d06ce90a869f2431038616281e70372022c2a881e9253a056c0d980e105f90b1678186a71d7907a60f3929d192e122416c87310915079e78286a71d7d06ce64b822b05b103860e681e9036503062a8800501c2079ca4580c08583026c549882713dd0afe0b48068844b3e9418c8fb0843f2ee43c88bba8437086c112821f21b50af608e8e90857705a454942b981362a4a112c22504350a1e8fa9101064648e2126c00d175d05c6002828681eb03d40124165849a1d341f7409d8e321544a2281f52c3e4694a4585990ea206e43378489013a37b4359817125920592126d5472bb5030606081fc841f1874453413f827e008a0ecc55101164a2c039824d02b6076410742b7801a001415c82b713d10ae60028b7e856f001400b8a8c856718ec06a426f982647ac1378fe681ef075c0cc40f381ee03cc3528e928563167c242813c84b7026c0db41f1801a2ee20d8c71903620e1c0f88024806f4c541a689a48053096c01480371539096e0148bb482db096c0b6424d93220932075c25b01d5003e007824c81c7038c126409b81360932136c26d04990abe12d9272855b096c9ed420f841e0932154cb2704990a9e56c824c854b096c53b40b184b602c2151c25b15610a8612d90ec852b096c64e429384b62732148c25b13590a3e12d8a78851b096c4ff428b84b61c42144c25b113d0a1e12d89a2850b096c6ea428384b60d920dac1b50499078612d81e08503) (q (ReplayFast.packedGroup 6 0x18a44f7809b1152020c246968d264600d403e801b152500960e5809b037a009427580832d1a1aca012d19f256a161c0058045000a034c012822701fe05344218679017e117a007c0150046002c0c787670eca161c93b92b5008a170c002821103ae003c0358629037a01c40698025009101c6275939319520532035c00b0ece1d942c39277000a01140eb85c304222d1c0e5834d0c3e0ea4035926d00e232a4105810b1d6901c66338b67029901ae108928f04f2089c0e18049a9a212a49e0400f802a008c005818f0ece1d942c39277000a01140eb85c304222d1c95a81cb24fe318c0bd806b01a6089c00780a10cfa210c9cc400f808a0014007804880d74e4c04783a516b5008e00a8023031e1d942b9856d0ece02cc006919e80934c644da84fd0e05008e00a834d01360adc17e80230a56162429e85870a76159c02486fd070e0e140a782c3018901262c38589016e0fe404e4023831e008c04d815e80471d943b385c3004614d40be809480472fa403880490f4601aa00dc145027d00560c7801b002a582c011800d0ffd008e04d80c1056e1b4c00d8759013604e48338023006700345d04023856e1b4c09c90b90b7642941c883b10302311c52a87e30f56008c353908c8047028c327874b0179005604d80150432501474c4015813601fc15b801b0136053c02695d9024206241b182f5000a146c63c800d13de21444a3830d002a598413c8e9f00460e445db402382722d4484f84171afd006e2e1800500464bfc36087670eca0c2400d8587256a03d4aa2401b8136008c2e180050d820c2438193531526008c10e85c3000a4bfc3b386c106121c0c0f1830d0256005400f87650b1200cc09b82fd003601d42a395bb0a32516c31292ab18c21acc080811e80eb18a431585dd122a127c0d180d28037008c2e1800525fe1d9c3608309043a162438181e3061a04ac9a9801f00660bf43b28137002a006c03a85190a8e02c4096809281630014360830d02560c2410e823106ee066a03ac4a10e0e542422c837b0461008e2e1809b056e001403a804d0ece1d9407080230e061af400689ef01620584ae58851128d038604d807f801a2a4a011c4fd013626bc2a580e10b124dc40ae80b325ee516c0bc802300fe119a070c2b726a602c605a83f901c101d615b8aa728ca1a9c04d80b104b61d9c00280670b0e170c0f281a705fa05dc35986790cd606bc03a4177834e0bf42e1800503ca096c3b380670b0e026c35587850ae214bc2a1871b012a02cc38181b90c7e146401a895f08c206549b8939d02ee27540ed8110834f096c3b3800500ce069c991866b19521e146588e26834f170c00282b700ce02543c286ab20c1048e045947e806300c418a8122808f011c2e381d280d305dc0b08068834b0ad492c925f23361dcc80440b3a4ee02ca0d1c5890af6167c2f08b53091902ce05982fc825b162400f812d006630ec17e400f824e5824039800e82f7153c2a3814c820f0fe40bd80b5020e00c418a911a83130adc1b180050311065e0ae9594831301a415f818882eb0d6c1c682f707f202d48f8416782aa059c13d816f82ea084a06dc065056e250406d816e826704cc553416782ce0daa0c5c3911689061e0068b44830b0adc27a828682f70fe405a8c8880eb1e8c03a413382665194516880b04f60c5c78e413384e609d47fa83150265041e1978319020d05d60ba8331062e46d20bad08d063241f20b7c26f06623024839416d9282058c3ef8263184205d20b3c1671fde0c5c7fc416786620c947f440db80ca0adc06d816d1812098c0b3900c82db019406d82b718263e340b3c3311281036e15b826104f60c448d1816720f20abc2cd89410632036c8bf416786624622079c0f3005101c60388784816702cc953415f801a05660608793177505263cd8bb48287044401540778aa201da05ec4f9092a124c05e406d801a01b20a0c52f0a7e11c49ce405b8ac2158c95a805b11da02543c24135832e30d41c68c1a82330d0463c402b805629b2078c9b10e7900ae0158102815f18ec357402b8eea00ac05787910f2a00a44a180f0815f1dd400680ae8113022409a81191be20cc470a4135811238fc1988f1e823309ec0448e3706623b42083d0eb1ca200c2081c00d13dd04061bc872281b70d24a5a407b84a2094c06d81ac8043008403d4025884a4c743f284290dca121401240ff8b320ac2076c3e101d903f600b894a81cb13a413640dd82da0722066c26705f9031e3a681c329961b0465740c583fe17aa03ac2cb00e901ae38d806a817b50f428540a587820ef468c4065819a01063b3805f008209c4009800504ca0a4413582b704860754064816700ca08ec0ac405f819a01041388013000a0a4415b824303aa02f40b3404180be033406282710026095446c826b056e090c03280c726b601041158245036600a2020c0c504e209ac02080a4818f03141388041002609acb0e82c3014b029411b40c584e2004c05e82710026001437f819c817b58740ce82970179017e02f800505220adc12185cb03aa03fa060c00d176d02f63b382710026095400a80050c7e4c8c14489530192069c0c340a58ece09c4009826b0dbe01940d2863f009e0164064405f84e2004c0028291128209540a0808900be03343b3823b0af502267018a391ddd01960f9861d0566) (ReplayFast.packedGroup 6 0xac102403980320332015c74f2969007600c800529a200ac0a8401b811600f40ed4019803a006400d81cb0136017c02982cd0285007600e805d003200e4000801b0392003c08e82ff00a5007601c8001003607240078039003201ac0ae801d00a501ae00c80390002006c0e481cb013627bc0458111059a003c029405d8036026c01c8001029e006601c805d0032057400ec2cd033e0b2c57040198032017c00d81c9003a047403d401d8032017c00d80390392026c043401980be017416682c70d22006400983ff003a01aa03dc01b01362d12035c0390036072404d80f9047101760c7874d0036026c3c4805d001a0c7a02fc01b007200040e4800e80bb063c3a68789058600e4000801b0392003c01c80010036072404d86af023a024201cc00d0071014e00d809b0d5e010201cc01b0571007e47c86a901cd006e0648039003e006c03282b7000a00c4099804f80ba1e7a01cc01f0036000400282b70476063c00a8abb0ad600e4a038737029a016430b860b011204f200fc005080e02ac2cc8257050a006c5148171058608ec0548255031e005455d8055011e1d9c11882332a2a01aa00dc18f002a0014203801b0b02013c02f807b003e014c96482a30ed1014e15b8005025e014c099407b831e006c2c0823b002a101c02f84af000a013c14182b704aa06b4076819d0a2e05c42cc85a50e061454099405f800a063c2c0804f047602a462e94e9050a09542cc859f0b4a0b0c28b823304621c0c14086b32d0e49fa027c23b04ca013c25780a90495006e0c784070506005411d805900aa018c00d805f07c20f9c16581710d5e1acc30986070c3e037c277858509ae14cc03d8293009101ee0c782b7000a04bc099876712b1017e0c780051c2e0904129828d2646023a00dc18f00aa0adc00284fd0afe006c120828d158a01ea00dc18f0afe01640318055080e005415b83e107ce0b2c0b886af0c26181c06f8769038a017c127813300362722049c09b000a011c39b409184663a42047c2b706c6001402b812e810f27bc0458234810704745a2407d823a061a03bc09b00eb00340164073801a2dfc0c58bb680e302bc0b5403f823a00dc01486b70d5e06d416383fe806f1e1c3e68be88063000400284d3031d00b65498001831e00c4000802d000a00dc01f815d0aa21b04231406d9c3a033201fc06d007e005c01b800500ce063c0168bf901dd01b601f80170aa201b401680fd0342049c9b8406d807e005c074802c80d30334a6c87c7052a0c5409d403f807e1544018801527ee00b201fc031002a063c016803f257500b601b80c9005900fe0ae8589006e1d943b386ed000a00c42e88551007e58bc0a880fb024e3b2c053857b01fe18fc64280cc80a7007c53a8247123100de01b818e808301b40144037806200044d28551000a0adc9bc817f2c3e1cdc3898f2d08ee49c403680290196159401b80fd020d00de0188001020500c60188c830062010406492bb006d010600b809b0062154415b800500ca063c3b28069260e05cc84881330a7a021c150854c806301049fc818f00821c4c002871924e214ec03b82b7011602440438053280e1cdc30b822f03be061427a803080a71c5429d8535000a1cc43768767014e0544093929d01fe1abc27a80f28083063c53985510e720ea4a078077000a546c3b380a70eca29d402094d1001601140e381272516022c0919359090a13cc25340418aa21ce43b28077000a029c3b38a730752546ca0780410116021c07895cd2c5e05440668059024e18fc08689ee808329cc2a887390752546c0028a750ece1544945819127ee14f401b8041019a24c411d805280d70a04253404b86925672011c02302a901260328049056d006e00d854b00e501260b380dd01b500d67f9923524621dcc8c3402b80960332013cf5b1df63cc2012c16301b225040b6831904f609ba011c16f04c6309a00ed33707e205a401340158002063a007c09b0182003404d8015001e27ba00ac1811741003e007818f003a582c3ff809b02920adc2f786d3002a04c40c7800f000a0074033851701362ebc2868603117e4fd4b058a75029a0ec401186b30cf21a4417e80b9188d008e00280670bde1aac2758be92a8a59ec69c401d831e005404d82b7000a0ec42f795d90242060400680230afe16040a68c791d3e2edc3698c47017227bc9c182fd003a138c01287471b0614e46cc401d803a1aca011c00d01362edc04d800d031e003c00a876915261d04aec8023004a31e4a5d814521a227ba012c1210302576415b84f926ce21ac4f784e309d23a7ca138bb08047026c006818f001e1da454981210302576415b83b1004602e4623891518f2037c2a587608047026caec802b0d660bf400ec2cd022d003e006809b13de063c04d800f02420604aec80150046002c05c87650ece0d342e186c902620adc1d880c3233e064c3e9886f003a245435980250a1a31e2012c6e5038a0ca494e83fb01a2027200ec015031e008c061919f0106026c00795d9001601140e587650ece001435581b509c6042c2758153024a00740a79119069651aa00ec015000a00741a6809b0c0e08c404c86fd07f20b740fe400f8046063c3b2809b256a003c012927f18c627bc04782311dea341a012c18f0ece005400585870eca49dc8cf857b256a170c04d8005004a))) (q (ReplayFast.packedGroup 6 0xfa00cc00f13de2a4c01b802d0082002c00c80230116501403c93f902621ffc3cb80090f2600d45dd808117d62ec2020c00f152600241068027043d00660078a9300160064906803f8f2e00d200cc00f005a002c2fc81ff006e1ffc6628bb1001e0a6c3ff800b006e00b44f7800900061e5c3c984e3031a00d45dd92db003207745f5806f0282498a01ec00f152648343ff89ef0a9e02346468b93007a008c01f800b071e1c2c0048003007206342f7934b0d92005201fd3f90f6100f60df8008807313ac2c84037801e0932019c00f0042000c1da8032806b003c0f8402d801e00345d6402b89c600ac3594027958e00da011c00f030d007600780270c0a00740108003077a0efc0f8802d0372008a00ec01d004f1abc33a866f004600e200ec00f003a187430280270372008c13b401d803a00d4001401d802a07cc00e403b801e275201bc0370073003c13b403797f2005201ac00f01490026007800d0292003c00480c08017003c0604009801e002400580148013003c0044031801e2a4a000c00100e100be00082a4805b0004089402b80020212014c00101c9009e00082a8804b000415340238002080a00fc001180d0076000826880370004ac44019800253ea00bc3b517410056000876a8023000412f400f80021022001c0010005002e00080030dde00345d083b516fd00260068bb50f322ee2003c00104f900160b580018002002c020800901360194002826500020164005800f1a4a160428b80290ea23abc0238257003e165c34488d5000d003e004809b00ca024c0048065001e0122005c00500ce0024005809b00ca000402c85170175003e14987368017003401680c1001a0524000c00d002a003c005809b13de022c002800913621abc008866b0ce2019c00081ab056e0ec45db80730f2e0d045dc81c50ffd004600a80010021005600582b8801f0034005809b005a002c04d800f0d5e005433b818f001a2edc00280670cd619c40e2800b01361abc32c86b7056e27bc3ff84eb284a1b4c5d68baf08562ec200ac00d0023002c04d8158801f002c04d8009000a171c00a822b0bc611dcb1b86290022055c3ae9547009a01440078abd1cc5005600485c70016001400a80170e024c8c38192af0eca1af400c81cf001a002c04d954f070e02fc549401981360adc090800d00320fe405a82290bb62eda007c00d001d006604d8381070e065c15d4017802a002c04d8005002e01343728019001a006ca5a8ea88037002c04d875e803300143cf800d013608a409082b702ea2eda00bc0150016026c0c780c717d24fe403f40158012171c0028015002e1fc40e8860703be063a00ac0150012002c0e6809b0d2a0064002801b001a2a4c4f78ea901c6046c23b883b176e173435583f9016a1ca40d2401b801200142e3801900ce063c3b4805b0402012c005809b001a3aa200ac18f0012171c002800b001a00540078067039a1a5400c95810ed2173402d86ab230e452401a82992375003e04d800f176d005600a8017831e00242e380050afe4c7c3b484770c0e037a00ac0090b8e002c04d80050fe20744303801503be013200ad60b031d003e00481ab056e0ec408c400b8012019400c82b70192002c0248023000a002408a828e80170324002800904ca0a4c13f86b70016041400b80eb047d002e0048065047a166c0028019056e52d401240098072006c004809b00320014017800b00ea01040a7800f0d6e1abc08e82fd036a179c02280c301ae054c0fd81f902520b44029400b801200540178027001e001403385870036026c00c82fd0016063cb05814d18ce192400e932902b600c4748802b023900c600c80090072005435b806d03de06d4a4d85ce805f00e4004809b003200345498001001e00bc02086b7036a05ca017c009002a026c0068a930002003c0c782b706c6006c7968be7005e0ddc041402f97ce2fa4004800f0036026caa796d30579009e00287150305006e004801b00ee003a00dc239002a1cdc004809b0032009caed80410e9a145c01782fd2986006a017c009013600540138737005d009e00480190d6e06d401840158012026c00c8015001e00e4013823905fa042400dc0c30035009e0138009002a026c01e8e91001e0472013c027002a002404d803d2bb61d9401c8041000a5b243908b47006e00ec5494027802a002404d803d1d22576c3b280390082003c00c82b702ca047409a8027036a01843df95070e3e00fa013c21b004d00f600480150072003c04d80190d6e0bf435781b509d2138c061809704725a340c787650ece00f404f8249023a04dc2f3804f03f20b440ab805383525a8c54993f90709013e01c8009000a00ec070403d831e1d9c3b280090072006417e80c3002a003c35786b709c613a4b4681b50472025c04d80050b0e51b433880c7026e00f43909673042e07e46338ea8807b00e40048015001e006435b81b504721abc04d87f700f900e600480318136040a015c0370a5e1c84a91401580ee002600c8005056e032400a818f080e00e402a81e100561d9401e81ed008a002c018834d00d2005c031814d0296582437b86e50a1e14540e080cf024a51c4145810f0332129c54e8569015a002450787832b9d00f600c80c900561f1c15b8005062e013ca6c402b80320adc0a38039031e006415b800500ae) (q (ReplayFast.packedGroup 3 0x25c061800d129e001c359400d8016006410680010056002400a801d000a030c04b8021003e000c0128ab9000f042c07b800e800b0a141488010800300240058019004600541068005000e007412e802f0c3a004c00080d48017005c0058793001a00a200cc019002e006a00cc0190012009c00dc00d0059005e00b800a803300340184017801a00fc00d8018801f003c00b402d801e087a015c00f020500a60078bba8047008c01d800f17da00b463d802b0052005437680230042000c3e483b52b5a357c0408d5a8047001c0118c7b00860052011c61d000207d200cc033001e27bc5498019001200e430d800b007a) (ReplayFast.packedGroup 0 0x1001200ac005801900060054106801f0dd61b7c010801d000a)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok36882 : (runProg 6 (evenMask 217) (s36882,get4 s36882 0) p36882).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H3_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z14 := (m.upC 0 0 [4, 32] (by decide))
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
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z139 := (m.lowC 2 1 [3, 6, 10, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z166 := (m.lowC 3 0 [2, 7, 11, 19, 35] (by decide))
  have Z167 := (m.lowC 3 0 [1, 7, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z173 := (m.upC 3 1 [2, 7, 19] (by decide))
  have Z175 := (m.upC 3 1 [2, 11, 19] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z179 := (m.upC 3 1 [1, 7, 19] (by decide))
  have Z181 := (m.upC 3 1 [1, 11, 19] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z184 := (m.upC 3 1 [7, 11, 19] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z186 := (m.upC 3 1 [7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z270 := (m.lowC 5 0 [4, 7, 1, 21, 37] (by decide))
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
  have Z316 := (m.upC 6 0 [4, 22, 38] (by decide))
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
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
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
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z420 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z423 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z465 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z476 := (m.upC 9 0 [13, 1, 25] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z499 := (m.upC 9 1 [11, 1, 25] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z606 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z612 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z614 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z615 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z616 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z617 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z767 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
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
  have Z925 := (m.upC 17 1 [19, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z928 := (m.upC 17 1 [21, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z953 := (m.upC 18 0 [22, 26, 2] (by decide))
  have Z954 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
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
  have Z1056 := (m.upC 20 0 [22, 28, 4] (by decide))
  have Z1057 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
  have Z1084 := (m.upC 20 1 [22, 4, 52] (by decide))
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
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1129 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1143 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.lowC 21 1 [20, 23, 17, 5, 53] (by decide))
  have Z1145 := (m.lowC 21 1 [20, 23, 29, 5, 53] (by decide))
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
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1162 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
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
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1225 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1260 := (m.upC 24 0 [25, 28, 8] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1332 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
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
  have Z1359 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1361 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1362 := (m.upC 26 0 [27, 24, 18] (by decide))
  have Z1363 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1364 := (m.upC 26 0 [27, 24, 58] (by decide))
  have Z1365 := (m.upC 26 0 [27, 30, 18] (by decide))
  have Z1368 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1369 := (m.upC 26 0 [27, 18, 58] (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1399 := (m.upC 26 1 [24, 30, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1407 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
  have Z1408 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1409 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1410 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1411 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1415 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1417 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1422 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1428 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1434 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1435 := (m.lowC 27 0 [26, 25, 31, 19, 59] (by decide))
  have Z1437 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1439 := (m.lowC 27 0 [25, 31, 19, 11, 59] (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1469 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1470 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1487 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1488 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1492 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1519 := (m.sepC 29 (by decide))
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1560 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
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
  have Z1749 := (m.upC 33 0 [37, 41, 1] (by decide))
  have Z1754 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1755 := (m.lowC 33 0 [32, 35, 41, 49, 1] (by decide))
  have Z1756 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1770 := (m.upC 33 1 [35, 37, 1] (by decide))
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1772 := (m.upC 33 1 [35, 41, 1] (by decide))
  have Z1774 := (m.upC 33 1 [37, 41, 49] (by decide))
  have Z1777 := (m.upC 33 1 [41, 49, 1] (by decide))
  have Z1778 := (m.lowC 33 1 [32, 35, 37, 41, 49] (by decide))
  have Z1779 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1780 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1781 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1782 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1789 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1802 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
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
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1984 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1990 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1992 := (m.lowC 37 1 [36, 39, 33, 53, 5] (by decide))
  have Z1993 := (m.lowC 37 1 [36, 39, 45, 53, 5] (by decide))
  have Z1994 := (m.lowC 37 1 [36, 33, 45, 53, 5] (by decide))
  have Z1995 := (m.lowC 37 1 [39, 33, 45, 53, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2025 := (m.upC 38 1 [39, 36, 54] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2028 := (m.upC 38 1 [39, 34, 54] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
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
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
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
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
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
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2271 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2276 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2278 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2294 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
  have Z2311 := (m.upC 44 0 [60, 12] (by decide))
  have Z2312 := (m.lowC 44 0 [45, 46, 40, 36, 60, 12] (by decide))
  have Z2313 := (m.upC 44 1 [45, 46] (by decide))
  have Z2314 := (m.upC 44 1 [45, 40] (by decide))
  have Z2315 := (m.upC 44 1 [45, 36] (by decide))
  have Z2316 := (m.upC 44 1 [45, 60] (by decide))
  have Z2317 := (m.upC 44 1 [45, 12] (by decide))
  have Z2318 := (m.upC 44 1 [46, 40] (by decide))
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
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
  have Z2496 := (m.upC 48 0 [50, 56] (by decide))
  have Z2497 := (m.upC 48 0 [50, 32] (by decide))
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
  have Z2550 := (m.upC 49 1 [48, 51, 57] (by decide))
  have Z2551 := (m.upC 49 1 [48, 51, 33] (by decide))
  have Z2552 := (m.upC 49 1 [48, 51, 17] (by decide))
  have Z2556 := (m.upC 49 1 [48, 57, 33] (by decide))
  have Z2557 := (m.upC 49 1 [48, 57, 17] (by decide))
  have Z2558 := (m.upC 49 1 [48, 33, 17] (by decide))
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2590 := (m.upC 50 0 [48, 58, 18] (by decide))
  have Z2591 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2603 := (m.upC 50 1 [51, 48, 58] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2642 := (m.upC 51 0 [49, 59, 35] (by decide))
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
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
  have Z2688 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2694 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2718 := (m.upC 52 1 [54, 48, 60] (by decide))
  have Z2719 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2720 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2725 := (m.upC 52 1 [48, 60, 20] (by decide))
  have Z2726 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2731 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2755 := (m.lowC 53 0 [52, 55, 49, 61, 37] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2758 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2760 := (m.lowC 53 0 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2804 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2806 := (m.upC 54 0 [50, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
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
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2839 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2872 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2887 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2888 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2889 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2890 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2891 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2892 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2916 := (m.lowC 56 0 [57, 58, 60, 40, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2950 := (m.upC 57 0 [56, 59, 25] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2961 := (m.upC 57 0 [59, 49, 25] (by decide))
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
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2995 := (m.lowC 57 1 [56, 59, 61, 41, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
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
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3125 := (m.upC 60 0 [52, 44, 28] (by decide))
  have Z3134 := (m.upC 60 1 [61, 62, 44] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3139 := (m.upC 60 1 [61, 52, 44] (by decide))
  have Z3143 := (m.upC 60 1 [62, 56, 44] (by decide))
  have Z3145 := (m.upC 60 1 [62, 52, 44] (by decide))
  have Z3153 := (m.lowC 60 1 [61, 62, 56, 52, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3216 := (m.upC 62 0 [63, 58, 54] (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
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
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
  have Z3318 := (m.conC 0 (by decide))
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
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3454 := (m.bitC 13 2 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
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
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3793 := (m.bitC 51 0 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3797 := (m.bitC 51 3 (by decide))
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
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
  have Z3845 := (m.bitC 57 2 (by decide))
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3992 := (m.poolC true [7, 21] [32] 0 1 (by decide))
  have Z3996 := (m.poolC true [7, 22] [32] 0 1 (by decide))
  have Z3997 := (m.poolC true [7, 25] [16] 0 0 (by decide))
  have Z4000 := (m.poolC true [7, 25] [32] 0 1 (by decide))
  have Z4004 := (m.poolC true [7, 26] [32] 0 1 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4009 := (m.poolC true [7, 31] [16] 0 0 (by decide))
  have Z4011 := (m.poolC true [7, 31] [32] 0 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4028 := (m.poolC true [7, 41] [32] 0 1 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4044 := (m.poolC true [7, 61] [32] 0 1 (by decide))
  have Z4048 := (m.poolC true [7, 62] [32] 0 1 (by decide))
  have Z4056 := (m.poolC true [11, 14] [32] 0 1 (by decide))
  have Z4064 := (m.poolC true [11, 21] [32] 0 1 (by decide))
  have Z4072 := (m.poolC true [11, 25] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4080 := (m.poolC true [11, 28] [32] 0 1 (by decide))
  have Z4081 := (m.poolC true [11, 31] [16] 0 0 (by decide))
  have Z4083 := (m.poolC true [11, 31] [32] 0 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4096 := (m.poolC true [11, 38] [32] 0 1 (by decide))
  have Z4100 := (m.poolC true [11, 41] [32] 0 1 (by decide))
  have Z4108 := (m.poolC true [11, 55] [32] 0 1 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4116 := (m.poolC true [11, 61] [32] 0 1 (by decide))
  have Z4120 := (m.poolC true [11, 62] [32] 0 1 (by decide))
  have Z4192 := (m.poolC true [14, 19] [32] 0 1 (by decide))
  have Z4196 := (m.poolC true [14, 21] [32] 0 1 (by decide))
  have Z4200 := (m.poolC true [14, 22] [32] 0 1 (by decide))
  have Z4204 := (m.poolC true [14, 25] [32] 0 1 (by decide))
  have Z4207 := (m.poolC true [14, 26] [32] 0 0 (by decide))
  have Z4208 := (m.poolC true [14, 26] [32] 0 1 (by decide))
  have Z4212 := (m.poolC true [14, 28] [32] 0 1 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4220 := (m.poolC true [14, 35] [32] 0 1 (by decide))
  have Z4228 := (m.poolC true [14, 38] [32] 0 1 (by decide))
  have Z4232 := (m.poolC true [14, 41] [32] 0 1 (by decide))
  have Z4240 := (m.poolC true [14, 55] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4248 := (m.poolC true [14, 61] [32] 0 1 (by decide))
  have Z4252 := (m.poolC true [14, 62] [32] 0 1 (by decide))
  have Z4256 := (m.poolC true [19, 21] [32] 0 1 (by decide))
  have Z4268 := (m.poolC true [19, 26] [32] 0 1 (by decide))
  have Z4272 := (m.poolC true [19, 28] [32] 0 1 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4308 := (m.poolC true [19, 61] [32] 0 1 (by decide))
  have Z4312 := (m.poolC true [19, 62] [32] 0 1 (by decide))
  have Z4320 := (m.poolC true [21, 25] [32] 0 1 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4340 := (m.poolC true [21, 37] [32] 0 1 (by decide))
  have Z4348 := (m.poolC true [21, 41] [32] 0 1 (by decide))
  have Z4356 := (m.poolC true [21, 55] [32] 0 1 (by decide))
  have Z4360 := (m.poolC true [21, 59] [32] 0 1 (by decide))
  have Z4364 := (m.poolC true [21, 61] [32] 0 1 (by decide))
  have Z4368 := (m.poolC true [21, 62] [32] 0 1 (by decide))
  have Z4372 := (m.poolC true [22, 25] [32] 0 1 (by decide))
  have Z4380 := (m.poolC true [22, 28] [32] 0 1 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4400 := (m.poolC true [22, 41] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4416 := (m.poolC true [22, 61] [32] 0 1 (by decide))
  have Z4420 := (m.poolC true [22, 62] [32] 0 1 (by decide))
  have Z4428 := (m.poolC true [25, 28] [32] 0 1 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4448 := (m.poolC true [25, 41] [32] 0 1 (by decide))
  have Z4456 := (m.poolC true [25, 55] [32] 0 1 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4468 := (m.poolC true [25, 62] [32] 0 1 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4480 := (m.poolC true [26, 35] [32] 0 1 (by decide))
  have Z4484 := (m.poolC true [26, 37] [32] 0 1 (by decide))
  have Z4492 := (m.poolC true [26, 41] [32] 0 1 (by decide))
  have Z4500 := (m.poolC true [26, 55] [32] 0 1 (by decide))
  have Z4504 := (m.poolC true [26, 59] [32] 0 1 (by decide))
  have Z4508 := (m.poolC true [26, 61] [32] 0 1 (by decide))
  have Z4512 := (m.poolC true [26, 62] [32] 0 1 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4520 := (m.poolC true [28, 35] [32] 0 1 (by decide))
  have Z4524 := (m.poolC true [28, 37] [32] 0 1 (by decide))
  have Z4532 := (m.poolC true [28, 41] [32] 0 1 (by decide))
  have Z4540 := (m.poolC true [28, 55] [32] 0 1 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4548 := (m.poolC true [28, 61] [32] 0 1 (by decide))
  have Z4552 := (m.poolC true [28, 62] [32] 0 1 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4565 := (m.poolC true [31, 41] [16] 0 0 (by decide))
  have Z4567 := (m.poolC true [31, 41] [32] 0 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4577 := (m.poolC true [31, 59] [16] 0 0 (by decide))
  have Z4579 := (m.poolC true [31, 59] [32] 0 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4620 := (m.poolC true [35, 62] [32] 0 1 (by decide))
  have Z4628 := (m.poolC true [37, 41] [32] 0 1 (by decide))
  have Z4636 := (m.poolC true [37, 55] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4644 := (m.poolC true [37, 61] [32] 0 1 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4668 := (m.poolC true [38, 61] [32] 0 1 (by decide))
  have Z4672 := (m.poolC true [38, 62] [32] 0 1 (by decide))
  have Z4680 := (m.poolC true [41, 55] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4688 := (m.poolC true [41, 61] [32] 0 1 (by decide))
  have Z4692 := (m.poolC true [41, 62] [32] 0 1 (by decide))
  have Z4712 := (m.poolC true [55, 59] [32] 0 1 (by decide))
  have Z4716 := (m.poolC true [55, 61] [32] 0 1 (by decide))
  have Z4720 := (m.poolC true [55, 62] [32] 0 1 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4732 := (m.poolC true [61, 62] [32] 0 1 (by decide))
  have Z4734 := (m.poolC true [7, 11, 14] [] 0 0 (by decide))
  have Z4736 := (m.poolC true [7, 11, 21] [] 0 0 (by decide))
  have Z4737 := (m.poolC true [7, 11, 22] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4739 := (m.poolC true [7, 11, 26] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4747 := (m.poolC true [7, 11, 55] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4750 := (m.poolC true [7, 11, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4776 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4778 := (m.poolC true [7, 14, 41] [] 0 0 (by decide))
  have Z4780 := (m.poolC true [7, 14, 55] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4784 := (m.poolC true [7, 19, 21] [] 0 0 (by decide))
  have Z4785 := (m.poolC true [7, 19, 22] [] 0 0 (by decide))
  have Z4787 := (m.poolC true [7, 19, 26] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4800 := (m.poolC true [7, 21, 25] [] 0 0 (by decide))
  have Z4801 := (m.poolC true [7, 21, 26] [] 0 0 (by decide))
  have Z4802 := (m.poolC true [7, 21, 28] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4804 := (m.poolC true [7, 21, 35] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 37] [] 0 0 (by decide))
  have Z4807 := (m.poolC true [7, 21, 41] [] 0 0 (by decide))
  have Z4809 := (m.poolC true [7, 21, 55] [] 0 0 (by decide))
  have Z4810 := (m.poolC true [7, 21, 59] [] 0 0 (by decide))
  have Z4811 := (m.poolC true [7, 21, 61] [] 0 0 (by decide))
  have Z4812 := (m.poolC true [7, 21, 62] [] 0 0 (by decide))
  have Z4813 := (m.poolC true [7, 22, 25] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4820 := (m.poolC true [7, 22, 41] [] 0 0 (by decide))
  have Z4822 := (m.poolC true [7, 22, 55] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4826 := (m.poolC true [7, 25, 26] [] 0 0 (by decide))
  have Z4827 := (m.poolC true [7, 25, 28] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4832 := (m.poolC true [7, 25, 41] [] 0 0 (by decide))
  have Z4834 := (m.poolC true [7, 25, 55] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4843 := (m.poolC true [7, 26, 41] [] 0 0 (by decide))
  have Z4845 := (m.poolC true [7, 26, 55] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4847 := (m.poolC true [7, 26, 61] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4853 := (m.poolC true [7, 28, 41] [] 0 0 (by decide))
  have Z4855 := (m.poolC true [7, 28, 55] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4857 := (m.poolC true [7, 28, 61] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4890 := (m.poolC true [7, 41, 55] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4892 := (m.poolC true [7, 41, 61] [] 0 0 (by decide))
  have Z4893 := (m.poolC true [7, 41, 62] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4922 := (m.poolC true [11, 14, 21] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4925 := (m.poolC true [11, 14, 26] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4928 := (m.poolC true [11, 14, 35] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4930 := (m.poolC true [11, 14, 38] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4933 := (m.poolC true [11, 14, 55] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4936 := (m.poolC true [11, 14, 62] [] 0 0 (by decide))
  have Z4937 := (m.poolC true [11, 19, 21] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4953 := (m.poolC true [11, 21, 25] [] 0 0 (by decide))
  have Z4954 := (m.poolC true [11, 21, 26] [] 0 0 (by decide))
  have Z4955 := (m.poolC true [11, 21, 28] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4958 := (m.poolC true [11, 21, 37] [] 0 0 (by decide))
  have Z4960 := (m.poolC true [11, 21, 41] [] 0 0 (by decide))
  have Z4962 := (m.poolC true [11, 21, 55] [] 0 0 (by decide))
  have Z4963 := (m.poolC true [11, 21, 59] [] 0 0 (by decide))
  have Z4964 := (m.poolC true [11, 21, 61] [] 0 0 (by decide))
  have Z4965 := (m.poolC true [11, 21, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4971 := (m.poolC true [11, 22, 37] [] 0 0 (by decide))
  have Z4973 := (m.poolC true [11, 22, 41] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4979 := (m.poolC true [11, 25, 26] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4984 := (m.poolC true [11, 25, 38] [] 0 0 (by decide))
  have Z4985 := (m.poolC true [11, 25, 41] [] 0 0 (by decide))
  have Z4987 := (m.poolC true [11, 25, 55] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4990 := (m.poolC true [11, 25, 62] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4998 := (m.poolC true [11, 26, 55] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5001 := (m.poolC true [11, 26, 62] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5006 := (m.poolC true [11, 28, 41] [] 0 0 (by decide))
  have Z5008 := (m.poolC true [11, 28, 55] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5028 := (m.poolC true [11, 35, 62] [] 0 0 (by decide))
  have Z5032 := (m.poolC true [11, 37, 55] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5038 := (m.poolC true [11, 38, 55] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5041 := (m.poolC true [11, 38, 62] [] 0 0 (by decide))
  have Z5043 := (m.poolC true [11, 41, 55] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5051 := (m.poolC true [11, 55, 59] [] 0 0 (by decide))
  have Z5052 := (m.poolC true [11, 55, 61] [] 0 0 (by decide))
  have Z5053 := (m.poolC true [11, 55, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5056 := (m.poolC true [11, 61, 62] [] 0 0 (by decide))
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
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5208 := (m.poolC true [14, 21, 22] [] 0 0 (by decide))
  have Z5209 := (m.poolC true [14, 21, 25] [] 0 0 (by decide))
  have Z5210 := (m.poolC true [14, 21, 26] [] 0 0 (by decide))
  have Z5211 := (m.poolC true [14, 21, 28] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5214 := (m.poolC true [14, 21, 37] [] 0 0 (by decide))
  have Z5215 := (m.poolC true [14, 21, 38] [] 0 0 (by decide))
  have Z5216 := (m.poolC true [14, 21, 41] [] 0 0 (by decide))
  have Z5218 := (m.poolC true [14, 21, 55] [] 0 0 (by decide))
  have Z5219 := (m.poolC true [14, 21, 59] [] 0 0 (by decide))
  have Z5220 := (m.poolC true [14, 21, 61] [] 0 0 (by decide))
  have Z5221 := (m.poolC true [14, 21, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5229 := (m.poolC true [14, 22, 41] [] 0 0 (by decide))
  have Z5231 := (m.poolC true [14, 22, 55] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5233 := (m.poolC true [14, 22, 61] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5238 := (m.poolC true [14, 25, 35] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5241 := (m.poolC true [14, 25, 41] [] 0 0 (by decide))
  have Z5243 := (m.poolC true [14, 25, 55] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5246 := (m.poolC true [14, 25, 62] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5251 := (m.poolC true [14, 26, 38] [] 0 0 (by decide))
  have Z5252 := (m.poolC true [14, 26, 41] [] 0 0 (by decide))
  have Z5254 := (m.poolC true [14, 26, 55] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5256 := (m.poolC true [14, 26, 61] [] 0 0 (by decide))
  have Z5257 := (m.poolC true [14, 26, 62] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5264 := (m.poolC true [14, 28, 55] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5283 := (m.poolC true [14, 35, 61] [] 0 0 (by decide))
  have Z5284 := (m.poolC true [14, 35, 62] [] 0 0 (by decide))
  have Z5286 := (m.poolC true [14, 37, 41] [] 0 0 (by decide))
  have Z5288 := (m.poolC true [14, 37, 55] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5294 := (m.poolC true [14, 38, 55] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5296 := (m.poolC true [14, 38, 61] [] 0 0 (by decide))
  have Z5297 := (m.poolC true [14, 38, 62] [] 0 0 (by decide))
  have Z5299 := (m.poolC true [14, 41, 55] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5301 := (m.poolC true [14, 41, 61] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5308 := (m.poolC true [14, 55, 61] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5312 := (m.poolC true [14, 61, 62] [] 0 0 (by decide))
  have Z5314 := (m.poolC true [19, 21, 25] [] 0 0 (by decide))
  have Z5315 := (m.poolC true [19, 21, 26] [] 0 0 (by decide))
  have Z5316 := (m.poolC true [19, 21, 28] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5318 := (m.poolC true [19, 21, 35] [] 0 0 (by decide))
  have Z5319 := (m.poolC true [19, 21, 37] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5323 := (m.poolC true [19, 21, 55] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5325 := (m.poolC true [19, 21, 61] [] 0 0 (by decide))
  have Z5326 := (m.poolC true [19, 21, 62] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5329 := (m.poolC true [19, 22, 28] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5331 := (m.poolC true [19, 22, 35] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5334 := (m.poolC true [19, 22, 41] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5341 := (m.poolC true [19, 25, 28] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5351 := (m.poolC true [19, 25, 62] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5359 := (m.poolC true [19, 26, 55] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5362 := (m.poolC true [19, 26, 62] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5369 := (m.poolC true [19, 28, 55] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5406 := (m.poolC true [19, 41, 61] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5419 := (m.poolC true [21, 22, 26] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5427 := (m.poolC true [21, 22, 55] [] 0 0 (by decide))
  have Z5428 := (m.poolC true [21, 22, 59] [] 0 0 (by decide))
  have Z5430 := (m.poolC true [21, 22, 62] [] 0 0 (by decide))
  have Z5431 := (m.poolC true [21, 25, 26] [] 0 0 (by decide))
  have Z5432 := (m.poolC true [21, 25, 28] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5434 := (m.poolC true [21, 25, 35] [] 0 0 (by decide))
  have Z5435 := (m.poolC true [21, 25, 37] [] 0 0 (by decide))
  have Z5437 := (m.poolC true [21, 25, 41] [] 0 0 (by decide))
  have Z5439 := (m.poolC true [21, 25, 55] [] 0 0 (by decide))
  have Z5440 := (m.poolC true [21, 25, 59] [] 0 0 (by decide))
  have Z5442 := (m.poolC true [21, 25, 62] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5448 := (m.poolC true [21, 26, 41] [] 0 0 (by decide))
  have Z5450 := (m.poolC true [21, 26, 55] [] 0 0 (by decide))
  have Z5451 := (m.poolC true [21, 26, 59] [] 0 0 (by decide))
  have Z5453 := (m.poolC true [21, 26, 62] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5455 := (m.poolC true [21, 28, 35] [] 0 0 (by decide))
  have Z5456 := (m.poolC true [21, 28, 37] [] 0 0 (by decide))
  have Z5458 := (m.poolC true [21, 28, 41] [] 0 0 (by decide))
  have Z5460 := (m.poolC true [21, 28, 55] [] 0 0 (by decide))
  have Z5461 := (m.poolC true [21, 28, 59] [] 0 0 (by decide))
  have Z5463 := (m.poolC true [21, 28, 62] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5485 := (m.poolC true [21, 37, 59] [] 0 0 (by decide))
  have Z5487 := (m.poolC true [21, 37, 62] [] 0 0 (by decide))
  have Z5495 := (m.poolC true [21, 41, 55] [] 0 0 (by decide))
  have Z5496 := (m.poolC true [21, 41, 59] [] 0 0 (by decide))
  have Z5498 := (m.poolC true [21, 41, 62] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5504 := (m.poolC true [21, 55, 61] [] 0 0 (by decide))
  have Z5505 := (m.poolC true [21, 55, 62] [] 0 0 (by decide))
  have Z5506 := (m.poolC true [21, 59, 61] [] 0 0 (by decide))
  have Z5507 := (m.poolC true [21, 59, 62] [] 0 0 (by decide))
  have Z5508 := (m.poolC true [21, 61, 62] [] 0 0 (by decide))
  have Z5510 := (m.poolC true [22, 25, 28] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5513 := (m.poolC true [22, 25, 37] [] 0 0 (by decide))
  have Z5515 := (m.poolC true [22, 25, 41] [] 0 0 (by decide))
  have Z5517 := (m.poolC true [22, 25, 55] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5519 := (m.poolC true [22, 25, 61] [] 0 0 (by decide))
  have Z5520 := (m.poolC true [22, 25, 62] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5528 := (m.poolC true [22, 26, 55] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5531 := (m.poolC true [22, 26, 62] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5581 := (m.poolC true [22, 55, 59] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5597 := (m.poolC true [25, 26, 62] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5600 := (m.poolC true [25, 28, 37] [] 0 0 (by decide))
  have Z5604 := (m.poolC true [25, 28, 55] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5607 := (m.poolC true [25, 28, 62] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5639 := (m.poolC true [25, 41, 55] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5641 := (m.poolC true [25, 41, 61] [] 0 0 (by decide))
  have Z5642 := (m.poolC true [25, 41, 62] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5648 := (m.poolC true [25, 55, 61] [] 0 0 (by decide))
  have Z5649 := (m.poolC true [25, 55, 62] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5652 := (m.poolC true [25, 61, 62] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5689 := (m.poolC true [26, 38, 55] [] 0 0 (by decide))
  have Z5696 := (m.poolC true [26, 41, 61] [] 0 0 (by decide))
  have Z5697 := (m.poolC true [26, 41, 62] [] 0 0 (by decide))
  have Z5702 := (m.poolC true [26, 55, 59] [] 0 0 (by decide))
  have Z5704 := (m.poolC true [26, 55, 62] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5707 := (m.poolC true [26, 61, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5739 := (m.poolC true [28, 41, 55] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5752 := (m.poolC true [28, 61, 62] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5824 := (m.poolC true [37, 41, 55] [] 0 0 (by decide))
  have Z5826 := (m.poolC true [37, 41, 61] [] 0 0 (by decide))
  have Z5827 := (m.poolC true [37, 41, 62] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5857 := (m.poolC true [41, 55, 59] [] 0 0 (by decide))
  have Z5858 := (m.poolC true [41, 55, 61] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5869 := (m.poolC true [55, 59, 61] [] 0 0 (by decide))
  have Z5870 := (m.poolC true [55, 59, 62] [] 0 0 (by decide))
  have Z5871 := (m.poolC true [55, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5906 := (m.poolC false [23] [40, 46] 0 1 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5960 := (m.poolC false [3, 6] [46] 0 1 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5992 := (m.poolC false [3, 27] [46] 0 1 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6000 := (m.poolC false [3, 30] [46] 0 1 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6016 := (m.poolC false [3, 53] [46] 0 1 (by decide))
  have Z6020 := (m.poolC false [3, 54] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6036 := (m.poolC false [5, 9] [46] 0 1 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6060 := (m.poolC false [5, 24] [46] 0 1 (by decide))
  have Z6062 := (m.poolC false [5, 27] [40] 1 0 (by decide))
  have Z6064 := (m.poolC false [5, 27] [46] 0 1 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6076 := (m.poolC false [5, 33] [46] 0 1 (by decide))
  have Z6084 := (m.poolC false [5, 51] [46] 0 1 (by decide))
  have Z6088 := (m.poolC false [5, 53] [46] 0 1 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6096 := (m.poolC false [5, 57] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6124 := (m.poolC false [6, 23] [46] 0 1 (by decide))
  have Z6132 := (m.poolC false [6, 27] [46] 0 1 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6140 := (m.poolC false [6, 30] [46] 0 1 (by decide))
  have Z6144 := (m.poolC false [6, 33] [46] 0 1 (by decide))
  have Z6148 := (m.poolC false [6, 39] [46] 0 1 (by decide))
  have Z6152 := (m.poolC false [6, 51] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6176 := (m.poolC false [9, 17] [46] 0 1 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6184 := (m.poolC false [9, 20] [46] 0 1 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6188 := (m.poolC false [9, 23] [46] 0 1 (by decide))
  have Z6196 := (m.poolC false [9, 27] [46] 0 1 (by decide))
  have Z6208 := (m.poolC false [9, 33] [46] 0 1 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6220 := (m.poolC false [9, 53] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6310 := (m.poolC false [17, 27] [40] 1 0 (by decide))
  have Z6312 := (m.poolC false [17, 27] [46] 0 1 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6324 := (m.poolC false [17, 33] [46] 0 1 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6352 := (m.poolC false [18, 20] [46] 0 1 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6356 := (m.poolC false [18, 23] [46] 0 1 (by decide))
  have Z6364 := (m.poolC false [18, 27] [46] 0 1 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6372 := (m.poolC false [18, 30] [46] 0 1 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6376 := (m.poolC false [18, 33] [46] 0 1 (by decide))
  have Z6380 := (m.poolC false [18, 39] [46] 0 1 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6388 := (m.poolC false [18, 53] [46] 0 1 (by decide))
  have Z6392 := (m.poolC false [18, 54] [46] 0 1 (by decide))
  have Z6396 := (m.poolC false [18, 57] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6410 := (m.poolC false [20, 27] [40] 1 0 (by decide))
  have Z6412 := (m.poolC false [20, 27] [46] 0 1 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6424 := (m.poolC false [20, 33] [46] 0 1 (by decide))
  have Z6425 := (m.poolC false [20, 39] [40] 0 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6454 := (m.poolC false [23, 27] [40] 1 0 (by decide))
  have Z6456 := (m.poolC false [23, 27] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6462 := (m.poolC false [23, 30] [40] 1 0 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6468 := (m.poolC false [23, 33] [46] 0 1 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6480 := (m.poolC false [23, 53] [46] 0 1 (by decide))
  have Z6484 := (m.poolC false [23, 54] [46] 0 1 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6496 := (m.poolC false [24, 27] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6501 := (m.poolC false [24, 30] [40] 0 0 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6504 := (m.poolC false [24, 30] [46] 0 1 (by decide))
  have Z6508 := (m.poolC false [24, 33] [46] 0 1 (by decide))
  have Z6520 := (m.poolC false [24, 53] [46] 0 1 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6534 := (m.poolC false [27, 29] [40] 1 0 (by decide))
  have Z6536 := (m.poolC false [27, 29] [46] 0 1 (by decide))
  have Z6538 := (m.poolC false [27, 30] [40] 1 0 (by decide))
  have Z6540 := (m.poolC false [27, 30] [46] 0 1 (by decide))
  have Z6552 := (m.poolC false [27, 51] [46] 0 1 (by decide))
  have Z6554 := (m.poolC false [27, 53] [40] 1 0 (by decide))
  have Z6556 := (m.poolC false [27, 53] [46] 0 1 (by decide))
  have Z6560 := (m.poolC false [27, 54] [46] 0 1 (by decide))
  have Z6564 := (m.poolC false [27, 57] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6604 := (m.poolC false [30, 33] [46] 0 1 (by decide))
  have Z6608 := (m.poolC false [30, 39] [46] 0 1 (by decide))
  have Z6612 := (m.poolC false [30, 51] [46] 0 1 (by decide))
  have Z6614 := (m.poolC false [30, 53] [40] 1 0 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6632 := (m.poolC false [33, 39] [46] 0 1 (by decide))
  have Z6636 := (m.poolC false [33, 51] [46] 0 1 (by decide))
  have Z6640 := (m.poolC false [33, 53] [46] 0 1 (by decide))
  have Z6644 := (m.poolC false [33, 54] [46] 0 1 (by decide))
  have Z6648 := (m.poolC false [33, 57] [46] 0 1 (by decide))
  have Z6656 := (m.poolC false [39, 51] [46] 0 1 (by decide))
  have Z6660 := (m.poolC false [39, 53] [46] 0 1 (by decide))
  have Z6664 := (m.poolC false [39, 54] [46] 0 1 (by decide))
  have Z6676 := (m.poolC false [51, 53] [46] 0 1 (by decide))
  have Z6680 := (m.poolC false [51, 54] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6704 := (m.poolC false [54, 57] [46] 0 1 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6783 := (m.poolC false [3, 17, 27] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 18, 27] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 23, 27] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6831 := (m.poolC false [3, 24, 30] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6837 := (m.poolC false [3, 24, 57] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 27, 29] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 27, 30] [] 0 0 (by decide))
  have Z6842 := (m.poolC false [3, 27, 39] [] 0 0 (by decide))
  have Z6843 := (m.poolC false [3, 27, 51] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6884 := (m.poolC false [5, 6, 9] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6890 := (m.poolC false [5, 6, 24] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 27] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6907 := (m.poolC false [5, 9, 27] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6914 := (m.poolC false [5, 9, 54] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6936 := (m.poolC false [5, 17, 27] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 18, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 18, 27] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 18, 53] [] 0 0 (by decide))
  have Z6956 := (m.poolC false [5, 18, 54] [] 0 0 (by decide))
  have Z6957 := (m.poolC false [5, 18, 57] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 20, 27] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6971 := (m.poolC false [5, 23, 24] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 23, 27] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 23, 30] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 27] [] 0 0 (by decide))
  have Z6988 := (m.poolC false [5, 24, 53] [] 0 0 (by decide))
  have Z6989 := (m.poolC false [5, 24, 54] [] 0 0 (by decide))
  have Z6990 := (m.poolC false [5, 24, 57] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 27, 29] [] 0 0 (by decide))
  have Z6995 := (m.poolC false [5, 27, 39] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 27, 53] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 27, 54] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 27, 57] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7013 := (m.poolC false [5, 30, 54] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7038 := (m.poolC false [6, 9, 17] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7042 := (m.poolC false [6, 9, 24] [] 0 0 (by decide))
  have Z7043 := (m.poolC false [6, 9, 27] [] 0 0 (by decide))
  have Z7048 := (m.poolC false [6, 9, 51] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7071 := (m.poolC false [6, 17, 24] [] 0 0 (by decide))
  have Z7072 := (m.poolC false [6, 17, 27] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 18, 23] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7092 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7107 := (m.poolC false [6, 23, 24] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 23, 27] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7114 := (m.poolC false [6, 23, 53] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 27] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7125 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7126 := (m.poolC false [6, 24, 57] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 27, 29] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 27, 54] [] 0 0 (by decide))
  have Z7137 := (m.poolC false [6, 29, 30] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7188 := (m.poolC false [9, 17, 18] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7192 := (m.poolC false [9, 17, 27] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7194 := (m.poolC false [9, 17, 30] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7198 := (m.poolC false [9, 17, 53] [] 0 0 (by decide))
  have Z7199 := (m.poolC false [9, 17, 54] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7205 := (m.poolC false [9, 18, 27] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7211 := (m.poolC false [9, 18, 53] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7217 := (m.poolC false [9, 20, 27] [] 0 0 (by decide))
  have Z7223 := (m.poolC false [9, 20, 53] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7227 := (m.poolC false [9, 23, 24] [] 0 0 (by decide))
  have Z7228 := (m.poolC false [9, 23, 27] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7230 := (m.poolC false [9, 23, 30] [] 0 0 (by decide))
  have Z7231 := (m.poolC false [9, 23, 33] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7235 := (m.poolC false [9, 23, 54] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7238 := (m.poolC false [9, 24, 27] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7240 := (m.poolC false [9, 24, 30] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7244 := (m.poolC false [9, 24, 53] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7248 := (m.poolC false [9, 27, 29] [] 0 0 (by decide))
  have Z7249 := (m.poolC false [9, 27, 30] [] 0 0 (by decide))
  have Z7250 := (m.poolC false [9, 27, 33] [] 0 0 (by decide))
  have Z7251 := (m.poolC false [9, 27, 39] [] 0 0 (by decide))
  have Z7253 := (m.poolC false [9, 27, 53] [] 0 0 (by decide))
  have Z7255 := (m.poolC false [9, 27, 57] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7268 := (m.poolC false [9, 30, 53] [] 0 0 (by decide))
  have Z7269 := (m.poolC false [9, 30, 54] [] 0 0 (by decide))
  have Z7283 := (m.poolC false [9, 51, 53] [] 0 0 (by decide))
  have Z7284 := (m.poolC false [9, 51, 54] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7401 := (m.poolC false [17, 18, 27] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7413 := (m.poolC false [17, 20, 27] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7421 := (m.poolC false [17, 20, 57] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7424 := (m.poolC false [17, 23, 27] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7434 := (m.poolC false [17, 24, 27] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7436 := (m.poolC false [17, 24, 30] [] 0 0 (by decide))
  have Z7437 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7440 := (m.poolC false [17, 24, 53] [] 0 0 (by decide))
  have Z7441 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7444 := (m.poolC false [17, 27, 29] [] 0 0 (by decide))
  have Z7445 := (m.poolC false [17, 27, 30] [] 0 0 (by decide))
  have Z7447 := (m.poolC false [17, 27, 39] [] 0 0 (by decide))
  have Z7448 := (m.poolC false [17, 27, 51] [] 0 0 (by decide))
  have Z7449 := (m.poolC false [17, 27, 53] [] 0 0 (by decide))
  have Z7450 := (m.poolC false [17, 27, 54] [] 0 0 (by decide))
  have Z7451 := (m.poolC false [17, 27, 57] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7465 := (m.poolC false [17, 30, 54] [] 0 0 (by decide))
  have Z7466 := (m.poolC false [17, 30, 57] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7484 := (m.poolC false [17, 53, 57] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [18, 20, 27] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7495 := (m.poolC false [18, 20, 39] [] 0 0 (by decide))
  have Z7498 := (m.poolC false [18, 20, 54] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [18, 23, 27] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [18, 23, 53] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [18, 24, 27] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7519 := (m.poolC false [18, 24, 54] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [18, 27, 29] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [18, 27, 30] [] 0 0 (by decide))
  have Z7525 := (m.poolC false [18, 27, 39] [] 0 0 (by decide))
  have Z7526 := (m.poolC false [18, 27, 51] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [18, 27, 57] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7546 := (m.poolC false [18, 33, 39] [] 0 0 (by decide))
  have Z7547 := (m.poolC false [18, 33, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [20, 23, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [20, 23, 27] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [20, 24, 27] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7585 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [20, 27, 29] [] 0 0 (by decide))
  have Z7591 := (m.poolC false [20, 27, 39] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [20, 27, 53] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [20, 27, 54] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [20, 27, 57] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7606 := (m.poolC false [20, 30, 39] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7614 := (m.poolC false [20, 33, 53] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7628 := (m.poolC false [20, 53, 57] [] 0 0 (by decide))
  have Z7630 := (m.poolC false [20, 54, 57] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [23, 24, 27] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7635 := (m.poolC false [23, 24, 30] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7638 := (m.poolC false [23, 24, 51] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [23, 24, 53] [] 0 0 (by decide))
  have Z7640 := (m.poolC false [23, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [23, 27, 29] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [23, 27, 30] [] 0 0 (by decide))
  have Z7646 := (m.poolC false [23, 27, 39] [] 0 0 (by decide))
  have Z7647 := (m.poolC false [23, 27, 51] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [23, 27, 53] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [23, 27, 54] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [23, 27, 57] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7663 := (m.poolC false [23, 30, 53] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7665 := (m.poolC false [23, 30, 57] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7682 := (m.poolC false [23, 53, 54] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7685 := (m.poolC false [23, 54, 57] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 27, 29] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 27, 30] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 27, 33] [] 0 0 (by decide))
  have Z7691 := (m.poolC false [24, 27, 39] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 27, 53] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 27, 54] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 27, 57] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7705 := (m.poolC false [24, 30, 33] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7709 := (m.poolC false [24, 30, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 30, 57] [] 0 0 (by decide))
  have Z7712 := (m.poolC false [24, 33, 39] [] 0 0 (by decide))
  have Z7716 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7719 := (m.poolC false [24, 39, 53] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7723 := (m.poolC false [24, 51, 53] [] 0 0 (by decide))
  have Z7724 := (m.poolC false [24, 51, 54] [] 0 0 (by decide))
  have Z7727 := (m.poolC false [24, 53, 54] [] 0 0 (by decide))
  have Z7728 := (m.poolC false [24, 53, 57] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [27, 29, 30] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [27, 29, 33] [] 0 0 (by decide))
  have Z7735 := (m.poolC false [27, 29, 39] [] 0 0 (by decide))
  have Z7736 := (m.poolC false [27, 29, 51] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [27, 29, 53] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [27, 29, 54] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [27, 29, 57] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [27, 30, 53] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [27, 30, 54] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [27, 30, 57] [] 0 0 (by decide))
  have Z7748 := (m.poolC false [27, 33, 39] [] 0 0 (by decide))
  have Z7754 := (m.poolC false [27, 39, 51] [] 0 0 (by decide))
  have Z7755 := (m.poolC false [27, 39, 53] [] 0 0 (by decide))
  have Z7756 := (m.poolC false [27, 39, 54] [] 0 0 (by decide))
  have Z7757 := (m.poolC false [27, 39, 57] [] 0 0 (by decide))
  have Z7759 := (m.poolC false [27, 51, 53] [] 0 0 (by decide))
  have Z7760 := (m.poolC false [27, 51, 54] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [27, 53, 54] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [27, 53, 57] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
  have Z7783 := (m.poolC false [29, 39, 53] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7787 := (m.poolC false [29, 51, 53] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7791 := (m.poolC false [29, 53, 54] [] 0 0 (by decide))
  have Z7801 := (m.poolC false [30, 33, 57] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7809 := (m.poolC false [30, 51, 54] [] 0 0 (by decide))
  have Z7813 := (m.poolC false [30, 53, 57] [] 0 0 (by decide))
  have Z7815 := (m.poolC false [30, 54, 57] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  intro h14 h16 h48 h64 h78 h81 h88 h92 h93 h112 h118
  have u14 := posOk (f:=f) (i:=14) ((cell (p:=z) (x:=13) (s:=0) (by decide) (by decide)).mpr h14)
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u64 := posOk (f:=f) (i:=64) ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mpr h64)
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := negOk (f:=f) (i:=88) (fun eq => h88 ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := negOk (f:=f) (i:=118) (fun eq => h118 ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u15 := (R u48 (R u16 (R u14 Z781 14) 16) 48)
  have u12 := (R u48 (R u16 (R u14 Z790 14) 16) 48)
  have u8 := (R u48 (R u16 (R u14 Z792 14) 16) 48)
  have u32 := (R u48 (R u16 (R u14 Z793 14) 16) 48)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u46 := (R u48 (R u45 (R u14 Z2333 14) 45) 48)
  have u47 := (R u48 (R u45 (R u43 Z2383 43) 45) 48)
  have u44 := (R u64 (R u48 (R u16 Z2454 16) 48) 64)
  have u40 := (R u64 (R u48 (R u16 Z2455 16) 48) 64)
  have u49 := Z2488
  have u113 := Z2489
  have u128 := (R u64 Z3264 64)
  have good : Claims4 f s36882 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3540,(R Z7005 u118 118),(R u1 Z3 1)⟩,⟨Z990,(R Z4787 u8 8),Z7702,Z990⟩,⟨(R (R (R Z1673 u88 88) u92 92) u128 128),(R Z5329 u93 93),(R (R (R Z1673 u88 88) u92 92) u128 128),(R (R (R Z1673 u88 88) u92 92) u128 128)⟩,⟨Z2653,Z6060,Z2653,Z2653⟩⟩,⟨⟨Z176,Z3724,(R Z7229 u88 88),Z176⟩,⟨Z1114,(R Z4901 u8 8),Z1114,Z1114⟩,⟨(R u45 Z1905 45),(R Z5456 u93 93),(R u45 Z1905 45),(R u45 Z1905 45)⟩,⟨Z2829,(R Z6380 u40 40),Z2829,Z2829⟩⟩,⟨⟨Z349,(R (R Z4084 u12 12) u32 32),(R (R Z7447 u40 40) u92 92),Z349⟩,⟨Z1283,(R (R Z5009 u12 12) u93 93),Z1283,Z1283⟩,⟨(R u109 (R u107 Z2140 107) 109),(R (R Z5598 u32 32) u93 93),(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2995,Z6612,Z2995,Z2995⟩⟩,⟨⟨(R u45 (R u14 Z628 14) 45),(R Z4544 u93 93),Z7585,(R u45 (R u14 Z628 14) 45)⟩,⟨(R Z1407 u92 92),(R Z5238 u15 15),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨(R u109 Z2363 109),(R Z5759 u32 32),(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3252,Z6892,Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3575,Z7077,(R u65 Z30 65)⟩,⟨Z1006,(R Z4811 u8 8),(R (R Z7735 u40 40) u92 92),Z1006⟩,⟨Z1755,Z5362,Z1755,Z1755⟩,⟨Z2674,(R Z6132 u92 92),Z2674,Z2674⟩⟩,⟨⟨(R u1 Z200 1),Z3810,(R (R Z7251 u40 40) u92 92),(R u1 Z200 1)⟩,⟨Z1153,(R (R Z4935 u12 12) u15 15),Z1153,Z1153⟩,⟨Z1976,Z5487,Z1976,Z1976⟩,⟨(R u64 Z2849 64),(R Z6426 u40 40),(R u64 Z2849 64),(R u64 Z2849 64)⟩⟩,⟨⟨(R u1 Z423 1),(R Z4228 u15 15),(R Z7489 u88 88),(R u1 Z423 1)⟩,⟨Z1315,(R Z5038 u12 12),Z1315,Z1315⟩,⟨(R u43 Z2216 43),Z5635,(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u107 Z3044 107),(R Z6696 u118 118),(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z776,Z4612,(R Z7618 u40 40),Z776⟩,⟨Z1470,(R (R (R Z5258 u15 15) u32 32) u93 93),Z1470,Z1470⟩,⟨(R u113 Z2512 113),(R Z5778 u32 32),(R u113 Z2512 113),(R u113 Z2512 113)⟩,⟨Z3321,Z6933,Z3321,Z3321⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3632,(R Z7128 u92 92),(R u65 Z64 65)⟩,⟨Z1057,(R Z4836 u8 8),(R (R Z7764 u92 92) u118 118),Z1057⟩,⟨(R u43 Z1802 43),Z5400,(R u43 Z1802 43),(R u43 Z1802 43)⟩,⟨(R Z2731 u118 118),(R Z6220 u118 118),(R Z2731 u118 118),(R Z2731 u118 118)⟩⟩,⟨⟨(R Z270 u8 8),Z3860,Z7402,(R Z270 u8 8)⟩,⟨Z1174,(R Z4960 u12 12),Z1174,Z1174⟩,⟨Z2026,Z5519,Z2026,Z2026⟩,⟨(R u113 Z2928 113),(R Z6466 u88 88),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z495,Z4340,(R Z7516 u40 40),Z495⟩,⟨Z1333,(R Z5196 u15 15),Z1333,Z1333⟩,⟨(R u107 Z2239 107),(R Z5668 u32 32),(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨Z3105,Z6809,Z3105,Z3105⟩⟩,⟨⟨Z924,Z4720,(R (R Z7649 u88 88) u92 92),Z924⟩,⟨(R u14 Z1539 14),(R Z5284 u15 15),(R u14 Z1539 14),(R u14 Z1539 14)⟩,⟨(R u49 Z2532 49),Z5859,(R u49 Z2532 49),(R u49 Z2532 49)⟩,⟨Z3385,Z6956,Z3385,Z3385⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3682,(R Z7196 u40 40),(R u65 Z117 65)⟩,⟨Z1098,(R (R Z4860 u8 8) u32 32),Z7815,Z1098⟩,⟨Z1875,Z5431,Z1875,Z1875⟩,⟨Z2804,Z6332,Z2804,Z2804⟩⟩,⟨⟨(R (R Z321 u8 8) u15 15),(R Z4004 u8 8),(R (R Z7428 u40 40) u88 88),(R (R Z321 u8 8) u15 15)⟩,⟨Z1202,(R (R Z4980 u12 12) u93 93),Z1202,Z1202⟩,⟨Z2082,(R Z5548 u32 32),Z2082,Z2082⟩,⟨Z2975,(R Z6520 u118 118),Z2975,Z2975⟩⟩,⟨⟨(R u107 Z548 107),Z4456,(R Z7552 u40 40),(R u107 Z548 107)⟩,⟨Z1363,(R Z5218 u15 15),Z1363,Z1363⟩,⟨(R u109 Z2315 109),(R (R Z5713 u32 32) u93 93),(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3176,Z6851,Z3176,Z3176⟩⟩,⟨⟨Z959,(R (R Z4750 u8 8) u12 12),(R (R Z7675 u40 40) u88 88),Z959⟩,⟨Z1603,(R Z5310 u15 15),Z1603,Z1603⟩,⟨(R u113 Z2604 113),Z5994,(R u113 Z2604 113),(R u113 Z2604 113)⟩,⟨Z3495,(R Z6977 u88 88),Z3495,Z3495⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3547,Z7014,(R u1 Z8 1)⟩,⟨Z994,(R Z4797 u8 8),Z7709,Z994⟩,⟨(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),Z5334,(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1677 u80 80) u88 88) u92 92) u128 128)⟩,⟨Z2662,Z6070,Z2662,Z2662⟩⟩,⟨⟨Z182,Z3739,(R (R Z7234 u88 88) u118 118),Z182⟩,⟨Z1127,(R (R Z4922 u12 12) u15 15),Z1127,Z1127⟩,⟨(R u109 Z1930 109),(R Z5463 u93 93),(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨Z2834,Z6396,Z2834,Z2834⟩⟩,⟨⟨Z380,(R Z4112 u12 12),(R Z7451 u92 92),Z380⟩,⟨(R (R Z1302 u81 81) u93 93),(R (R Z5013 u12 12) u32 32),(R (R Z1302 u81 81) u93 93),(R (R Z1302 u81 81) u93 93)⟩,⟨(R (R Z2176 u44 44) u46 46),(R Z5606 u93 93),(R (R Z2176 u44 44) u46 46),(R (R Z2176 u44 44) u46 46)⟩,⟨Z2999,(R Z6632 u40 40),Z2999,Z2999⟩⟩,⟨⟨(R u14 Z676 14),(R Z4560 u32 32),(R (R Z7593 u92 92) u118 118),(R u14 Z676 14)⟩,⟨(R Z1411 u92 92),(R Z5243 u15 15),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨(R u109 (R u107 Z2421 107) 109),(R Z5764 u32 32),(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨(R Z3261 u128 128),Z6902,(R Z3261 u128 128),(R Z3261 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3585,(R Z7091 u118 118),(R u1 Z36 1)⟩,⟨Z1018,(R Z4820 u8 8),(R Z7739 u92 92),Z1018⟩,⟨Z1771,(R Z5372 u93 93),Z1771,Z1771⟩,⟨Z2678,(R Z6148 u40 40),Z2678,Z2678⟩⟩,⟨⟨(R u65 Z226 65),Z3818,Z7258,(R u65 Z226 65)⟩,⟨Z1157,(R (R Z4942 u12 12) u32 32),Z1157,Z1157⟩,⟨Z1991,Z5503,Z1991,Z1991⟩,⟨(R u64 Z2858 64),(R Z6436 u118 118),(R u64 Z2858 64),(R u64 Z2858 64)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4248 u15 15),(R Z7495 u40 40),(R u65 Z440 65)⟩,⟨Z1319,(R Z5044 u12 12),Z1319,Z1319⟩,⟨(R u107 Z2226 107),Z5642,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u64 Z3065 64),Z6739,(R u64 Z3065 64),(R u64 Z3065 64)⟩⟩,⟨⟨(R u49 (R u1 Z850 1) 49),Z4636,(R Z7634 u88 88),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1488,(R (R Z5266 u15 15) u93 93),Z1488,Z1488⟩,⟨(R u113 Z2518 113),(R Z5786 u32 32),(R u113 Z2518 113),(R u113 Z2518 113)⟩,⟨Z3326,Z6937,Z3326,Z3326⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3641,(R Z7139 u40 40),(R u65 Z68 65)⟩,⟨Z1071,(R Z4843 u8 8),(R Z7778 u118 118),Z1071⟩,⟨(R u107 Z1828 107),Z5412,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2750,Z6300,Z2750,Z2750⟩⟩,⟨⟨Z285,Z3873,(R Z7407 u118 118),Z285⟩,⟨Z1188,(R Z4965 u12 12),Z1188,Z1188⟩,⟨Z2034,Z5528,Z2034,Z2034⟩,⟨Z2946,(R Z6474 u88 88),Z2946,Z2946⟩⟩,⟨⟨Z505,Z4364,(R (R Z7525 u40 40) u92 92),Z505⟩,⟨Z1341,(R Z5204 u15 15),Z1341,Z1341⟩,⟨(R u107 Z2271 107),Z5689,(R u107 Z2271 107),(R u107 Z2271 107)⟩,⟨(R u45 Z3124 45),(R (R Z6823 u40 40) u88 88),(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩,⟨⟨Z928,(R (R (R Z4734 u8 8) u12 12) u15 15),(R (R Z7654 u40 40) u88 88),Z928⟩,⟨Z1560,(R Z5290 u15 15),Z1560,Z1560⟩,⟨(R u113 Z2556 113),Z5869,(R u113 Z2556 113),(R u113 Z2556 113)⟩,⟨Z3412,(R Z6961 u92 92),Z3412,Z3412⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3688,(R Z7203 u88 88),(R u65 Z128 65)⟩,⟨Z1102,(R (R Z4865 u8 8) u32 32),(R (R Z7837 u40 40) u118 118),Z1102⟩,⟨Z1880,Z5435,Z1880,Z1880⟩,⟨Z2810,Z6342,Z2810,Z2810⟩⟩,⟨⟨Z331,(R (R Z4012 u8 8) u32 32),(R Z7432 u88 88),Z331⟩,⟨(R (R Z1222 u8 8) u32 32),(R Z4985 u12 12),(R (R Z1222 u8 8) u32 32),(R (R Z1222 u8 8) u32 32)⟩,⟨Z2091,Z5563,Z2091,Z2091⟩,⟨Z2982,(R Z6538 u92 92),Z2982,Z2982⟩⟩,⟨⟨(R u107 Z557 107),Z4480,(R (R Z7568 u88 88) u92 92),(R u107 Z557 107)⟩,⟨Z1369,(R Z5222 u15 15),Z1369,Z1369⟩,⟨(R u109 Z2319 109),(R Z5739 u93 93),(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨(R (R Z3205 u118 118) u128 128),(R Z6857 u40 40),(R (R Z3205 u118 118) u128 128),(R (R Z3205 u118 118) u128 128)⟩⟩,⟨⟨Z968,(R (R Z4771 u8 8) u15 15),(R (R Z7682 u88 88) u118 118),Z968⟩,⟨Z1607,Z5315,Z1607,Z1607⟩,⟨(R u113 Z2616 113),Z6012,(R u113 Z2616 113),(R u113 Z2616 113)⟩,⟨Z3501,(R Z6982 u92 92),Z3501,Z3501⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3557,(R Z7041 u88 88),(R u65 Z19 65)⟩,⟨Z998,(R Z4801 u8 8),(R (R Z7719 u40 40) u118 118),Z998⟩,⟨(R u113 (R u65 Z1720 65) 113),(R Z5342 u32 32),(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨Z2666,(R Z6088 u118 118),Z2666,Z2666⟩⟩,⟨⟨Z187,Z3765,Z7239,Z187⟩,⟨(R (R Z1144 u88 88) u118 118),(R (R (R Z4926 u12 12) u15 15) u93 93),(R (R Z1144 u88 88) u118 118),(R (R Z1144 u88 88) u118 118)⟩,⟨Z1950,(R Z5467 u32 32),Z1950,Z1950⟩,⟨Z2838,(R Z6410 u92 92),Z2838,Z2838⟩⟩,⟨⟨(R (R Z400 u80 80) u88 88),(R Z4196 u15 15),(R Z7457 u118 118),(R (R Z400 u80 80) u88 88)⟩,⟨Z1307,(R (R Z5018 u12 12) u32 32),Z1307,Z1307⟩,⟨Z2198,(R Z5610 u32 32),Z2198,Z2198⟩,⟨(R u43 Z3019 43),Z6648,(R u43 Z3019 43),(R u43 Z3019 43)⟩⟩,⟨⟨(R u14 Z688 14),(R Z4568 u32 32),(R Z7599 u40 40),(R u14 Z688 14)⟩,⟨Z1428,(R (R Z5247 u15 15) u93 93),Z1428,Z1428⟩,⟨(R u49 Z2496 49),(R Z5768 u32 32),(R u49 Z2496 49),(R u49 Z2496 49)⟩,⟨(R u64 (R u48 Z3267 48) 64),Z6906,(R u64 (R u48 Z3267 48) 64),(R u64 (R u48 Z3267 48) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3594,(R (R Z7108 u88 88) u92 92),(R u1 Z40 1)⟩,⟨(R (R Z1036 u88 88) u92 92),(R Z4825 u8 8),(R (R Z7748 u40 40) u92 92),(R (R Z1036 u88 88) u92 92)⟩,⟨Z1778,(R Z5376 u32 32),Z1778,Z1778⟩,⟨(R u49 Z2682 49),Z6176,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3837,Z7269,(R u65 Z233 65)⟩,⟨Z1161,(R Z4949 u12 12),Z1161,Z1161⟩,⟨(R Z1995 u118 118),Z5507,(R Z1995 u118 118),(R Z1995 u118 118)⟩,⟨(R (R Z2889 u88 88) u118 118),Z6444,(R (R Z2889 u88 88) u118 118),(R (R Z2889 u88 88) u118 118)⟩⟩,⟨⟨Z459,(R Z4272 u93 93),(R Z7503 u88 88),Z459⟩,⟨Z1323,(R Z5052 u12 12),Z1323,Z1323⟩,⟨(R u107 Z2230 107),Z5650,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3080,(R Z6783 u92 92),Z3080,Z3080⟩⟩,⟨⟨Z905,Z4668,(R (R Z7639 u88 88) u118 118),Z905⟩,⟨Z1519,(R (R Z5270 u15 15) u32 32),Z1519,Z1519⟩,⟨(R u49 Z2524 49),Z5824,(R u49 Z2524 49),(R u49 Z2524 49)⟩,⟨Z3351,Z6944,Z3351,Z3351⟩⟩⟩,⟨⟨⟨Z87,Z3656,(R Z7167 u118 118),Z87⟩,⟨(R (R Z1089 u81 81) u93 93),(R Z4848 u8 8),(R Z7787 u118 118),(R (R Z1089 u81 81) u93 93)⟩,⟨(R (R Z1858 u40 40) u44 44),Z5416,(R (R Z1858 u40 40) u44 44),(R (R Z1858 u40 40) u44 44)⟩,⟨Z2757,Z6308,Z2757,Z2757⟩⟩,⟨⟨(R Z294 u78 78),Z3882,Z7414,(R Z294 u78 78)⟩,⟨Z1192,(R (R Z4969 u12 12) u32 32),Z1192,Z1192⟩,⟨Z2044,(R Z5536 u93 93),Z2044,Z2044⟩,⟨Z2961,(R Z6486 u88 88),Z2961,Z2961⟩⟩,⟨⟨(R Z510 u78 78),(R Z4384 u32 32),(R Z7533 u40 40),(R Z510 u78 78)⟩,⟨Z1351,(R Z5208 u15 15),Z1351,Z1351⟩,⟨(R u107 Z2278 107),Z5704,(R u107 Z2278 107),(R u107 Z2278 107)⟩,⟨(R u109 Z3139 109),(R Z6833 u40 40),(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨(R Z933 u81 81),(R (R Z4739 u8 8) u12 12),(R Z7658 u88 88),(R Z933 u81 81)⟩,⟨(R (R Z1569 u78 78) u93 93),(R Z5297 u15 15),(R (R Z1569 u78 78) u93 93),(R (R Z1569 u78 78) u93 93)⟩,⟨Z2575,(R Z5906 u88 88),Z2575,Z2575⟩,⟨Z3452,(R Z6965 u40 40),Z3452,Z3452⟩⟩⟩,⟨⟨⟨(R (R Z162 u8 8) u12 12),Z3712,Z7212,(R (R Z162 u8 8) u12 12)⟩,⟨Z1106,(R Z4886 u8 8),Z1106,Z1106⟩,⟨Z1885,Z5442,Z1885,Z1885⟩,⟨Z2818,(R Z6354 u88 88),Z2818,Z2818⟩⟩,⟨⟨Z335,(R Z4048 u8 8),Z7437,Z335⟩,⟨(R (R Z1226 u8 8) u32 32),(R Z4990 u12 12),(R (R Z1226 u8 8) u32 32),(R (R Z1226 u8 8) u32 32)⟩,⟨(R Z2099 u112 112),Z5581,(R Z2099 u112 112),(R Z2099 u112 112)⟩,⟨Z2986,(R (R Z6556 u92 92) u118 118),Z2986,Z2986⟩⟩,⟨⟨Z606,Z4504,(R (R Z7572 u40 40) u88 88),Z606⟩,⟨Z1382,(R Z5229 u15 15),Z1382,Z1382⟩,⟨(R u109 Z2323 109),(R Z5750 u93 93),(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨(R Z3209 u118 118),(R Z6871 u40 40),(R Z3209 u118 118),(R Z3209 u118 118)⟩⟩,⟨⟨Z980,(R (R Z4776 u8 8) u15 15),(R Z7689 u92 92),Z980⟩,⟨Z1617,Z5319,Z1617,Z1617⟩,⟨Z2642,Z6034,Z2642,Z2642⟩,⟨Z3517,(R Z6992 u92 92),Z3517,Z3517⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3569,(R Z7070 u88 88),(R u65 Z24 65)⟩,⟨Z1002,(R Z4805 u8 8),(R Z7727 u118 118),Z1002⟩,⟨Z1743,Z5351,Z1743,Z1743⟩,⟨Z2670,Z6112,Z2670,Z2670⟩⟩,⟨⟨Z192,Z3795,Z7246,Z192⟩,⟨Z1149,(R (R Z4930 u12 12) u15 15),Z1149,Z1149⟩,⟨(R (R Z1965 u40 40) u46 46),(R Z5472 u32 32),(R (R Z1965 u40 40) u46 46),(R (R Z1965 u40 40) u46 46)⟩,⟨(R u64 Z2842 64),Z6420,(R u64 Z2842 64),(R u64 Z2842 64)⟩⟩,⟨⟨(R (R Z404 u80 80) u88 88),(R Z4208 u15 15),Z7465,(R (R Z404 u80 80) u88 88)⟩,⟨Z1311,(R Z5028 u12 12),Z1311,Z1311⟩,⟨Z2203,(R Z5615 u32 32),Z2203,Z2203⟩,⟨(R u107 Z3035 107),(R Z6676 u118 118),(R u107 Z3035 107),(R u107 Z3035 107)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4580 u32 32),(R Z7606 u40 40),(R Z772 u80 80)⟩,⟨(R (R Z1439 u12 12) u32 32),(R Z5254 u15 15),(R (R Z1439 u12 12) u32 32),(R (R Z1439 u12 12) u32 32)⟩,⟨(R u113 Z2507 113),(R Z5773 u32 32),(R u113 Z2507 113),(R u113 Z2507 113)⟩,⟨(R u64 (R u48 Z3278 48) 64),(R Z6913 u118 118),(R u64 (R u48 Z3278 48) 64),(R u64 (R u48 Z3278 48) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3602,(R Z7118 u92 92),(R u1 Z44 1)⟩,⟨(R (R Z1041 u88 88) u92 92),(R Z4830 u8 8),(R (R Z7757 u40 40) u92 92),(R (R Z1041 u88 88) u92 92)⟩,⟨Z1782,(R Z5381 u32 32),Z1782,Z1782⟩,⟨(R u113 Z2719 113),(R Z6188 u88 88),(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z247,Z3848,(R Z7288 u118 118),Z247⟩,⟨Z1166,(R Z4954 u12 12),Z1166,Z1166⟩,⟨(R (R Z2018 u40 40) u47 47),Z5513,(R (R Z2018 u40 40) u47 47),(R (R Z2018 u40 40) u47 47)⟩,⟨(R u49 Z2902 49),(R Z6458 u88 88),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u14 Z478 14),Z4308,(R Z7509 u88 88),(R u14 Z478 14)⟩,⟨Z1327,(R Z5056 u12 12),Z1327,Z1327⟩,⟨(R u107 Z2235 107),(R Z5663 u32 32),(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R (R Z3101 u92 92) u128 128),(R Z6796 u92 92),(R (R Z3101 u92 92) u128 128),(R (R Z3101 u92 92) u128 128)⟩⟩,⟨⟨Z920,Z4688,(R (R Z7644 u88 88) u92 92),Z920⟩,⟨Z1528,(R (R Z5275 u15 15) u32 32),Z1528,Z1528⟩,⟨(R u49 Z2528 49),Z5850,(R u49 Z2528 49),(R u49 Z2528 49)⟩,⟨Z3372,Z6950,Z3372,Z3372⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3674,Z7191,(R u1 Z100 1)⟩,⟨(R (R Z1094 u81 81) u93 93),(R (R Z4856 u8 8) u93 93),Z7801,(R (R Z1094 u81 81) u93 93)⟩,⟨Z1866,(R Z5421 u32 32),Z1866,Z1866⟩,⟨Z2787,Z6318,Z2787,Z2787⟩⟩,⟨⟨(R Z298 u78 78),(R Z3992 u8 8),(R Z7423 u88 88),(R Z298 u78 78)⟩,⟨(R Z1196 u88 88),(R Z4976 u12 12),(R Z1196 u88 88),(R Z1196 u88 88)⟩,⟨Z2076,(R Z5543 u32 32),Z2076,Z2076⟩,⟨Z2970,Z6501,Z2970,Z2970⟩⟩,⟨⟨(R u43 Z532 43),Z4420,Z7537,(R u43 Z532 43)⟩,⟨(R Z1359 u92 92),(R (R Z5212 u15 15) u32 32),(R Z1359 u92 92),(R Z1359 u92 92)⟩,⟨(R u45 Z2311 45),(R (R Z5708 u32 32) u93 93),(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3158,(R (R Z6842 u40 40) u92 92),Z3158,Z3158⟩⟩,⟨⟨Z953,(R (R Z4745 u8 8) u12 12),(R Z7665 u88 88),Z953⟩,⟨Z1585,(R Z5302 u15 15),Z1585,Z1585⟩,⟨(R u49 Z2590 49),Z5976,(R u49 Z2590 49),(R u49 Z2590 49)⟩,⟨Z3488,(R (R Z6972 u88 88) u92 92),Z3488,Z3488⟩⟩⟩,⟨⟨⟨(R (R Z167 u8 8) u12 12),Z3718,(R Z7223 u118 118),(R (R Z167 u8 8) u12 12)⟩,⟨Z1110,(R Z4893 u8 8),Z1110,Z1110⟩,⟨Z1889,Z5451,Z1889,Z1889⟩,⟨Z2822,Z6368,Z2822,Z2822⟩⟩,⟨⟨Z343,(R Z4076 u12 12),Z7441,Z343⟩,⟨Z1260,(R Z5001 u12 12),Z1260,Z1260⟩,⟨(R u45 (R u43 Z2103 43) 45),(R Z5588 u32 32),(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2990,(R Z6588 u118 118),Z2990,Z2990⟩⟩,⟨⟨(R Z615 u92 92),(R Z4520 u93 93),(R Z7578 u92 92),(R Z615 u92 92)⟩,⟨Z1399,(R Z5234 u15 15),Z1399,Z1399⟩,⟨(R u109 Z2327 109),(R Z5754 u32 32),(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨(R u64 Z3220 64),Z6887,(R u64 Z3220 64),(R u64 Z3220 64)⟩⟩,⟨⟨(R Z985 u81 81),(R (R Z4782 u8 8) u15 15),(R Z7694 u92 92),(R Z985 u81 81)⟩,⟨(R Z1621 u93 93),Z5325,(R Z1621 u93 93),(R Z1621 u93 93)⟩,⟨Z2648,Z6048,Z2648,Z2648⟩,⟨Z3524,(R Z6999 u92 92),Z3524,Z3524⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3543,Z7006,(R u1 Z4 1)⟩,⟨Z991,(R (R Z4788 u8 8) u93 93),Z7703,Z991⟩,⟨(R (R (R Z1674 u80 80) u92 92) u128 128),(R Z5330 u32 32),(R (R (R Z1674 u80 80) u92 92) u128 128),(R (R (R Z1674 u80 80) u92 92) u128 128)⟩,⟨Z2654,(R Z6062 u92 92),Z2654,Z2654⟩⟩,⟨⟨Z178,Z3733,(R Z7230 u88 88),Z178⟩,⟨Z1115,(R Z4902 u8 8),Z1115,Z1115⟩,⟨(R u109 Z1918 109),(R Z5458 u93 93),(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2830,Z6384,Z2830,Z2830⟩⟩,⟨⟨Z350,(R Z4096 u12 12),(R Z7448 u92 92),Z350⟩,⟨Z1284,(R (R Z5010 u12 12) u93 93),Z1284,Z1284⟩,⟨(R u109 (R u107 Z2141 107) 109),(R Z5600 u93 93),(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2996,(R Z6614 u118 118),Z2996,Z2996⟩⟩,⟨⟨(R u109 Z657 109),(R Z4548 u93 93),Z7586,(R u109 Z657 109)⟩,⟨(R Z1408 u92 92),(R Z5239 u15 15),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨(R (R Z2381 u78 78) u112 112),(R Z5760 u32 32),(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,⟨Z3255,Z6893,Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3578,(R Z7078 u118 118),(R u65 Z32 65)⟩,⟨Z1007,(R Z4812 u8 8),(R Z7736 u92 92),Z1007⟩,⟨Z1756,(R (R Z5363 u32 32) u93 93),Z1756,Z1756⟩,⟨Z2675,Z6136,Z2675,Z2675⟩⟩,⟨⟨(R u1 Z206 1),Z3811,(R (R Z7253 u92 92) u118 118),(R u1 Z206 1)⟩,⟨Z1154,(R (R Z4936 u12 12) u15 15),Z1154,Z1154⟩,⟨Z1982,Z5495,Z1982,Z1982⟩,⟨(R u64 Z2851 64),(R Z6428 u40 40),(R u64 Z2851 64),(R u64 Z2851 64)⟩⟩,⟨⟨Z429,(R Z4232 u15 15),(R Z7491 u92 92),Z429⟩,⟨Z1316,(R Z5040 u12 12),Z1316,Z1316⟩,⟨(R u43 Z2223 43),Z5639,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨Z3047,Z6704,Z3047,Z3047⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),Z4616,(R Z7628 u118 118),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1471,(R (R Z5262 u15 15) u93 93),Z1471,Z1471⟩,⟨(R u113 Z2513 113),(R Z5783 u32 32),(R u113 Z2513 113),(R u113 Z2513 113)⟩,⟨Z3322,(R Z6934 u88 88),Z3322,Z3322⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3633,(R Z7134 u92 92),(R u65 Z65 65)⟩,⟨Z1064,(R Z4837 u8 8),Z7774,Z1064⟩,⟨(R u107 Z1815 107),Z5405,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨Z2746,Z6294,Z2746,Z2746⟩⟩,⟨⟨Z276,Z3861,Z7403,Z276⟩,⟨Z1185,(R Z4962 u12 12),Z1185,Z1185⟩,⟨Z2028,Z5520,Z2028,Z2028⟩,⟨(R u113 Z2934 113),(R Z6468 u88 88),(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨Z499,Z4348,Z7519,Z499⟩,⟨Z1338,(R (R Z5197 u15 15) u93 93),Z1338,Z1338⟩,⟨(R u107 Z2240 107),(R Z5669 u32 32),(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3108 45),(R Z6812 u40 40),(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z925,Z4724,(R (R Z7650 u88 88) u92 92),Z925⟩,⟨(R Z1541 u32 32),(R Z5286 u15 15),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u113 Z2550 113),Z5860,(R u113 Z2550 113),(R u113 Z2550 113)⟩,⟨Z3386,Z6957,Z3386,Z3386⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3683,(R Z7198 u118 118),(R u65 Z118 65)⟩,⟨Z1099,(R (R Z4861 u8 8) u32 32),(R Z7818 u40 40),Z1099⟩,⟨Z1876,(R Z5432 u93 93),Z1876,Z1876⟩,⟨Z2806,(R Z6334 u118 118),Z2806,Z2806⟩⟩,⟨⟨Z328,(R (R Z4008 u8 8) u93 93),(R Z7429 u88 88),Z328⟩,⟨Z1205,(R (R Z4981 u12 12) u32 32),Z1205,Z1205⟩,⟨Z2085,(R Z5549 u32 32),Z2085,Z2085⟩,⟨Z2976,Z6526,Z2976,Z2976⟩⟩,⟨⟨(R u107 Z551 107),Z4460,(R Z7554 u40 40),(R u107 Z551 107)⟩,⟨Z1364,(R Z5219 u15 15),Z1364,Z1364⟩,⟨(R u109 Z2316 109),(R (R Z5714 u32 32) u93 93),(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨(R Z3183 u46 46),(R Z6852 u118 118),(R Z3183 u46 46),(R Z3183 u46 46)⟩⟩,⟨⟨Z960,(R (R Z4768 u8 8) u15 15),(R (R Z7678 u88 88) u118 118),Z960⟩,⟨Z1604,(R Z5311 u15 15),Z1604,Z1604⟩,⟨(R u113 Z2605 113),Z6000,(R u113 Z2605 113),(R u113 Z2605 113)⟩,⟨Z3496,(R (R Z6978 u88 88) u118 118),Z3496,Z3496⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z9 1),Z3548,(R Z7031 u118 118),(R u1 Z9 1)⟩,⟨Z995,(R Z4798 u8 8),Z7710,Z995⟩,⟨Z1678,Z5337,Z1678,Z1678⟩,⟨Z2663,Z6072,Z2663,Z2663⟩⟩,⟨⟨Z184,Z3741,(R Z7235 u88 88),Z184⟩,⟨Z1129,(R (R Z4923 u12 12) u15 15),Z1129,Z1129⟩,⟨(R u109 Z1931 109),(R Z5464 u32 32),(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨Z2835,(R Z6402 u88 88),Z2835,Z2835⟩⟩,⟨⟨Z383,(R Z4116 u12 12),Z7453,Z383⟩,⟨(R Z1304 u81 81),(R (R Z5014 u12 12) u32 32),(R Z1304 u81 81),(R Z1304 u81 81)⟩,⟨(R (R Z2177 u44 44) u46 46),(R Z5607 u93 93),(R (R Z2177 u44 44) u46 46),(R (R Z2177 u44 44) u46 46)⟩,⟨(R u43 Z3009 43),Z6636,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 (R u14 Z682 14) 16),(R Z4564 u32 32),(R Z7594 u92 92),(R u16 (R u14 Z682 14) 16)⟩,⟨Z1415,(R Z5244 u15 15),Z1415,Z1415⟩,⟨(R u49 Z2490 49),(R Z5765 u32 32),(R u49 Z2490 49),(R u49 Z2490 49)⟩,⟨(R Z3262 u128 128),Z6903,(R Z3262 u128 128),(R Z3262 u128 128)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3589,Z7092,(R u1 Z37 1)⟩,⟨Z1019,(R Z4822 u8 8),(R (R Z7744 u92 92) u118 118),Z1019⟩,⟨Z1772,(R Z5373 u32 32),Z1772,Z1772⟩,⟨Z2679,Z6152,Z2679,Z2679⟩⟩,⟨⟨(R u65 Z227 65),Z3823,(R Z7261 u118 118),(R u65 Z227 65)⟩,⟨Z1158,(R Z4944 u12 12),Z1158,Z1158⟩,⟨(R Z1992 u118 118),Z5504,(R Z1992 u118 118),(R Z1992 u118 118)⟩,⟨Z2872,Z6438,Z2872,Z2872⟩⟩,⟨⟨(R u65 Z446 65),(R Z4252 u15 15),Z7498,(R u65 Z446 65)⟩,⟨Z1320,(R Z5045 u12 12),Z1320,Z1320⟩,⟨(R u107 Z2227 107),Z5647,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨Z3067,(R Z6742 u40 40),Z3067,Z3067⟩⟩,⟨⟨Z883,Z4640,(R Z7635 u88 88),Z883⟩,⟨Z1489,(R (R Z5267 u15 15) u93 93),Z1489,Z1489⟩,⟨(R u113 (R Z2521 u81 81) 113),(R Z5787 u32 32),(R u113 (R Z2521 u81 81) 113),(R u113 (R Z2521 u81 81) 113)⟩,⟨Z3328,Z6938,Z3328,Z3328⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3652,Z7140,(R u65 Z69 65)⟩,⟨Z1072,(R Z4845 u8 8),Z7779,Z1072⟩,⟨Z1833,Z5413,Z1833,Z1833⟩,⟨Z2754,(R Z6302 u88 88),Z2754,Z2754⟩⟩,⟨⟨Z286,Z3875,(R Z7411 u88 88),Z286⟩,⟨Z1189,(R Z4966 u12 12),Z1189,Z1189⟩,⟨Z2038,Z5529,Z2038,Z2038⟩,⟨Z2950,(R Z6476 u88 88),Z2950,Z2950⟩⟩,⟨⟨(R Z506 u78 78),Z4368,(R Z7526 u92 92),(R Z506 u78 78)⟩,⟨Z1342,(R Z5205 u15 15),Z1342,Z1342⟩,⟨(R u107 Z2272 107),Z5696,(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R u45 Z3125 45),(R Z6824 u88 88),(R u45 Z3125 45),(R u45 Z3125 45)⟩⟩,⟨⟨(R Z930 u81 81),(R (R Z4736 u8 8) u12 12),(R Z7655 u88 88),(R Z930 u81 81)⟩,⟨Z1563,(R Z5294 u15 15),Z1563,Z1563⟩,⟨(R u113 Z2557 113),Z5870,(R u113 Z2557 113),(R u113 Z2557 113)⟩,⟨Z3413,Z6962,Z3413,Z3413⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3707,(R Z7205 u92 92),(R u65 Z130 65)⟩,⟨Z1103,(R (R Z4866 u8 8) u32 32),(R Z7843 u118 118),Z1103⟩,⟨Z1882,Z5437,Z1882,Z1882⟩,⟨Z2815,Z6344,Z2815,Z2815⟩⟩,⟨⟨Z332,(R Z4028 u8 8),(R Z7434 u92 92),Z332⟩,⟨(R Z1223 u32 32),(R Z4987 u12 12),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2094,Z5573,Z2094,Z2094⟩,⟨Z2983,(R Z6540 u92 92),Z2983,Z2983⟩⟩,⟨⟨(R u107 Z558 107),Z4484,(R Z7569 u88 88),(R u107 Z558 107)⟩,⟨Z1371,(R Z5223 u15 15),Z1371,Z1371⟩,⟨(R u109 Z2320 109),(R Z5740 u93 93),(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨(R (R Z3206 u118 118) u128 128),(R Z6863 u40 40),(R (R Z3206 u118 118) u128 128),(R (R Z3206 u118 118) u128 128)⟩⟩,⟨⟨Z970,(R (R Z4772 u8 8) u15 15),(R (R Z7683 u88 88) u118 118),Z970⟩,⟨Z1608,(R Z5316 u93 93),Z1608,Z1608⟩,⟨(R u113 Z2617 113),(R Z6016 u118 118),(R u113 Z2617 113),(R u113 Z2617 113)⟩,⟨Z3503,(R Z6988 u118 118),Z3503,Z3503⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3563,Z7042,(R u65 Z20 65)⟩,⟨Z999,(R (R Z4802 u8 8) u93 93),(R Z7721 u40 40),Z999⟩,⟨(R u113 (R u65 Z1723 65) 113),Z5343,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2667,Z6092,Z2667,Z2667⟩⟩,⟨⟨Z189,Z3773,Z7240,Z189⟩,⟨(R (R Z1145 u88 88) u118 118),(R (R (R Z4927 u12 12) u15 15) u32 32),(R (R Z1145 u88 88) u118 118),(R (R Z1145 u88 88) u118 118)⟩,⟨Z1953,(R Z5469 u32 32),Z1953,Z1953⟩,⟨Z2839,(R Z6412 u92 92),Z2839,Z2839⟩⟩,⟨⟨(R Z401 u80 80),(R Z4200 u15 15),Z7458,(R Z401 u80 80)⟩,⟨Z1308,(R (R Z5019 u12 12) u32 32),Z1308,Z1308⟩,⟨Z2200,(R Z5611 u32 32),Z2200,Z2200⟩,⟨(R u107 Z3028 107),(R Z6656 u40 40),(R u107 Z3028 107),(R u107 Z3028 107)⟩⟩,⟨⟨(R (R u14 Z696 14) u46 46),(R Z4576 u32 32),Z7600,(R (R u14 Z696 14) u46 46)⟩,⟨(R (R Z1434 u12 12) u32 32),(R (R Z5248 u15 15) u32 32),(R (R Z1434 u12 12) u32 32),(R (R Z1434 u12 12) u32 32)⟩,⟨(R u49 Z2497 49),(R Z5770 u32 32),(R u49 Z2497 49),(R u49 Z2497 49)⟩,⟨(R u64 (R u48 Z3270 48) 64),(R Z6907 u92 92),(R u64 (R u48 Z3270 48) 64),(R u64 (R u48 Z3270 48) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3595,(R Z7109 u88 88),(R u1 Z41 1)⟩,⟨(R (R Z1037 u88 88) u92 92),(R Z4826 u8 8),(R (R Z7754 u40 40) u92 92),(R (R Z1037 u88 88) u92 92)⟩,⟨Z1779,(R Z5378 u32 32),Z1779,Z1779⟩,⟨(R u49 Z2688 49),Z6182,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3842,(R Z7283 u118 118),(R u65 Z237 65)⟩,⟨Z1162,(R Z4950 u12 12),Z1162,Z1162⟩,⟨Z1996,Z5508,Z1996,Z1996⟩,⟨(R (R (R Z2890 u88 88) u118 118) u128 128),(R Z6452 u88 88),(R (R (R Z2890 u88 88) u118 118) u128 128),(R (R (R Z2890 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u14 Z465 14),(R Z4276 u32 32),(R (R Z7506 u40 40) u88 88),(R u14 Z465 14)⟩,⟨Z1324,(R Z5053 u12 12),Z1324,Z1324⟩,⟨(R u107 Z2232 107),Z5651,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3092,Z6784,Z3092,Z3092⟩⟩,⟨⟨Z906,Z4672,(R Z7640 u88 88),Z906⟩,⟨Z1524,(R (R Z5271 u15 15) u32 32),Z1524,Z1524⟩,⟨(R u49 Z2525 49),Z5826,(R u49 Z2525 49),(R u49 Z2525 49)⟩,⟨Z3353,(R Z6947 u88 88),Z3353,Z3353⟩⟩⟩,⟨⟨⟨Z88,Z3660,Z7188,Z88⟩,⟨(R (R Z1090 u81 81) u93 93),(R (R (R Z4849 u8 8) u32 32) u93 93),Z7788,(R (R Z1090 u81 81) u93 93)⟩,⟨(R (R Z1859 u40 40) u44 44),Z5417,(R (R Z1859 u40 40) u44 44),(R (R Z1859 u40 40) u44 44)⟩,⟨Z2758,(R Z6310 u92 92),Z2758,Z2758⟩⟩,⟨⟨(R Z295 u78 78),Z3884,Z7415,(R Z295 u78 78)⟩,⟨Z1193,(R Z4971 u12 12),Z1193,Z1193⟩,⟨Z2046,(R Z5539 u93 93),Z2046,Z2046⟩,⟨Z2962,(R Z6488 u88 88),Z2962,Z2962⟩⟩,⟨⟨(R Z511 u78 78),Z4400,Z7534,(R Z511 u78 78)⟩,⟨Z1352,(R Z5209 u15 15),Z1352,Z1352⟩,⟨(R Z2294 u112 112),Z5705,(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨(R u109 Z3143 109),Z6837,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R Z934 u81 81),(R (R (R Z4740 u8 8) u12 12) u93 93),(R Z7662 u88 88),(R Z934 u81 81)⟩,⟨(R (R Z1570 u78 78) u93 93),(R Z5299 u15 15),(R (R Z1570 u78 78) u93 93),(R (R Z1570 u78 78) u93 93)⟩,⟨(R u49 Z2576 49),Z5956,(R u49 Z2576 49),(R u49 Z2576 49)⟩,⟨Z3454,(R Z6967 u118 118),Z3454,Z3454⟩⟩⟩,⟨⟨⟨(R Z164 u8 8),Z3713,(R Z7215 u88 88),(R Z164 u8 8)⟩,⟨Z1107,(R Z4890 u8 8),Z1107,Z1107⟩,⟨Z1886,(R Z5444 u32 32),Z1886,Z1886⟩,⟨Z2819,(R Z6356 u88 88),Z2819,Z2819⟩⟩,⟨⟨Z336,(R (R Z4056 u12 12) u15 15),(R Z7438 u40 40),Z336⟩,⟨(R (R Z1227 u8 8) u32 32),(R (R Z4992 u12 12) u32 32),(R (R Z1227 u8 8) u32 32),(R (R Z1227 u8 8) u32 32)⟩,⟨(R Z2100 u112 112),Z5584,(R Z2100 u112 112),(R Z2100 u112 112)⟩,⟨Z2987,(R Z6560 u92 92),Z2987,Z2987⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),Z4508,(R (R Z7574 u88 88) u118 118),(R (R Z612 u80 80) u92 92)⟩,⟨Z1383,(R Z5231 u15 15),Z1383,Z1383⟩,⟨(R u109 Z2324 109),(R Z5751 u93 93),(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨(R (R Z3210 u118 118) u128 128),(R Z6872 u40 40),(R (R Z3210 u118 118) u128 128),(R (R Z3210 u118 118) u128 128)⟩⟩,⟨⟨Z981,(R (R Z4778 u8 8) u15 15),(R Z7690 u92 92),Z981⟩,⟨Z1618,Z5321,Z1618,Z1618⟩,⟨Z2645,Z6036,Z2645,Z2645⟩,⟨Z3519,(R (R Z6995 u40 40) u92 92),Z3519,Z3519⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3570,Z7071,(R u65 Z25 65)⟩,⟨Z1003,(R Z4807 u8 8),(R Z7728 u118 118),Z1003⟩,⟨Z1745,(R Z5353 u32 32),Z1745,Z1745⟩,⟨Z2671,Z6118,Z2671,Z2671⟩⟩,⟨⟨Z193,Z3797,(R Z7248 u92 92),Z193⟩,⟨Z1150,(R (R Z4931 u12 12) u15 15),Z1150,Z1150⟩,⟨(R (R Z1967 u40 40) u46 46),Z5478,(R (R Z1967 u40 40) u46 46),(R (R Z1967 u40 40) u46 46)⟩,⟨Z2844,Z6422,Z2844,Z2844⟩⟩,⟨⟨(R (R Z405 u80 80) u88 88),(R (R Z4212 u15 15) u93 93),Z7466,(R (R Z405 u80 80) u88 88)⟩,⟨Z1312,(R Z5032 u12 12),Z1312,Z1312⟩,⟨Z2204,(R Z5616 u32 32),Z2204,Z2204⟩,⟨(R u107 Z3037 107),Z6680,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z773 u80 80),(R Z4584 u32 32),Z7610,(R Z773 u80 80)⟩,⟨Z1467,(R Z5255 u15 15),Z1467,Z1467⟩,⟨(R u113 Z2508 113),(R Z5775 u32 32),(R u113 Z2508 113),(R u113 Z2508 113)⟩,⟨(R u64 (R u48 Z3281 48) 64),Z6914,(R u64 (R u48 Z3281 48) 64),(R u64 (R u48 Z3281 48) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3610,Z7119,(R u1 Z45 1)⟩,⟨Z1042,(R Z4832 u8 8),(R (R Z7759 u92 92) u118 118),Z1042⟩,⟨(R u43 Z1789 43),Z5388,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2720 113),(R Z6196 u92 92),(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u14 Z256 14),Z3854,(R Z7399 u88 88),(R u14 Z256 14)⟩,⟨Z1167,(R (R Z4955 u12 12) u93 93),Z1167,Z1167⟩,⟨(R (R Z2020 u40 40) u47 47),Z5515,(R (R Z2020 u40 40) u47 47),(R (R Z2020 u40 40) u47 47)⟩,⟨Z2916,(R Z6460 u88 88),Z2916,Z2916⟩⟩,⟨⟨(R Z483 u12 12),Z4312,(R Z7512 u92 92),(R Z483 u12 12)⟩,⟨Z1328,(R Z5193 u15 15),Z1328,Z1328⟩,⟨(R u107 Z2236 107),(R Z5664 u32 32),(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3102 u92 92),Z6797,(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨Z921,Z4692,(R (R (R Z7646 u40 40) u88 88) u92 92),Z921⟩,⟨(R u14 Z1529 14),(R (R Z5276 u15 15) u32 32),(R u14 Z1529 14),(R u14 Z1529 14)⟩,⟨(R u49 Z2529 49),Z5851,(R u49 Z2529 49),(R u49 Z2529 49)⟩,⟨Z3373,Z6951,Z3373,Z3373⟩⟩⟩,⟨⟨⟨Z113,Z3675,(R Z7192 u92 92),Z113⟩,⟨Z1095,(R (R Z4857 u8 8) u93 93),(R Z7808 u118 118),Z1095⟩,⟨Z1869,Z5427,Z1869,Z1869⟩,⟨Z2795,Z6320,Z2795,Z2795⟩⟩,⟨⟨(R Z299 u78 78),(R Z3996 u8 8),(R (R Z7424 u88 88) u92 92),(R Z299 u78 78)⟩,⟨(R Z1197 u88 88),(R Z4977 u12 12),(R Z1197 u88 88),(R Z1197 u88 88)⟩,⟨Z2078,(R Z5544 u32 32),Z2078,Z2078⟩,⟨Z2971,Z6502,Z2971,Z2971⟩⟩,⟨⟨(R u107 Z542 107),(R Z4428 u93 93),(R Z7540 u40 40),(R u107 Z542 107)⟩,⟨Z1360,(R Z5214 u15 15),Z1360,Z1360⟩,⟨(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R Z5709 u32 32) u93 93),(R (R (R u45 Z2312 45) u46 46) u47 47),(R (R (R u45 Z2312 45) u46 46) u47 47)⟩,⟨(R u64 Z3169 64),(R Z6843 u92 92),(R u64 Z3169 64),(R u64 Z3169 64)⟩⟩,⟨⟨Z954,(R (R Z4747 u8 8) u12 12),(R (R Z7669 u88 88) u118 118),Z954⟩,⟨Z1587,(R Z5307 u15 15),Z1587,Z1587⟩,⟨(R u49 Z2591 49),Z5978,(R u49 Z2591 49),(R u49 Z2591 49)⟩,⟨Z3489,(R Z6973 u88 88),Z3489,Z3489⟩⟩⟩,⟨⟨⟨Z172,Z3719,Z7225,Z172⟩,⟨Z1111,(R Z4898 u8 8),Z1111,Z1111⟩,⟨Z1890,Z5453,Z1890,Z1890⟩,⟨Z2823,Z6372,Z2823,Z2823⟩⟩,⟨⟨Z346,(R (R Z4080 u12 12) u93 93),Z7442,Z346⟩,⟨Z1266,(R (R (R Z5002 u12 12) u32 32) u93 93),Z1266,Z1266⟩,⟨(R u45 (R u43 Z2115 43) 45),Z5595,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2991,Z6596,Z2991,Z2991⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R Z4524 u93 93),Z7579,(R (R Z616 u80 80) u92 92)⟩,⟨Z1401,(R Z5235 u15 15),Z1401,Z1401⟩,⟨(R u109 Z2328 109),(R Z5755 u32 32),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3229,(R Z6889 u88 88),Z3229,Z3229⟩⟩,⟨⟨(R Z986 u81 81),(R (R Z4783 u8 8) u15 15),(R Z7695 u92 92),(R Z986 u81 81)⟩,⟨(R Z1622 u93 93),Z5326,(R Z1622 u93 93),(R Z1622 u93 93)⟩,⟨Z2650,Z6050,Z2650,Z2650⟩,⟨Z3525,Z7002,Z3525,Z3525⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3545,Z7009,(R u1 Z5 1)⟩,⟨Z992,(R (R Z4789 u8 8) u32 32),Z7705,Z992⟩,⟨(R (R (R Z1675 u80 80) u88 88) u128 128),Z5331,(R (R (R Z1675 u80 80) u88 88) u128 128),(R (R (R Z1675 u80 80) u88 88) u128 128)⟩,⟨Z2659,(R Z6064 u92 92),Z2659,Z2659⟩⟩,⟨⟨Z179,Z3735,(R Z7231 u88 88),Z179⟩,⟨Z1119,(R Z4903 u8 8),Z1119,Z1119⟩,⟨(R u109 Z1924 109),(R Z5460 u93 93),(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2831,(R Z6388 u118 118),Z2831,Z2831⟩⟩,⟨⟨Z351,(R Z4100 u12 12),(R (R Z7449 u92 92) u118 118),Z351⟩,⟨Z1290,(R (R Z5011 u12 12) u93 93),Z1290,Z1290⟩,⟨Z2155,(R Z5604 u93 93),Z2155,Z2155⟩,⟨Z2997,(R Z6616 u118 118),Z2997,Z2997⟩⟩,⟨⟨(R u109 Z659 109),(R Z4552 u93 93),(R Z7588 u92 92),(R u109 Z659 109)⟩,⟨(R Z1409 u92 92),(R Z5240 u15 15),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨(R u109 (R u107 Z2419 107) 109),(R Z5761 u32 32),(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨(R Z3258 u128 128),Z6896,(R Z3258 u128 128),(R Z3258 u128 128)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u81 81),Z3581,(R Z7083 u88 88),(R (R u65 Z34 65) u81 81)⟩,⟨Z1008,(R Z4813 u8 8),(R (R Z7737 u92 92) u118 118),Z1008⟩,⟨Z1768,(R Z5369 u93 93),Z1768,Z1768⟩,⟨Z2676,Z6140,Z2676,Z2676⟩⟩,⟨⟨(R u65 Z221 65),Z3813,(R Z7255 u92 92),(R u65 Z221 65)⟩,⟨Z1155,(R Z4937 u12 12),Z1155,Z1155⟩,⟨Z1984,Z5496,Z1984,Z1984⟩,⟨Z2853,Z6430,Z2853,Z2853⟩⟩,⟨⟨(R u65 Z434 65),(R Z4240 u15 15),Z7492,(R u65 Z434 65)⟩,⟨Z1317,(R Z5041 u12 12),Z1317,Z1317⟩,⟨(R u43 Z2224 43),Z5640,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨Z3052,Z6722,Z3052,Z3052⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4620,Z7630,(R u49 (R u1 Z846 1) 49)⟩,⟨Z1477,(R (R Z5264 u15 15) u93 93),Z1477,Z1477⟩,⟨(R u113 Z2515 113),(R Z5784 u32 32),(R u113 Z2515 113),(R u113 Z2515 113)⟩,⟨Z3324,Z6935,Z3324,Z3324⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3635,Z7137,(R u65 Z66 65)⟩,⟨Z1065,(R (R Z4838 u8 8) u93 93),(R Z7776 u40 40),Z1065⟩,⟨(R u107 Z1819 107),Z5406,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2748,Z6296,Z2748,Z2748⟩⟩,⟨⟨Z277,Z3866,(R Z7405 u40 40),Z277⟩,⟨Z1186,(R Z4963 u12 12),Z1186,Z1186⟩,⟨Z2029,(R Z5521 u93 93),Z2029,Z2029⟩,⟨(R u113 Z2937 113),(R (R Z6470 u40 40) u88 88),(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z500,Z4356,(R Z7522 u92 92),Z500⟩,⟨Z1339,(R (R Z5198 u15 15) u32 32),Z1339,Z1339⟩,⟨(R u107 Z2241 107),(R Z5670 u32 32),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3115 45),(R (R Z6819 u88 88) u92 92),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨Z926,Z4728,(R Z7652 u88 88),Z926⟩,⟨Z1556,(R Z5288 u15 15),Z1556,Z1556⟩,⟨(R u113 Z2551 113),Z5861,(R u113 Z2551 113),(R u113 Z2551 113)⟩,⟨Z3388,(R Z6959 u88 88),Z3388,Z3388⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3684,Z7199,(R u65 Z126 65)⟩,⟨Z1100,(R (R Z4862 u8 8) u32 32),(R (R Z7833 u40 40) u118 118),Z1100⟩,⟨Z1877,(R Z5433 u32 32),Z1877,Z1877⟩,⟨Z2807,(R Z6336 u118 118),Z2807,Z2807⟩⟩,⟨⟨Z329,(R (R Z4009 u8 8) u32 32),(R (R Z7430 u88 88) u118 118),Z329⟩,⟨Z1208,(R Z4982 u12 12),Z1208,Z1208⟩,⟨Z2087,(R Z5550 u32 32),Z2087,Z2087⟩,⟨Z2978,(R Z6534 u92 92),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z554 107),Z4468,(R Z7561 u118 118),(R u107 Z554 107)⟩,⟨Z1365,(R Z5220 u15 15),Z1365,Z1365⟩,⟨(R u109 Z2317 109),(R (R Z5715 u32 32) u93 93),(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3191,Z6853,Z3191,Z3191⟩⟩,⟨⟨Z962,(R (R Z4769 u8 8) u15 15),(R Z7679 u88 88),Z962⟩,⟨Z1605,(R Z5312 u15 15),Z1605,Z1605⟩,⟨(R u113 Z2613 113),(R Z6006 u40 40),(R u113 Z2613 113),(R u113 Z2613 113)⟩,⟨Z3498,(R Z6979 u88 88),Z3498,Z3498⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z14 1),Z3551,(R Z7032 u118 118),(R u1 Z14 1)⟩,⟨Z996,(R Z4799 u8 8),(R Z7712 u40 40),Z996⟩,⟨(R u49 (R u1 Z1688 1) 49),Z5339,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨Z2664,Z6076,Z2664,Z2664⟩⟩,⟨⟨Z185,Z3756,(R Z7236 u88 88),Z185⟩,⟨Z1138,(R (R Z4924 u12 12) u15 15),Z1138,Z1138⟩,⟨Z1939,(R Z5465 u32 32),Z1939,Z1939⟩,⟨Z2836,(R Z6404 u88 88),Z2836,Z2836⟩⟩,⟨⟨Z386,(R Z4120 u12 12),Z7454,Z386⟩,⟨(R (R Z1305 u81 81) u93 93),(R (R Z5015 u12 12) u32 32),(R (R Z1305 u81 81) u93 93),(R (R Z1305 u81 81) u93 93)⟩,⟨(R (R Z2178 u44 44) u46 46),(R Z5608 u32 32),(R (R Z2178 u44 44) u46 46),(R (R Z2178 u44 44) u46 46)⟩,⟨(R u43 Z3015 43),(R Z6640 u118 118),(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨(R u16 (R u14 Z683 14) 16),(R Z4565 u32 32),(R Z7595 u92 92),(R u16 (R u14 Z683 14) 16)⟩,⟨Z1417,(R Z5245 u15 15),Z1417,Z1417⟩,⟨(R u49 Z2491 49),(R Z5766 u32 32),(R u49 Z2491 49),(R u49 Z2491 49)⟩,⟨Z3263,Z6904,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3591,Z7098,(R u1 Z38 1)⟩,⟨Z1025,(R Z4823 u8 8),(R Z7745 u92 92),Z1025⟩,⟨Z1774,(R Z5374 u32 32),Z1774,Z1774⟩,⟨Z2680,(R Z6156 u118 118),Z2680,Z2680⟩⟩,⟨⟨(R u65 Z231 65),Z3825,Z7263,(R u65 Z231 65)⟩,⟨Z1159,(R Z4946 u12 12),Z1159,Z1159⟩,⟨(R Z1993 u118 118),Z5505,(R Z1993 u118 118),(R Z1993 u118 118)⟩,⟨(R (R Z2887 u118 118) u128 128),Z6440,(R (R Z2887 u118 118) u128 128),(R (R Z2887 u118 118) u128 128)⟩⟩,⟨⟨(R u65 Z449 65),Z4256,(R Z7501 u88 88),(R u65 Z449 65)⟩,⟨Z1321,(R Z5046 u12 12),Z1321,Z1321⟩,⟨(R u107 Z2228 107),Z5648,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u64 Z3070 64),(R Z6758 u40 40),(R u64 Z3070 64),(R u64 Z3070 64)⟩⟩,⟨⟨Z894,Z4644,(R (R Z7637 u40 40) u88 88),Z894⟩,⟨Z1490,(R (R Z5268 u15 15) u32 32),Z1490,Z1490⟩,⟨Z2522,(R Z5788 u32 32),Z2522,Z2522⟩,⟨Z3337,(R Z6942 u118 118),Z3337,Z3337⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3653,(R Z7141 u118 118),(R u65 Z70 65)⟩,⟨Z1078,(R Z4846 u8 8),(R (R Z7783 u40 40) u118 118),Z1078⟩,⟨Z1837,Z5414,Z1837,Z1837⟩,⟨Z2755,(R Z6304 u88 88),Z2755,Z2755⟩⟩,⟨⟨Z289,Z3880,Z7412,Z289⟩,⟨Z1190,(R Z4967 u12 12),Z1190,Z1190⟩,⟨Z2041,Z5531,Z2041,Z2041⟩,⟨Z2958,(R (R Z6480 u88 88) u118 118),Z2958,Z2958⟩⟩,⟨⟨(R Z508 u78 78),Z4372,(R Z7529 u92 92),(R Z508 u78 78)⟩,⟨Z1343,(R Z5206 u15 15),Z1343,Z1343⟩,⟨(R u107 Z2276 107),Z5697,(R u107 Z2276 107),(R u107 Z2276 107)⟩,⟨(R u109 Z3134 109),Z6830,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z931 u81 81),(R (R Z4737 u8 8) u12 12),(R (R Z7656 u88 88) u118 118),(R Z931 u81 81)⟩,⟨(R (R Z1566 u78 78) u93 93),(R Z5295 u15 15),(R (R Z1566 u78 78) u93 93),(R (R Z1566 u78 78) u93 93)⟩,⟨(R u113 Z2558 113),Z5871,(R u113 Z2558 113),(R u113 Z2558 113)⟩,⟨Z3417,Z6963,Z3417,Z3417⟩⟩⟩,⟨⟨⟨Z139,Z3708,Z7206,Z139⟩,⟨Z1104,(R (R Z4867 u8 8) u32 32),Z1104,Z1104⟩,⟨Z1883,Z5439,Z1883,Z1883⟩,⟨Z2816,Z6350,Z2816,Z2816⟩⟩,⟨⟨Z333,(R Z4040 u8 8),Z7435,Z333⟩,⟨(R Z1224 u8 8),(R Z4988 u12 12),(R Z1224 u8 8),(R Z1224 u8 8)⟩,⟨(R Z2096 u112 112),Z5574,(R Z2096 u112 112),(R Z2096 u112 112)⟩,⟨Z2984,(R Z6552 u92 92),Z2984,Z2984⟩⟩,⟨⟨Z559,Z4492,(R Z7570 u88 88),Z559⟩,⟨Z1375,(R (R Z5224 u15 15) u93 93),Z1375,Z1375⟩,⟨(R u109 Z2321 109),(R Z5741 u93 93),(R u109 Z2321 109),(R u109 Z2321 109)⟩,⟨(R Z3207 u128 128),(R Z6869 u40 40),(R Z3207 u128 128),(R Z3207 u128 128)⟩⟩,⟨⟨Z971,(R (R (R Z4773 u8 8) u15 15) u93 93),(R Z7685 u88 88),Z971⟩,⟨Z1615,(R Z5317 u32 32),Z1615,Z1615⟩,⟨Z2626,Z6020,Z2626,Z2626⟩,⟨Z3505,Z6989,Z3505,Z3505⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3564,(R Z7043 u92 92),(R u65 Z21 65)⟩,⟨Z1000,(R (R Z4803 u8 8) u32 32),(R Z7723 u118 118),Z1000⟩,⟨Z1731,Z5348,Z1731,Z1731⟩,⟨Z2668,Z6094,Z2668,Z2668⟩⟩,⟨⟨Z190,Z3793,(R Z7242 u40 40),Z190⟩,⟨(R (R Z1147 u88 88) u118 118),(R (R Z4928 u12 12) u15 15),(R (R Z1147 u88 88) u118 118),(R (R Z1147 u88 88) u118 118)⟩,⟨Z1962,(R Z5470 u32 32),Z1962,Z1962⟩,⟨Z2840,Z6414,Z2840,Z2840⟩⟩,⟨⟨(R Z402 u88 88),(R Z4204 u15 15),Z7459,(R Z402 u88 88)⟩,⟨Z1309,(R (R Z5020 u12 12) u32 32),Z1309,Z1309⟩,⟨Z2201,(R Z5613 u32 32),Z2201,Z2201⟩,⟨(R u107 Z3031 107),(R (R Z6660 u40 40) u118 118),(R u107 Z3031 107),(R u107 Z3031 107)⟩⟩,⟨⟨Z764,(R Z4577 u32 32),(R Z7601 u118 118),Z764⟩,⟨(R Z1435 u32 32),(R Z5251 u15 15),(R Z1435 u32 32),(R Z1435 u32 32)⟩,⟨(R u49 Z2505 49),(R Z5771 u32 32),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨(R u64 (R u48 Z3272 48) 64),Z6908,(R u64 (R u48 Z3272 48) 64),(R u64 (R u48 Z3272 48) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3596,(R (R Z7114 u88 88) u118 118),(R u1 Z42 1)⟩,⟨(R Z1038 u88 88),(R (R Z4827 u8 8) u93 93),(R (R (R Z7755 u40 40) u92 92) u118 118),(R Z1038 u88 88)⟩,⟨Z1780,(R Z5379 u32 32),Z1780,Z1780⟩,⟨(R u49 Z2694 49),Z6184,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3845,Z7284,(R u65 Z239 65)⟩,⟨Z1163,(R Z4951 u12 12),Z1163,Z1163⟩,⟨Z2012,(R Z5510 u93 93),Z2012,Z2012⟩,⟨(R (R Z2891 u88 88) u128 128),(R (R Z6454 u88 88) u92 92),(R (R Z2891 u88 88) u128 128),(R (R Z2891 u88 88) u128 128)⟩⟩,⟨⟨(R u14 Z476 14),Z4300,(R Z7507 u88 88),(R u14 Z476 14)⟩,⟨Z1325,(R Z5054 u12 12),Z1325,Z1325⟩,⟨(R u107 Z2233 107),Z5652,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3099 u128 128),Z6785,(R Z3099 u128 128),(R Z3099 u128 128)⟩⟩,⟨⟨Z907,Z4680,(R Z7641 u88 88),Z907⟩,⟨(R u14 Z1525 14),(R (R Z5273 u15 15) u32 32),(R u14 Z1525 14),(R u14 Z1525 14)⟩,⟨(R u49 Z2526 49),Z5827,(R u49 Z2526 49),(R u49 Z2526 49)⟩,⟨Z3357,Z6948,Z3357,Z3357⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3671,Z7189,(R u1 Z89 1)⟩,⟨(R Z1091 u81 81),(R (R Z4853 u8 8) u93 93),Z7789,(R Z1091 u81 81)⟩,⟨(R (R Z1862 u40 40) u44 44),Z5418,(R (R Z1862 u40 40) u44 44),(R (R Z1862 u40 40) u44 44)⟩,⟨Z2759,(R Z6312 u92 92),Z2759,Z2759⟩⟩,⟨⟨Z296,Z3885,(R Z7419 u118 118),Z296⟩,⟨Z1194,(R Z4973 u12 12),Z1194,Z1194⟩,⟨Z2047,(R Z5541 u93 93),Z2047,Z2047⟩,⟨Z2965,(R Z6496 u92 92),Z2965,Z2965⟩⟩,⟨⟨Z512,Z4408,(R Z7535 u118 118),Z512⟩,⟨Z1353,(R Z5210 u15 15),Z1353,Z1353⟩,⟨(R u45 Z2307 45),Z5706,(R u45 Z2307 45),(R u45 Z2307 45)⟩,⟨(R u109 Z3145 109),(R Z6839 u92 92),(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨Z936,(R (R (R Z4741 u8 8) u12 12) u32 32),(R (R Z7663 u88 88) u118 118),Z936⟩,⟨Z1572,(R Z5300 u15 15),Z1572,Z1572⟩,⟨(R u49 Z2579 49),Z5960,(R u49 Z2579 49),(R u49 Z2579 49)⟩,⟨Z3456,Z6969,Z3456,Z3456⟩⟩⟩,⟨⟨⟨(R Z165 u12 12),Z3715,Z7216,(R Z165 u12 12)⟩,⟨Z1108,(R Z4891 u8 8),Z1108,Z1108⟩,⟨Z1887,Z5448,Z1887,Z1887⟩,⟨Z2820,(R Z6364 u92 92),Z2820,Z2820⟩⟩,⟨⟨Z340,(R Z4064 u12 12),Z7439,Z340⟩,⟨Z1254,(R Z4998 u12 12),Z1254,Z1254⟩,⟨(R Z2101 u112 112),Z5585,(R Z2101 u112 112),(R Z2101 u112 112)⟩,⟨Z2988,(R Z6564 u92 92),Z2988,Z2988⟩⟩,⟨⟨(R Z613 u80 80),Z4512,(R Z7575 u88 88),(R Z613 u80 80)⟩,⟨Z1385,(R Z5232 u15 15),Z1385,Z1385⟩,⟨(R u109 Z2325 109),(R Z5752 u93 93),(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3211,Z6884,Z3211,Z3211⟩⟩,⟨⟨(R Z983 u81 81),(R (R Z4780 u8 8) u15 15),(R (R Z7691 u40 40) u92 92),(R Z983 u81 81)⟩,⟨(R Z1619 u93 93),Z5323,(R Z1619 u93 93),(R Z1619 u93 93)⟩,⟨Z2646,Z6042,Z2646,Z2646⟩,⟨Z3521,(R (R Z6997 u92 92) u118 118),Z3521,Z3521⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3572,(R Z7072 u92 92),(R u65 Z27 65)⟩,⟨Z1004,(R Z4809 u8 8),(R Z7733 u92 92),Z1004⟩,⟨Z1749,Z5359,Z1749,Z1749⟩,⟨Z2672,Z6120,Z2672,Z2672⟩⟩,⟨⟨Z194,Z3799,(R Z7249 u92 92),Z194⟩,⟨Z1151,(R (R Z4933 u12 12) u15 15),Z1151,Z1151⟩,⟨(R (R Z1969 u40 40) u46 46),Z5484,(R (R Z1969 u40 40) u46 46),(R (R Z1969 u40 40) u46 46)⟩,⟨(R u64 Z2845 64),Z6424,(R u64 Z2845 64),(R u64 Z2845 64)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4216 u15 15) u32 32),(R Z7477 u40 40),(R u1 Z414 1)⟩,⟨Z1313,(R Z5034 u12 12),Z1313,Z1313⟩,⟨Z2205,Z5623,Z2205,Z2205⟩,⟨(R u107 Z3041 107),(R Z6692 u118 118),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4588 u32 32),(R Z7612 u40 40),(R Z774 u80 80)⟩,⟨Z1468,(R Z5256 u15 15),Z1468,Z1468⟩,⟨(R u113 Z2509 113),(R Z5776 u32 32),(R u113 Z2509 113),(R u113 Z2509 113)⟩,⟨Z3318,Z6915,Z3318,Z3318⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3613,Z7125,(R u65 Z62 65)⟩,⟨Z1044,(R Z4834 u8 8),(R Z7760 u92 92),Z1044⟩,⟨(R u43 Z1792 43),Z5394,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2725 113),Z6208,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R u14 Z265 14),Z3858,Z7400,(R u14 Z265 14)⟩,⟨Z1168,(R (R Z4956 u12 12) u32 32),Z1168,Z1168⟩,⟨(R (R Z2021 u40 40) u47 47),Z5517,(R (R Z2021 u40 40) u47 47),(R (R Z2021 u40 40) u47 47)⟩,⟨(R u113 Z2921 113),(R Z6462 u88 88),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨Z488,Z4320,Z7513,Z488⟩,⟨Z1330,(R Z5194 u15 15),Z1330,Z1330⟩,⟨(R u107 Z2237 107),(R Z5665 u32 32),(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R (R Z3103 u92 92) u128 128),(R Z6800 u40 40),(R (R Z3103 u92 92) u128 128),(R (R Z3103 u92 92) u128 128)⟩⟩,⟨⟨Z922,Z4712,(R (R Z7647 u88 88) u92 92),Z922⟩,⟨(R u14 Z1536 14),(R Z5282 u15 15),(R u14 Z1536 14),(R u14 Z1536 14)⟩,⟨(R u49 Z2530 49),Z5857,(R u49 Z2530 49),(R u49 Z2530 49)⟩,⟨Z3378,Z6954,Z3378,Z3378⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3677,Z7193,(R u65 Z115 65)⟩,⟨Z1096,(R (R Z4858 u8 8) u93 93),Z7809,Z1096⟩,⟨Z1870,Z5428,Z1870,Z1870⟩,⟨Z2796,Z6324,Z2796,Z2796⟩⟩,⟨⟨Z300,(R Z3997 u8 8),(R Z7425 u88 88),Z300⟩,⟨(R Z1198 u88 88),(R Z4978 u12 12),(R Z1198 u88 88),(R Z1198 u88 88)⟩,⟨Z2079,(R Z5545 u32 32),Z2079,Z2079⟩,⟨Z2972,Z6504,Z2972,Z2972⟩⟩,⟨⟨(R u107 Z545 107),(R Z4432 u32 32),(R Z7546 u40 40),(R u107 Z545 107)⟩,⟨Z1361,(R Z5215 u15 15),Z1361,Z1361⟩,⟨(R u109 Z2313 109),(R (R Z5710 u32 32) u93 93),(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨(R u64 Z3171 64),Z6849,(R u64 Z3171 64),(R u64 Z3171 64)⟩⟩,⟨⟨Z957,(R (R Z4748 u8 8) u12 12),(R (R Z7673 u40 40) u88 88),Z957⟩,⟨Z1590,(R Z5308 u15 15),Z1590,Z1590⟩,⟨(R u113 Z2602 113),(R Z5984 u88 88),(R u113 Z2602 113),(R u113 Z2602 113)⟩,⟨Z3491,(R Z6974 u88 88),Z3491,Z3491⟩⟩⟩,⟨⟨⟨Z173,Z3721,(R Z7227 u88 88),Z173⟩,⟨Z1112,(R Z4899 u8 8),Z1112,Z1112⟩,⟨(R u45 Z1892 45),(R (R Z5454 u32 32) u93 93),(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2827,Z6374,Z2827,Z2827⟩⟩,⟨⟨Z347,(R (R Z4081 u12 12) u32 32),(R Z7444 u92 92),Z347⟩,⟨Z1276,(R (R Z5006 u12 12) u93 93),Z1276,Z1276⟩,⟨(R u109 (R u107 Z2129 107) 109),Z5596,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2992,Z6604,Z2992,Z2992⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R Z4532 u93 93),(R Z7582 u40 40),(R (R Z617 u80 80) u92 92)⟩,⟨Z1403,(R (R Z5236 u15 15) u93 93),Z1403,Z1403⟩,⟨(R u109 Z2360 109),(R Z5757 u32 32),(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨(R Z3237 u47 47),Z6890,(R Z3237 u47 47),(R Z3237 u47 47)⟩⟩,⟨⟨(R Z988 u81 81),(R Z4784 u8 8),Z7697,(R Z988 u81 81)⟩,⟨(R Z1624 u93 93),Z5327,(R Z1624 u93 93),(R Z1624 u93 93)⟩,⟨Z2651,Z6052,Z2651,Z2651⟩,⟨Z3527,(R Z7003 u40 40),Z3527,Z3527⟩⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3546,Z7013,(R u1 Z6 1)⟩,⟨Z993,(R Z4796 u8 8),(R Z7708 u118 118),Z993⟩,⟨(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),Z5333,(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128),(R (R (R (R Z1676 u80 80) u88 88) u92 92) u128 128)⟩,⟨Z2661,Z6068,Z2661,Z2661⟩⟩,⟨⟨Z181,Z3737,(R Z7233 u88 88),Z181⟩,⟨Z1126,(R (R Z4921 u12 12) u15 15),Z1126,Z1126⟩,⟨(R u109 Z1925 109),(R Z5461 u93 93),(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨Z2833,Z6392,Z2833,Z2833⟩⟩,⟨⟨Z352,(R Z4108 u12 12),(R Z7450 u92 92),Z352⟩,⟨(R (R Z1301 u81 81) u93 93),(R (R Z5012 u12 12) u32 32),(R (R Z1301 u81 81) u93 93),(R (R Z1301 u81 81) u93 93)⟩,⟨Z2175,(R Z5605 u93 93),Z2175,Z2175⟩,⟨Z2998,Z6624,Z2998,Z2998⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R Z4556 u32 32),(R (R Z7591 u40 40) u92 92),(R (R Z665 u78 78) u93 93)⟩,⟨(R Z1410 u92 92),(R Z5241 u15 15),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z5762 u32 32),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨(R Z3260 u128 128),Z6898,(R Z3260 u128 128),(R Z3260 u128 128)⟩⟩⟩,⟨⟨⟨Z35,Z3582,Z7086,Z35⟩,⟨Z1009,(R (R Z4816 u8 8) u32 32),(R Z7738 u92 92),Z1009⟩,⟨Z1770,(R Z5370 u93 93),Z1770,Z1770⟩,⟨Z2677,Z6144,Z2677,Z2677⟩⟩,⟨⟨(R u65 Z225 65),Z3817,Z7257,(R u65 Z225 65)⟩,⟨Z1156,(R Z4939 u12 12),Z1156,Z1156⟩,⟨(R Z1990 u118 118),Z5498,(R Z1990 u118 118),(R Z1990 u118 118)⟩,⟨(R u64 Z2855 64),(R Z6434 u118 118),(R u64 Z2855 64),(R u64 Z2855 64)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4244 u15 15),Z7493,(R u65 Z437 65)⟩,⟨Z1318,(R Z5043 u12 12),Z1318,Z1318⟩,⟨(R (R (R u43 Z2225 43) u44 44) u47 47),Z5641,(R (R (R u43 Z2225 43) u44 44) u47 47),(R (R (R u43 Z2225 43) u44 44) u47 47)⟩,⟨(R u64 Z3063 64),(R Z6725 u40 40),(R u64 Z3063 64),(R u64 Z3063 64)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4628,(R (R Z7633 u88 88) u92 92),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1487,(R (R Z5265 u15 15) u93 93),Z1487,Z1487⟩,⟨(R u113 Z2516 113),(R Z5785 u32 32),(R u113 Z2516 113),(R u113 Z2516 113)⟩,⟨Z3325,(R Z6936 u92 92),Z3325,Z3325⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3637,Z7138,(R u65 Z67 65)⟩,⟨Z1067,(R (R Z4839 u8 8) u32 32),Z7777,Z1067⟩,⟨(R u107 Z1827 107),Z5407,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2749,Z6298,Z2749,Z2749⟩⟩,⟨⟨Z283,Z3868,Z7406,Z283⟩,⟨Z1187,(R Z4964 u12 12),Z1187,Z1187⟩,⟨Z2032,Z5526,Z2032,Z2032⟩,⟨Z2942,(R (R Z6472 u40 40) u88 88),Z2942,Z2942⟩⟩,⟨⟨Z501,Z4360,(R Z7523 u92 92),Z501⟩,⟨Z1340,(R Z5202 u15 15),Z1340,Z1340⟩,⟨(R u107 Z2270 107),(R Z5671 u32 32),(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R u45 Z3121 45),(R Z6820 u88 88),(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨Z927,Z4732,(R Z7653 u88 88),Z927⟩,⟨Z1558,(R Z5289 u15 15),Z1558,Z1558⟩,⟨(R u113 Z2552 113),Z5862,(R u113 Z2552 113),(R u113 Z2552 113)⟩,⟨Z3401,Z6960,Z3401,Z3401⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3686,Z7200,(R u65 Z127 65)⟩,⟨Z1101,(R (R Z4864 u8 8) u32 32),(R Z7834 u40 40),Z1101⟩,⟨Z1879,Z5434,Z1879,Z1879⟩,⟨Z2809,Z6340,Z2809,Z2809⟩⟩,⟨⟨Z330,(R (R Z4011 u8 8) u32 32),(R Z7431 u88 88),Z330⟩,⟨Z1214,(R Z4984 u12 12),Z1214,Z1214⟩,⟨Z2088,Z5556,Z2088,Z2088⟩,⟨Z2979,(R Z6536 u92 92),Z2979,Z2979⟩⟩,⟨⟨(R u107 Z556 107),(R Z4476 u32 32),(R Z7567 u88 88),(R u107 Z556 107)⟩,⟨Z1368,(R Z5221 u15 15),Z1368,Z1368⟩,⟨(R u109 Z2318 109),(R (R Z5716 u32 32) u93 93),(R u109 Z2318 109),(R u109 Z2318 109)⟩,⟨Z3203,Z6854,Z3203,Z3203⟩⟩,⟨⟨Z967,(R (R Z4770 u8 8) u15 15),(R Z7680 u88 88),Z967⟩,⟨Z1606,Z5314,Z1606,Z1606⟩,⟨(R u113 Z2614 113),(R Z6008 u40 40),(R u113 Z2614 113),(R u113 Z2614 113)⟩,⟨Z3500,(R Z6980 u88 88),Z3500,Z3500⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3553,Z7038,(R u1 Z18 1)⟩,⟨Z997,(R Z4800 u8 8),Z7716,Z997⟩,⟨(R u113 (R u65 Z1714 65) 113),(R Z5341 u93 93),(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨Z2665,Z6084,Z2665,Z2665⟩⟩,⟨⟨Z186,Z3763,(R Z7238 u92 92),Z186⟩,⟨(R (R Z1143 u88 88) u118 118),(R (R Z4925 u12 12) u15 15),(R (R Z1143 u88 88) u118 118),(R (R Z1143 u88 88) u118 118)⟩,⟨Z1943,(R Z5466 u32 32),Z1943,Z1943⟩,⟨Z2837,Z6406,Z2837,Z2837⟩⟩,⟨⟨Z392,(R Z4192 u15 15),(R Z7455 u40 40),Z392⟩,⟨(R (R Z1306 u81 81) u93 93),(R (R Z5017 u12 12) u32 32),(R (R Z1306 u81 81) u93 93),(R (R Z1306 u81 81) u93 93)⟩,⟨Z2197,(R Z5609 u32 32),Z2197,Z2197⟩,⟨(R u43 Z3018 43),Z6644,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u16 (R u14 Z685 14) 16),(R Z4567 u32 32),Z7598,(R u16 (R u14 Z685 14) 16)⟩,⟨Z1422,(R Z5246 u15 15),Z1422,Z1422⟩,⟨(R u49 Z2495 49),(R Z5767 u32 32),(R u49 Z2495 49),(R u49 Z2495 49)⟩,⟨(R u64 Z3265 64),(R Z6905 u88 88),(R u64 Z3265 64),(R u64 Z3265 64)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3593,(R Z7107 u88 88),(R u1 Z39 1)⟩,⟨Z1031,(R Z4824 u8 8),(R Z7746 u92 92),Z1031⟩,⟨Z1777,(R Z5375 u32 32),Z1777,Z1777⟩,⟨Z2681,Z6160,Z2681,Z2681⟩⟩,⟨⟨(R u65 Z232 65),Z3830,(R Z7268 u118 118),(R u65 Z232 65)⟩,⟨Z1160,(R Z4948 u12 12),Z1160,Z1160⟩,⟨(R Z1994 u118 118),Z5506,(R Z1994 u118 118),(R Z1994 u118 118)⟩,⟨(R (R (R Z2888 u88 88) u118 118) u128 128),Z6442,(R (R (R Z2888 u88 88) u118 118) u128 128),(R (R (R Z2888 u88 88) u118 118) u128 128)⟩⟩,⟨⟨Z455,Z4268,(R (R Z7502 u88 88) u92 92),Z455⟩,⟨Z1322,(R Z5051 u12 12),Z1322,Z1322⟩,⟨(R u107 Z2229 107),Z5649,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R Z3076 u44 44),Z6782,(R Z3076 u44 44),(R Z3076 u44 44)⟩⟩,⟨⟨Z904,Z4664,(R Z7638 u88 88),Z904⟩,⟨Z1492,(R (R Z5269 u15 15) u32 32),Z1492,Z1492⟩,⟨(R u49 Z2523 49),Z5815,(R u49 Z2523 49),(R u49 Z2523 49)⟩,⟨Z3349,Z6943,Z3349,Z3349⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3654,Z7142,(R u65 Z71 65)⟩,⟨Z1084,(R Z4847 u8 8),(R Z7785 u40 40),Z1084⟩,⟨Z1853,Z5415,Z1853,Z1853⟩,⟨Z2756,Z6306,Z2756,Z2756⟩⟩,⟨⟨Z292,Z3881,(R Z7413 u92 92),Z292⟩,⟨Z1191,(R (R Z4968 u12 12) u93 93),Z1191,Z1191⟩,⟨Z2043,(R (R Z5532 u32 32) u93 93),Z2043,Z2043⟩,⟨Z2959,(R Z6484 u88 88),Z2959,Z2959⟩⟩,⟨⟨Z509,(R Z4380 u93 93),Z7532,Z509⟩,⟨Z1350,(R Z5207 u15 15),Z1350,Z1350⟩,⟨(R u107 Z2277 107),Z5702,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u109 Z3137 109),Z6831,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z932 u81 81),(R (R Z4738 u8 8) u12 12),(R Z7657 u88 88),(R Z932 u81 81)⟩,⟨(R (R Z1568 u78 78) u93 93),(R Z5296 u15 15),(R (R Z1568 u78 78) u93 93),(R (R Z1568 u78 78) u93 93)⟩,⟨(R Z2574 u118 118),Z5872,(R Z2574 u118 118),(R Z2574 u118 118)⟩,⟨Z3418,Z6964,Z3418,Z3418⟩⟩⟩,⟨⟨⟨Z141,Z3710,(R Z7211 u118 118),Z141⟩,⟨Z1105,(R Z4880 u8 8),Z1105,Z1105⟩,⟨Z1884,Z5440,Z1884,Z1884⟩,⟨Z2817,Z6352,Z2817,Z2817⟩⟩,⟨⟨Z334,(R Z4044 u8 8),Z7436,Z334⟩,⟨(R (R Z1225 u8 8) u32 32),(R Z4989 u12 12),(R (R Z1225 u8 8) u32 32),(R (R Z1225 u8 8) u32 32)⟩,⟨(R Z2097 u112 112),Z5576,(R Z2097 u112 112),(R Z2097 u112 112)⟩,⟨Z2985,(R (R Z6554 u92 92) u118 118),Z2985,Z2985⟩⟩,⟨⟨Z593,Z4500,(R Z7571 u88 88),Z593⟩,⟨Z1381,(R (R Z5225 u15 15) u32 32),Z1381,Z1381⟩,⟨(R u109 Z2322 109),(R Z5742 u93 93),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨(R (R Z3208 u118 118) u128 128),(R (R Z6870 u40 40) u118 118),(R (R Z3208 u118 118) u128 128),(R (R Z3208 u118 118) u128 128)⟩⟩,⟨⟨Z979,(R (R (R Z4774 u8 8) u15 15) u32 32),(R Z7688 u92 92),Z979⟩,⟨Z1616,Z5318,Z1616,Z1616⟩,⟨Z2628,Z6032,Z2628,Z2628⟩,⟨Z3506,Z6990,Z3506,Z3506⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3566,Z7048,(R u65 Z23 65)⟩,⟨Z1001,(R Z4804 u8 8),Z7724,Z1001⟩,⟨Z1742,Z5349,Z1742,Z1742⟩,⟨Z2669,Z6096,Z2669,Z2669⟩⟩,⟨⟨Z191,Z3794,(R Z7244 u118 118),Z191⟩,⟨Z1148,(R (R Z4929 u12 12) u15 15),Z1148,Z1148⟩,⟨(R (R Z1964 u40 40) u46 46),(R Z5471 u32 32),(R (R Z1964 u40 40) u46 46),(R (R Z1964 u40 40) u46 46)⟩,⟨Z2841,Z6418,Z2841,Z2841⟩⟩,⟨⟨(R (R Z403 u80 80) u88 88),(R Z4207 u15 15),(R Z7464 u118 118),(R (R Z403 u80 80) u88 88)⟩,⟨Z1310,(R Z5025 u12 12),Z1310,Z1310⟩,⟨Z2202,(R Z5614 u32 32),Z2202,Z2202⟩,⟨(R u107 Z3033 107),(R Z6664 u40 40),(R u107 Z3033 107),(R u107 Z3033 107)⟩⟩,⟨⟨Z767,(R Z4579 u32 32),Z7602,Z767⟩,⟨(R Z1437 u12 12),(R Z5252 u15 15),(R Z1437 u12 12),(R Z1437 u12 12)⟩,⟨(R u113 Z2506 113),(R Z5772 u32 32),(R u113 Z2506 113),(R u113 Z2506 113)⟩,⟨(R u64 (R u48 Z3276 48) 64),Z6909,(R u64 (R u48 Z3276 48) 64),(R u64 (R u48 Z3276 48) 64)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3598,(R Z7116 u88 88),(R u1 Z43 1)⟩,⟨(R (R Z1040 u88 88) u92 92),(R (R Z4828 u8 8) u32 32),(R (R Z7756 u40 40) u92 92),(R (R Z1040 u88 88) u92 92)⟩,⟨Z1781,(R Z5380 u32 32),Z1781,Z1781⟩,⟨(R u113 Z2718 113),(R Z6186 u88 88),(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z244,Z3847,(R Z7287 u118 118),Z244⟩,⟨Z1164,(R Z4953 u12 12),Z1164,Z1164⟩,⟨(R (R Z2017 u40 40) u47 47),(R Z5511 u32 32),(R (R Z2017 u40 40) u47 47),(R (R Z2017 u40 40) u47 47)⟩,⟨(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R Z6456 u88 88) u92 92),(R (R (R Z2892 u88 88) u118 118) u128 128),(R (R (R Z2892 u88 88) u118 118) u128 128)⟩⟩,⟨⟨(R u14 Z477 14),Z4304,(R (R Z7508 u88 88) u118 118),(R u14 Z477 14)⟩,⟨Z1326,(R Z5055 u12 12),Z1326,Z1326⟩,⟨(R u107 Z2234 107),(R (R Z5653 u32 32) u93 93),(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R (R Z3100 u92 92) u128 128),(R Z6794 u88 88),(R (R Z3100 u92 92) u128 128),(R (R Z3100 u92 92) u128 128)⟩⟩,⟨⟨Z908,Z4684,(R (R Z7643 u88 88) u92 92),Z908⟩,⟨(R u14 Z1527 14),(R (R Z5274 u15 15) u32 32),(R u14 Z1527 14),(R u14 Z1527 14)⟩,⟨(R u49 Z2527 49),Z5836,(R u49 Z2527 49),(R u49 Z2527 49)⟩,⟨Z3359,(R Z6949 u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3672,(R Z7190 u88 88),(R u1 Z91 1)⟩,⟨(R (R Z1093 u81 81) u93 93),(R (R Z4855 u8 8) u93 93),(R Z7791 u118 118),(R (R Z1093 u81 81) u93 93)⟩,⟨(R (R Z1863 u40 40) u44 44),Z5419,(R (R Z1863 u40 40) u44 44),(R (R Z1863 u40 40) u44 44)⟩,⟨Z2760,Z6316,Z2760,Z2760⟩⟩,⟨⟨(R Z297 u78 78),(R (R Z3984 u8 8) u15 15),Z7421,(R Z297 u78 78)⟩,⟨(R Z1195 u88 88),(R Z4975 u12 12),(R Z1195 u88 88),(R Z1195 u88 88)⟩,⟨Z2048,(R Z5542 u32 32),Z2048,Z2048⟩,⟨Z2968,Z6497,Z2968,Z2968⟩⟩,⟨⟨(R u43 Z528 43),Z4416,Z7536,(R u43 Z528 43)⟩,⟨(R Z1354 u92 92),(R (R Z5211 u15 15) u93 93),(R Z1354 u92 92),(R Z1354 u92 92)⟩,⟨(R u45 Z2309 45),Z5707,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R Z3153 u93 93),(R Z6840 u92 92),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨Z941,(R (R Z4743 u8 8) u12 12),(R Z7664 u88 88),Z941⟩,⟨Z1583,(R Z5301 u15 15),Z1583,Z1583⟩,⟨(R u49 Z2588 49),Z5972,(R u49 Z2588 49),(R u49 Z2588 49)⟩,⟨Z3458,(R Z6971 u88 88),Z3458,Z3458⟩⟩⟩,⟨⟨⟨(R (R Z166 u8 8) u12 12),Z3716,(R Z7217 u92 92),(R (R Z166 u8 8) u12 12)⟩,⟨Z1109,(R Z4892 u8 8),Z1109,Z1109⟩,⟨Z1888,Z5450,Z1888,Z1888⟩,⟨Z2821,Z6366,Z2821,Z2821⟩⟩,⟨⟨Z341,(R Z4072 u12 12),(R Z7440 u118 118),Z341⟩,⟨Z1255,(R Z5000 u12 12),Z1255,Z1255⟩,⟨Z2102,Z5586,Z2102,Z2102⟩,⟨Z2989,Z6572,Z2989,Z2989⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (R Z4516 u32 32) u93 93),(R Z7576 u88 88),(R (R Z614 u80 80) u92 92)⟩,⟨Z1397,(R Z5233 u15 15),Z1397,Z1397⟩,⟨(R u109 Z2326 109),(R Z5753 u32 32),(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨(R u64 Z3216 64),Z6886,(R u64 Z3216 64),(R u64 Z3216 64)⟩⟩,⟨⟨(R Z984 u81 81),(R (R Z4781 u8 8) u15 15),(R (R Z7693 u92 92) u118 118),(R Z984 u81 81)⟩,⟨(R Z1620 u93 93),Z5324,(R Z1620 u93 93),(R Z1620 u93 93)⟩,⟨Z2647,Z6044,Z2647,Z2647⟩,⟨Z3522,(R Z6998 u92 92),Z3522,Z3522⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3574,Z7073,(R u65 Z28 65)⟩,⟨Z1005,(R Z4810 u8 8),(R Z7734 u92 92),Z1005⟩,⟨Z1754,Z5360,Z1754,Z1754⟩,⟨Z2673,(R Z6124 u88 88),Z2673,Z2673⟩⟩,⟨⟨(R u1 Z195 1),Z3800,(R Z7250 u92 92),(R u1 Z195 1)⟩,⟨Z1152,(R (R Z4934 u12 12) u15 15),Z1152,Z1152⟩,⟨Z1973,Z5485,Z1973,Z1973⟩,⟨Z2847,(R Z6425 u40 40),Z2847,Z2847⟩⟩,⟨⟨(R u1 Z420 1),(R Z4220 u15 15),(R Z7484 u118 118),(R u1 Z420 1)⟩,⟨Z1314,(R Z5035 u12 12),Z1314,Z1314⟩,⟨Z2206,Z5629,Z2206,Z2206⟩,⟨(R u107 Z3042 107),(R Z6694 u118 118),(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z775 u80 80),Z4600,(R Z7614 u118 118),(R Z775 u80 80)⟩,⟨Z1469,(R Z5257 u15 15),Z1469,Z1469⟩,⟨(R u113 Z2511 113),(R Z5777 u32 32),(R u113 Z2511 113),(R u113 Z2511 113)⟩,⟨Z3320,Z6932,Z3320,Z3320⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3620,Z7126,(R u65 Z63 65)⟩,⟨Z1056,(R Z4835 u8 8),(R (R Z7763 u92 92) u118 118),Z1056⟩,⟨(R u43 Z1793 43),Z5395,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2726 113),(R Z6218 u118 118),(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u14 Z267 14),Z3859,(R Z7401 u92 92),(R u14 Z267 14)⟩,⟨Z1172,(R Z4958 u12 12),Z1172,Z1172⟩,⟨Z2025,Z5518,Z2025,Z2025⟩,⟨(R u113 Z2924 113),(R Z6464 u88 88),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨Z489,(R Z4332 u32 32),Z7514,Z489⟩,⟨Z1332,(R Z5195 u15 15),Z1332,Z1332⟩,⟨(R u107 Z2238 107),(R Z5666 u32 32),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R (R Z3104 u92 92) u128 128),Z6801,(R (R Z3104 u92 92) u128 128),(R (R Z3104 u92 92) u128 128)⟩⟩,⟨⟨Z923,Z4716,(R (R (R Z7648 u88 88) u92 92) u118 118),Z923⟩,⟨(R u14 Z1538 14),(R Z5283 u15 15),(R u14 Z1538 14),(R u14 Z1538 14)⟩,⟨(R u49 Z2531 49),Z5858,(R u49 Z2531 49),(R u49 Z2531 49)⟩,⟨Z3382,(R Z6955 u118 118),Z3382,Z3382⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3680,Z7194,(R u65 Z116 65)⟩,⟨Z1097,(R (R Z4859 u8 8) u32 32),(R Z7813 u118 118),Z1097⟩,⟨Z1873,Z5430,Z1873,Z1873⟩,⟨Z2797,(R Z6328 u40 40),Z2797,Z2797⟩⟩,⟨⟨Z316,(R Z4000 u8 8),(R Z7426 u88 88),Z316⟩,⟨(R Z1199 u88 88),(R Z4979 u12 12),(R Z1199 u88 88),(R Z1199 u88 88)⟩,⟨Z2081,(R Z5547 u32 32),Z2081,Z2081⟩,⟨Z2973,Z6508,Z2973,Z2973⟩⟩,⟨⟨(R u107 Z547 107),Z4448,Z7547,(R u107 Z547 107)⟩,⟨Z1362,(R Z5216 u15 15),Z1362,Z1362⟩,⟨(R u109 Z2314 109),(R (R Z5711 u32 32) u93 93),(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨(R u64 Z3173 64),(R Z6850 u40 40),(R u64 Z3173 64),(R u64 Z3173 64)⟩⟩,⟨⟨Z958,(R (R Z4749 u8 8) u12 12),(R (R (R Z7674 u40 40) u88 88) u118 118),Z958⟩,⟨(R (R Z1593 u15 15) u32 32),(R Z5309 u15 15),(R (R Z1593 u15 15) u32 32),(R (R Z1593 u15 15) u32 32)⟩,⟨(R u113 Z2603 113),(R Z5992 u92 92),(R u113 Z2603 113),(R u113 Z2603 113)⟩,⟨Z3493,(R Z6975 u88 88),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z175,Z3722,(R (R Z7228 u88 88) u92 92),Z175⟩,⟨Z1113,(R Z4900 u8 8),Z1113,Z1113⟩,⟨(R u45 Z1904 45),(R Z5455 u93 93),(R u45 Z1904 45),(R u45 Z1904 45)⟩,⟨Z2828,Z6376,Z2828,Z2828⟩⟩,⟨⟨Z348,(R (R Z4083 u12 12) u32 32),(R Z7445 u92 92),Z348⟩,⟨Z1278,(R (R Z5008 u12 12) u93 93),Z1278,Z1278⟩,⟨(R u109 (R u107 Z2139 107) 109),Z5597,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2994,(R Z6608 u40 40),Z2994,Z2994⟩⟩,⟨⟨Z618,(R Z4540 u93 93),(R Z7584 u118 118),Z618⟩,⟨Z1404,(R (R Z5237 u15 15) u32 32),Z1404,Z1404⟩,⟨(R u109 Z2361 109),(R Z5758 u32 32),(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3250,(R Z6891 u92 92),Z3250,Z3250⟩⟩,⟨⟨Z989,(R Z4785 u8 8),(R Z7699 u40 40),Z989⟩,⟨(R (R (R Z1672 u80 80) u88 88) u92 92),Z5328,(R (R (R Z1672 u80 80) u88 88) u92 92),(R (R (R Z1672 u80 80) u88 88) u92 92)⟩,⟨Z2652,(R Z6056 u88 88),Z2652,Z2652⟩,⟨Z3533,Z7004,Z3533,Z3533⟩⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p36882 ok36882)
