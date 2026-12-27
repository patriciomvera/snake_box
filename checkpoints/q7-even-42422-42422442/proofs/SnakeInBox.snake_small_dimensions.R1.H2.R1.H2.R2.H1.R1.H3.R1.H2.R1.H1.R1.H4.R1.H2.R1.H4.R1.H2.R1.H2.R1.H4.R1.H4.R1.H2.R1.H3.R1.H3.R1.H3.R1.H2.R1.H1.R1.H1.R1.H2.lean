import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1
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
private def s35844 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 70927023808609) (lf 57349) (lf 57349)) (node (lf 417827) (lf 900799096754339856) (lf 417827) (lf 417827)) (node (lf 97926681115941660810297348) (lf 1153044109281198088) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 942181) (lf 8781695091172493295628) (lf 942181) (lf 942181))) (node (node (lf 79791760533807327459983364) (lf 3195179) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (node (lf 59927477723173) (lf 13422362652) (lf 59927477723173) (lf 59927477723173)) (node (lf 13893214411) (lf 1153037514224697382) (lf 13893214411) (lf 13893214411)) (node (lf 108807456308923179341512744) (lf 8781397866791225835556) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 9731956875) (lf 3473761) (lf 9731956875) (lf 9731956875)) (node (lf 33538661834789) (lf 954873077803057192) (lf 33538661834789) (lf 33538661834789)) (node (lf 62128917192783) (lf 6936606350433440595976) (lf 62128917192783) (lf 62128917192783)) (node (lf 70926084186217) (lf 8707718980185845383210) (lf 70926084186217) (lf 70926084186217))) (node (node (lf 954846693886673028) (lf 10940039198) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001394393259) (lf 116561655005256) (lf 138001394393259) (lf 138001394393259)) (node (lf 9076798002143725928598) (lf 9445795890026731372552) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 8523833403) (lf 9445831951809099235396) (lf 8523833403) (lf 8523833403)))) (node (node (node (lf 1204363) (lf 3227907) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 83570400133144) (lf 99517413499013) (lf 99517413499013)) (node (lf 6912811079) (lf 1062965519932293132) (lf 6912811079) (lf 6912811079)) (node (lf 1990891) (lf 7674611224670521081870) (lf 1990891) (lf 1990891))) (node (node (lf 1006739467) (lf 3178813) (lf 1006739467) (lf 1006739467)) (node (lf 12684992653) (lf 112157702848540) (lf 12684992653) (lf 12684992653)) (node (lf 100344827939109294114947084) (lf 1099000916034355242) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 15906726059) (lf 8560136017098110894116) (lf 15906726059) (lf 15906726059))) (node (node (lf 9346855575561) (lf 3309933) (lf 9346855575561) (lf 9346855575561)) (node (lf 134702859460787) (lf 113261241024556) (lf 134702859460787) (lf 134702859460787)) (node (lf 114912858284177) (lf 6936714436824497684488) (lf 114912858284177) (lf 114912858284177)) (node (lf 9224480056519836713138) (lf 8560136024794692288562) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 12282159239) (lf 13826023502) (lf 12282159239) (lf 12282159239)) (node (lf 33539064438813) (lf 13825409102) (lf 33539064438813) (lf 33539064438813)) (node (lf 1007709) (lf 8559955859918876213260) (lf 1007709) (lf 1007709)) (lf 68727329366077))) (node (node (node (lf 4630814725) (lf 3293453) (lf 4630814725) (lf 4630814725)) (node (lf 15503515783) (lf 10201464856) (lf 15503515783) (lf 15503515783)) (node (lf 99135754527527676485877828) (lf 950352989795991572) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 15906709733) (lf 9445795893325266255886) (lf 15906709733) (lf 15906709733))) (node (node (lf 42333143932939) (lf 3424585) (lf 42333143932939) (lf 42333143932939)) (node (lf 1958031) (lf 837756398552432670) (lf 1958031) (lf 1958031)) (node (lf 8707854109071898132676) (lf 1062972120223285308) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 110016382146554406048989228) (lf 9445795905419894161444) (lf 110016382146554406048989228) (lf 110016382146554406048989228))) (node (node (lf 9731940489) (lf 3309941) (lf 9731940489) (lf 9731940489)) (node (lf 34638307680295) (lf 138550545711156) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726248130400632900) (lf 7674611221371986198536) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (node (lf 139104664461525) (lf 8560172059089269456956) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 12550627475) (lf 6862873421732043227152) (lf 12550627475) (lf 12550627475)) (node (lf 1135011022429913260) (lf 139654889193596) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 2056395) (lf 9445480640251838119948) (lf 2056395) (lf 2056395)) (lf 139104664527037))) (node (node (node (lf 9597689991) (lf 3359007) (lf 9597689991) (lf 9597689991)) (node (lf 10994736881380117200906) (lf 327708) (lf 10994736881380117200906) (lf 10994736881380117200906)) (node (lf 128106595131529) (lf 1004407181514620964) (lf 128106595131529) (lf 128106595131529)) (node (lf 16577798375) (lf 8560136008302017871892) (lf 16577798375) (lf 16577798375))) (node (node (lf 112711552868493) (lf 3424597) (lf 112711552868493) (lf 112711552868493)) (node (lf 92487031301390908245950482) (lf 94566053412904) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 131405666967695) (lf 1044949469739245648) (lf 131405666967695) (lf 131405666967695)) (node (lf 13503584177088541573222) (lf 8707908129171172032550) (lf 13503584177088541573222) (lf 13503584177088541573222))) (node (node (lf 46732801122323) (lf 3383707) (lf 46732801122323) (lf 46732801122323)) (node (lf 1491096) (lf 113262180548666) (lf 1491096) (lf 1491096)) (node (lf 581655) (lf 7231979435594699227144) (lf 581655) (lf 581655)) (node (lf 16577880247) (lf 9445804925813288452156) (lf 16577880247) (lf 16577880247))) (node (node (lf 999903581552459918) (lf 98965710602256) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 17114325179) (lf 950340894362599432) (lf 17114325179) (lf 17114325179)) (node (lf 16980353237) (lf 8707709956493916209164) (lf 16980353237) (lf 16980353237)) (lf 141304358985967)))) (node (node (node (node (lf 90119) (lf 70926889525345) (lf 90119) (lf 90119)) (node (lf 1466531) (lf 918813496337596432) (lf 1466531) (lf 1466531)) (node (lf 112713432342661) (lf 1004392886252634124) (lf 112713432342661) (lf 112713432342661)) (node (lf 942187) (lf 9445795892225754628108) (lf 942187) (lf 942187))) (node (node (lf 110510650499207) (lf 3326251) (lf 110510650499207) (lf 110510650499207)) (node (lf 11068532865973856010252) (lf 786460) (lf 11068532865973856010252) (lf 11068532865973856010252)) (node (lf 13893197963) (lf 1004406082405629994) (lf 13893197963) (lf 13893197963)) (node (lf 128108541542600) (lf 7010528450110397169700) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 113809185431687) (lf 3195235) (lf 113809185431687) (lf 113809185431687)) (node (lf 64324987412517) (lf 7516979240) (lf 64324987412517) (lf 64324987412517)) (node (lf 62127843418185) (lf 8559919828922833928200) (lf 62127843418185) (lf 62127843418185)) (node (lf 111225898279995991999184976) (lf 9445615764733333897258) (lf 111225898279995991999184976) (lf 111225898279995991999184976))) (node (node (lf 954862087250813060) (lf 98966985670696) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 102816351084699) (lf 138551887888456) (lf 102816351084699) (lf 102816351084699)) (node (lf 5973385241) (lf 6124958620587021942796) (lf 5973385241) (lf 5973385241)) (node (lf 16980599019) (lf 9003074071839315427408) (lf 16980599019) (lf 16980599019)))) (node (node (node (lf 1597587) (lf 3318163) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 10200875032) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 13490512007) (lf 1153037512479866892) (lf 13490512007) (lf 13490512007)) (node (lf 1990819) (lf 7674692289463813898254) (lf 1990819) (lf 1990819))) (node (node (lf 9597722763) (lf 3211583) (lf 9597722763) (lf 9597722763)) (node (lf 130303739076749) (lf 1135023662652096540) (lf 130303739076749) (lf 130303739076749)) (node (lf 114912724082829) (lf 950367285460631602) (lf 114912724082829) (lf 114912724082829)) (node (lf 16846250155) (lf 9445579732637779984420) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898505) (lf 3244399) (lf 44531361898505) (lf 44531361898505)) (node (lf 12685058213) (lf 138550008840236) (lf 12685058213) (lf 12685058213)) (node (lf 114912791199888) (lf 8707601867903835865096) (lf 114912791199888) (lf 114912791199888)) (node (lf 68727597867109) (lf 8707718984583891894322) (lf 68727597867109) (lf 68727597867109))) (node (node (lf 10268893321) (lf 786499) (lf 10268893321) (lf 10268893321)) (node (lf 68723570810925) (lf 14228062292) (lf 68723570810925) (lf 68723570810925)) (node (lf 104576584825608356753915930) (lf 6567779557548658819084) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 114852675792889672121417788))) (node (node (node (lf 13221568645) (lf 3244303) (lf 13221568645) (lf 13221568645)) (node (lf 57727112241189) (lf 7822320290746845429784) (lf 57727112241189) (lf 57727112241189)) (node (lf 99135754527527676485877768) (lf 1044951121959649300) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 16443613413) (lf 7231862348601457147924) (lf 16443613413) (lf 16443613413))) (node (node (lf 42334217805837) (lf 3375437) (lf 42334217805837) (lf 42334217805837)) (node (lf 16040583311) (lf 116558836432926) (lf 16040583311) (lf 16040583311)) (node (lf 8707854107422429315212) (lf 1153024867290472508) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 130307900154029) (lf 8560090982201348735014) (lf 130307900154029) (lf 130307900154029))) (node (node (lf 936828446616682632) (lf 3424633) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 12282388647) (lf 98964100481076) (lf 12282388647) (lf 12282388647)) (node (lf 134704738771093) (lf 6936777487219280986120) (lf 134704738771093) (lf 134704738771093)) (node (lf 1135041812513980628) (lf 8560226102284798001212) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 1946329101) (lf 774698303697944592) (lf 1946329101) (lf 1946329101)) (node (lf 138551150149804) (lf 927851481917931592) (lf 138551150149804) (lf 138551150149804)) (node (lf 1810525) (lf 7674611223571009454092) (lf 1810525) (lf 1810525)) (lf 9445872513900345131196))) (node (node (node (lf 10134610055) (lf 3260709) (lf 10134610055) (lf 10134610055)) (node (lf 102815948431499) (lf 7516520476) (lf 102815948431499) (lf 102815948431499)) (node (lf 128107668906121) (lf 1044957720103157796) (lf 128107668906121) (lf 128107668906121)) (node (lf 16040911015) (lf 8560226080294565445652) (lf 16040911015) (lf 16040911015))) (node (node (lf 7527046280383705464964) (lf 3359063) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 133602945179827) (lf 98964099989544) (lf 133602945179827) (lf 133602945179827)) (node (lf 8191291231262545068174) (lf 1153037517043269712) (lf 8191291231262545068174) (lf 8191291231262545068174)) (node (lf 17114718443) (lf 9445831935316424818726) (lf 17114718443) (lf 17114718443))) (node (node (lf 83417800140907063963435012) (lf 3506559) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 34638710399019) (lf 12483231802) (lf 34638710399019) (lf 34638710399019)) (node (lf 1777863) (lf 7674728314962298044424) (lf 1777863) (lf 1777863)) (node (lf 1144050111280365750) (lf 8560226103384309628990) (lf 1144050111280365750) (lf 1144050111280365750))) (node (node (lf 2080612369) (lf 837748701971038224) (lf 2080612369) (lf 2080612369)) (node (lf 140200551833759) (lf 950352988990685192) (lf 140200551833759) (lf 140200551833759)) (node (lf 778319) (lf 7674701295563557027852) (lf 778319) (lf 778319)) (lf 141304358887615)))) (node (node (node (node (lf 1106053) (lf 17249059068) (lf 1106053) (lf 1106053)) (node (lf 55528357437477) (lf 1134986279256981520) (lf 55528357437477) (lf 55528357437477)) (node (lf 117111747289221) (lf 950357387305697292) (lf 117111747289221) (lf 117111747289221)) (node (lf 1925349) (lf 6272631653468280750094) (lf 1925349) (lf 1925349))) (node (node (lf 110511187370117) (lf 3227955) (lf 110511187370117) (lf 110511187370117)) (node (lf 15906218155) (lf 17046683676) (lf 15906218155) (lf 15906218155)) (node (lf 59928820162629) (lf 950373881993625642) (lf 59928820162629) (lf 59928820162629)) (node (lf 1925227) (lf 8781415881189735350308) (lf 1925227) (lf 1925227))) (node (node (lf 10671480971) (lf 3178857) (lf 10671480971) (lf 10671480971)) (node (lf 64325524299797) (lf 139646433361960) (lf 64325524299797) (lf 64325524299797)) (node (lf 62127843418129) (lf 7674485120582419595272) (lf 62127843418129) (lf 62127843418129)) (node (lf 1990771) (lf 9445669807928862441514) (lf 1990771) (lf 1990771))) (node (node (lf 10268893331) (lf 13087703092) (lf 10268893331) (lf 10268893331)) (node (lf 9224227824150620029082) (lf 13690994764) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 8120901705) (lf 7674485122781442850828) (lf 8120901705) (lf 8120901705)) (node (lf 17114816699) (lf 9445795942803289505896) (lf 17114816699) (lf 17114816699)))) (node (node (node (lf 1409359877) (lf 3178761) (lf 1409359877) (lf 1409359877)) (node (lf 56628540153895) (lf 100065759117336) (lf 56628540153895) (lf 56628540153895)) (node (lf 8486430125394151096454) (lf 1004396184921784334) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 7047258181) (lf 9445579720543152078862) (lf 7047258181) (lf 7047258181))) (node (node (lf 10403045515) (lf 3178821) (lf 10403045515) (lf 10403045515)) (node (lf 1564843) (lf 900806791724859422) (lf 1564843) (lf 1564843)) (node (lf 121510062301381) (lf 1153044112099770418) (lf 121510062301381) (lf 121510062301381)) (node (lf 62129722712141) (lf 9445615761434799013924) (lf 62129722712141) (lf 62129722712141))) (node (node (lf 5435957261) (lf 3375473) (lf 5435957261) (lf 5435957261)) (node (lf 16443154597) (lf 94566053969964) (lf 16443154597) (lf 16443154597)) (node (lf 679955) (lf 6936723444023752441864) (lf 679955) (lf 679955)) (node (lf 66528305913909) (lf 9445795913116475555890) (lf 66528305913909) (lf 66528305913909))) (node (node (lf 972861642219094152) (lf 1597552) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 11658900734477227950124) (lf 983136) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 2056413) (lf 7674584201973245181964) (lf 2056413) (lf 2056413)) (lf 139105067245805))) (node (node (node (lf 11074183301) (lf 3391763) (lf 11074183301) (lf 11074183301)) (node (lf 1333122667058085896) (lf 900806791724777500) (lf 1333122667058085896) (lf 1333122667058085896)) (node (lf 110514274869385) (lf 1153037513016737812) (lf 110514274869385) (lf 110514274869385)) (node (lf 16443547813) (lf 6936741465019331723284) (lf 16443547813) (lf 16443547813))) (node (node (lf 81000834017453136398098442) (lf 3359055) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 1466419) (lf 138549069316126) (lf 1466419) (lf 1466419)) (node (lf 61028331806735) (lf 1071979319612260414) (lf 61028331806735) (lf 61028331806735)) (node (lf 139104127393965) (lf 8560136018197622521894) (lf 139104127393965) (lf 139104127393965))) (node (node (lf 10134659219) (lf 3187075) (lf 10134659219) (lf 10134659219)) (node (lf 16577454263) (lf 116560447045686) (lf 16577454263) (lf 16577454263)) (node (lf 8117540287063797563540) (lf 7010609499510527197192) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 9298262528114529304756) (lf 9445669817824467091516) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 85837127663780156267462668) (lf 1134986279256293392) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216705567) (lf 927853680941187148) (lf 69823216705567) (lf 69823216705567)) (node (lf 6510321693) (lf 9445498654650347634700) (lf 6510321693) (lf 6510321693)) (lf 9445872510601273245884))) (node (node (node (lf 7305658333200028598407) (lf 3211559) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1417261) (lf 918828887084204060) (lf 1417261) (lf 1417261)) (node (lf 8560262138234951729288) (lf 1153037514090479652) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 1908841) (lf 9445795896623801139220) (lf 1908841) (lf 1908841))) (node (node (lf 1171471) (lf 3490135) (lf 1171471) (lf 1171471)) (node (lf 133603213631667) (lf 13690830888) (lf 133603213631667) (lf 133603213631667)) (node (lf 1712209) (lf 1071986468652433516) (lf 1712209) (lf 1712209)) (node (lf 17114718415) (lf 7010609518202224869418) (lf 17114718415) (lf 17114718415))) (node (node (lf 83418980840616371656237060) (lf 10939924496) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 94905178124558541550665754) (lf 900822186498523194) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2023635) (lf 8560226073697495678984) (lf 2023635) (lf 2023635)) (node (lf 13872528070710259515496) (lf 8707800059272789360708) (lf 13872528070710259515496) (lf 13872528070710259515496))) (node (node (lf 6509813777) (lf 116557896908816) (lf 6509813777) (lf 6509813777)) (node (lf 614467) (lf 936823494854443016) (lf 614467) (lf 614467)) (node (lf 2089183) (lf 7674728317161321299980) (lf 2089183) (lf 2089183)) (lf 9445881521099197104318)))) (node (node (node (node (lf 1597573) (lf 3162371) (lf 1597573) (lf 1597573)) (node (lf 88255274414894044227608610) (lf 918817891967795224) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 8412670170696942895236) (lf 1004407179904008204) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 1925351) (lf 9445471634152094990350) (lf 1925351) (lf 1925351))) (node (node (lf 900803497552822404) (lf 3359031) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 130304812884139) (lf 109958679560220) (lf 130304812884139) (lf 130304812884139)) (node (lf 59928551661581) (lf 1062972119015325738) (lf 59928551661581) (lf 59928551661581)) (node (lf 7181262891) (lf 9445534696641506197540) (lf 7181262891) (lf 7181262891))) (node (node (lf 13892706439) (lf 3342697) (lf 13892706439) (lf 13892706439)) (node (lf 12148170917) (lf 100067101294636) (lf 12148170917) (lf 12148170917)) (node (lf 62128917192721) (lf 6936642379230459625480) (lf 62128917192721) (lf 62128917192721)) (node (lf 16443662515) (lf 9445795908718429044778) (lf 16443662515) (lf 16443662515))) (node (node (lf 10671546515) (lf 13087752250) (lf 10671546515) (lf 10671546515)) (node (lf 1548349) (lf 139651667968076) (lf 1548349) (lf 1548349)) (node (lf 14564368537) (lf 9445372553860781031436) (lf 14564368537) (lf 14564368537)) (lf 2072701))) (node (node (node (lf 2483134469) (lf 3326217) (lf 2483134469) (lf 2483134469)) (node (lf 88859811120682653817520134) (lf 112160387203096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 44535120437257) (lf 1071979316391034894) (lf 44535120437257) (lf 44535120437257)) (node (lf 7315693605) (lf 8560226076996030562318) (lf 7315693605) (lf 7315693605))) (node (node (lf 13624500363) (lf 3293509) (lf 13624500363) (lf 13624500363)) (node (lf 1368207) (lf 94568603549726) (lf 1368207) (lf 1368207)) (node (lf 130306960629957) (lf 1004417078730031164) (lf 130306960629957) (lf 130306960629957)) (node (lf 68727060930605) (lf 8707908128071660404772) (lf 68727060930605) (lf 68727060930605))) (node (node (lf 9731956877) (lf 3482023) (lf 9731956877) (lf 9731956877)) (node (lf 134702859460757) (lf 113261777895476) (lf 134702859460757) (lf 134702859460757)) (node (lf 1728659) (lf 8781397851398063046664) (lf 1728659) (lf 1728659)) (node (lf 112434676543674628493180980) (lf 8560145037491505184828) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 3959644179) (lf 16913031292) (lf 3959644179) (lf 3959644179)) (node (lf 139100906021045) (lf 16912449648) (lf 139100906021045) (lf 139100906021045)) (node (lf 1826971) (lf 9445471633052583362572) (lf 1826971) (lf 1826971)) (lf 141304224719037))) (node (node (node (lf 1006706695) (lf 3277077) (lf 1006706695) (lf 1006706695)) (node (lf 10994520700901422022666) (lf 86869471903772) (lf 10994520700901422022666) (lf 10994520700901422022666)) (node (lf 128107132035269) (lf 846766895469658148) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449944167) (lf 9002812830075578630164) (lf 7449944167) (lf 7449944167))) (node (node (lf 112709673787531) (lf 3490127) (lf 112709673787531) (lf 112709673787531)) (node (lf 63225878470707) (lf 1134993975838244894) (lf 63225878470707) (lf 63225878470707)) (node (lf 100948774286038799349235726) (lf 1044951125180874820) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 1135037413930401964) (lf 8560145025396877279270) (lf 1135037413930401964) (lf 1135037413930401964))) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (node (lf 9076653868811560468630) (lf 138550679928886) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 729171) (lf 8707709954294892953608) (lf 729171) (lf 729171)) (node (lf 8121147447) (lf 9445777904215524180028) (lf 8121147447) (lf 8121147447))) (node (node (lf 4228112399) (lf 918813493921382416) (lf 4228112399) (lf 4228112399)) (node (lf 12819325111) (lf 1144027563506401358) (lf 12819325111) (lf 12819325111)) (node (lf 8389369933) (lf 7010609501709550452748) (lf 8389369933) (lf 8389369933)) (lf 115457138711704186634616894))) (node (node (node (lf 22541666230281) (lf 3326247) (lf 22541666230281) (lf 22541666230281)) (node (lf 33538124898317) (lf 12214255644) (lf 33538124898317) (lf 33538124898317)) (node (lf 5302231115) (lf 950373881725190182) (lf 5302231115) (lf 5302231115)) (node (lf 66528037642281) (lf 6936723459416915230756) (lf 66528037642281) (lf 66528037642281))) (node (node (lf 9961593097067841052682) (lf 3318163) (lf 9961593097067841052682) (lf 9961593097067841052682)) (node (lf 8929043885775664726162) (lf 917544) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 44535523155985) (lf 1153052361456877678) (lf 44535523155985) (lf 44535523155985)) (node (lf 62129856946257) (lf 8707709972986590625834) (lf 62129856946257) (lf 62129856946257))) (node (node (lf 117108257235077) (lf 1597468) (lf 117108257235077) (lf 117108257235077)) (node (lf 103916399648939) (lf 9298113878533520130106) (lf 103916399648939) (lf 103916399648939)) (node (lf 1826967) (lf 9445669789237164769288) (lf 1826967) (lf 1826967)) (node (lf 13872528070710125199448) (lf 9003056050843736145988) (lf 13872528070710125199448) (lf 13872528070710125199448))) (node (node (lf 6509764625) (lf 138548129792016) (lf 6509764625) (lf 6509764625)) (node (lf 1613893) (lf 1044957718224109576) (lf 1613893) (lf 1613893)) (node (lf 8657838161) (lf 8707800028486463782924) (lf 8657838161) (lf 8657838161)) (lf 70927023841401))))) (node (node (node (node (node (lf 90117) (lf 70927023743073) (lf 90117) (lf 90117)) (node (lf 1351843) (lf 900799097828081680) (lf 1351843) (lf 1351843)) (node (lf 97926681115943859833552900) (lf 1004380791624548364) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 827459) (lf 9003056020057410568204) (lf 827459) (lf 827459))) (node (node (lf 79791760605864921497911300) (lf 3244331) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 59926403915789) (lf 13690830876) (lf 59926403915789) (lf 59926403915789)) (node (lf 15772262603) (lf 1153044111294464038) (lf 15772262603) (lf 15772262603)) (node (lf 108807751456828358694338600) (lf 9445480653445977653284) (lf 108807751456828358694338600) (lf 108807751456828358694338600))) (node (node (lf 113809185431691) (lf 3490145) (lf 113809185431691) (lf 113809185431691)) (node (lf 33538661834773) (lf 109957605818408) (lf 33538661834773) (lf 33538661834773)) (node (lf 53331750412305) (lf 7010393326728413020168) (lf 53331750412305) (lf 53331750412305)) (node (lf 62129722695761) (lf 9445588743135569625130) (lf 62129722695761) (lf 62129722695761))) (node (node (lf 954862087250813074) (lf 10603749406) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 105015911276699) (lf 13422559304) (lf 105015911276699) (lf 105015911276699)) (node (lf 6510288981) (lf 9445804897225986129928) (lf 6510288981) (lf 6510288981)) (node (lf 8255332411) (lf 8707908152260916215888) (lf 8255332411) (lf 8255332411)))) (node (node (node (lf 1335435) (lf 3252619) (lf 1335435) (lf 1335435)) (node (lf 125906229436549) (lf 6862900447727854010392) (lf 125906229436549) (lf 125906229436549)) (node (lf 4899528711) (lf 1071972719187050508) (lf 4899528711) (lf 4899528711)) (node (lf 1925315) (lf 8707628892800135020558) (lf 1925315) (lf 1925315))) (node (node (lf 2885787659) (lf 3244349) (lf 2885787659) (lf 2885787659)) (node (lf 15906349229) (lf 1135019264605519900) (lf 15906349229) (lf 15906349229)) (node (lf 100344827939109294114897932) (lf 1153037514493132842) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 16846282987) (lf 8707709969688055742500) (lf 16846282987) (lf 16846282987))) (node (node (lf 1140973581) (lf 3342701) (lf 1140973581) (lf 1140973581)) (node (lf 99517816152213) (lf 11543511084) (lf 99517816152213) (lf 99517816152213)) (node (lf 114912724066449) (lf 7010501413119470108680) (lf 114912724066449) (lf 114912724066449)) (node (lf 2007157) (lf 8707709977384637136946) (lf 2007157) (lf 2007157))) (node (node (lf 1253401) (lf 14228414548) (lf 1253401) (lf 1253401)) (node (lf 68723570860077) (lf 138552290541646) (lf 68723570860077) (lf 68723570860077)) (node (lf 680011) (lf 9445399575458545303564) (lf 680011) (lf 680011)) (lf 114852675792889672658419804))) (node (node (node (lf 9463472261) (lf 3326221) (lf 9463472261) (lf 9463472261)) (node (lf 127005875298439) (lf 10201530392) (lf 127005875298439) (lf 127005875298439)) (node (lf 99135164195684672269221896) (lf 950362885400789012) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 16443580645) (lf 6272631656766815633428) (lf 16443580645) (lf 16443580645))) (node (node (lf 24740957921293) (lf 3457353) (lf 24740957921293) (lf 24740957921293)) (node (lf 16040419495) (lf 109961766567966) (lf 16040419495) (lf 16040419495)) (node (lf 8117504253868195217548) (lf 1071979319478042684) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 110016824868412175078228012) (lf 9445804912619148918820) (lf 110016824868412175078228012) (lf 110016824868412175078228012))) (node (node (lf 114908697043081) (lf 3252619) (lf 114908697043081) (lf 114908697043081)) (node (lf 11437512784544503578646) (lf 900818889037381684) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 102762089264516544363790356) (lf 8560054936911655288840) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 139104664461493) (lf 8707746011679214305340) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 12550627467) (lf 83572547584016) (lf 12550627467) (lf 12550627467)) (node (lf 138551150198964) (lf 7600977402648716738632) (lf 138551150198964) (lf 138551150198964)) (node (lf 1663131) (lf 6567806579146423091212) (lf 1663131) (lf 1663131)) (lf 139104664395965))) (node (node (node (lf 10134560903) (lf 3178789) (lf 10134560903) (lf 10134560903)) (node (lf 12550774955) (lf 109955994943516) (lf 12550774955) (lf 12550774955)) (node (lf 128107668971721) (lf 950373881590972452) (lf 128107668971721) (lf 128107668971721)) (node (lf 15638257863) (lf 8707709960891962720276) (lf 15638257863) (lf 15638257863))) (node (node (lf 112711552835717) (lf 3473749) (lf 112711552835717) (lf 112711552835717)) (node (lf 92487031319405306755432466) (lf 12080021544) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 131405532717199) (lf 1044951125986181200) (lf 131405532717199) (lf 131405532717199)) (node (lf 13503521126143666995278) (lf 8781695105466144456742) (lf 13503521126143666995278) (lf 13503521126143666995278))) (node (node (lf 46731190542357) (lf 3408255) (lf 46731190542357) (lf 46731190542357)) (node (lf 1474712) (lf 116560715481146) (lf 1474712) (lf 1474712)) (node (lf 103367511432038938879508502) (lf 7674701293364533772296) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17114783975) (lf 9445831947411052724284) (lf 17114783975) (lf 17114783975))) (node (node (lf 999903581552427150) (lf 7600869285471334072336) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 140200551866527) (lf 950349690455752712) (lf 140200551866527) (lf 140200551866527)) (node (lf 16980353229) (lf 8781496932788888633356) (lf 16980353229) (lf 16980353229)) (lf 141304358985919)))) (node (node (node (node (lf 155659) (lf 70926621089889) (lf 155659) (lf 155659)) (node (lf 1351717) (lf 927820695592353808) (lf 1351717) (lf 1351717)) (node (lf 125908377215173) (lf 950350790235832332) (lf 125908377215173) (lf 125908377215173)) (node (lf 876611) (lf 9445804899425009385484) (lf 876611) (lf 876611))) (node (node (lf 110511187370119) (lf 3391789) (lf 110511187370119) (lf 110511187370119)) (node (lf 11611234469) (lf 917532) (lf 11611234469) (lf 11611234469)) (node (lf 15772246155) (lf 950363986388828202) (lf 15772246155) (lf 15772246155)) (node (lf 128108541542600) (lf 7674611236765148987428) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 10671497359) (lf 3228003) (lf 10671497359) (lf 10671497359)) (node (lf 64324987412501) (lf 139646433230888) (lf 64324987412501) (lf 64324987412501)) (node (lf 44535388905489) (lf 9445363544462503018504) (lf 44535388905489) (lf 44535388905489)) (node (lf 13577380161132323242064) (lf 8560226092389193351210) (lf 13577380161132323242064) (lf 13577380161132323242064))) (node (node (lf 3691192343) (lf 1335336) (lf 3691192343) (lf 3691192343)) (node (lf 138001260109995) (lf 139651399532616) (lf 138001260109995) (lf 138001260109995)) (node (lf 6510288969) (lf 6272532573176966791180) (lf 6510288969) (lf 6510288969)) (node (lf 16980598971) (lf 9445795929609149972560) (lf 16980598971) (lf 16980598971)))) (node (node (node (lf 7158066364012550996100) (lf 3326211) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 918817891967893528) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 15503843527) (lf 1153044109549633548) (lf 15503843527) (lf 15503843527)) (node (lf 8929278100447367282850) (lf 8560136005003482988558) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 10403029131) (lf 3244351) (lf 10403029131) (lf 10403029131)) (node (lf 130304812884109) (lf 138546787516444) (lf 130304812884109) (lf 130304812884109)) (node (lf 130305886871749) (lf 1062965522482430002) (lf 130305886871749) (lf 130305886871749)) (node (lf 15772246187) (lf 8560145024297365651492) (lf 15772246187) (lf 15772246187))) (node (node (lf 5435957263) (lf 3285391) (lf 5435957263) (lf 5435957263)) (node (lf 12685058197) (lf 139649520484396) (lf 12685058197) (lf 12685058197)) (node (lf 114912791167120) (lf 8781388844198808289288) (lf 114912791167120) (lf 114912791167120)) (node (lf 68727597867093) (lf 9445588747533616136242) (lf 68727597867093) (lf 68727597867093))) (node (node (lf 10268876937) (lf 1597536) (lf 10268876937) (lf 10268876937)) (node (lf 68723570810909) (lf 138552693194836) (lf 68723570810909) (lf 68723570810909)) (node (lf 1827037) (lf 6936714439023520940044) (lf 1827037) (lf 1827037)) (lf 114852675792886373586534460))) (node (node (node (lf 10000375941) (lf 3293455) (lf 10000375941) (lf 10000375941)) (node (lf 57727112241161) (lf 900803495874592792) (lf 57727112241161) (lf 57727112241161)) (node (lf 99135754527527676485861384) (lf 1062965520469164052) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 15906676933) (lf 9002749779680795328532) (lf 15906676933) (lf 15906676933))) (node (node (lf 80999653353768227677749252) (lf 3391821) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 1071961176328683662) (lf 10603986974) (lf 1071961176328683662) (lf 1071961176328683662)) (node (lf 8707854109071898083468) (lf 1153037515701092412) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 139104127590605) (lf 7010609516003201613862) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 1204243) (lf 3449251) (lf 1204243) (lf 1204243)) (node (lf 12282388631) (lf 102266795671606) (lf 12282388631) (lf 12282388631)) (node (lf 121510330671253) (lf 7674647250169005228040) (lf 121510330671253) (lf 121510330671253)) (node (lf 1135041812513980596) (lf 8707800054874742849596) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 4093878293) (lf 9663905808) (lf 4093878293) (lf 4093878293)) (node (lf 1564735) (lf 954873078608461896) (lf 1564735) (lf 1564735)) (node (lf 6510321749) (lf 8560054939110678544396) (lf 6510321749) (lf 6510321749)) (lf 9445872513900345000124))) (node (node (node (lf 13355835527) (lf 3309861) (lf 13355835527) (lf 13355835527)) (node (lf 12550758539) (lf 138546786926620) (lf 12550758539) (lf 12550758539)) (node (lf 8560262142083443769540) (lf 1062972118612672548) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 16577781927) (lf 8707800032884510294036) (lf 16577781927) (lf 16577781927))) (node (node (lf 918828891648401546) (lf 3408215) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 102816485367955) (lf 12482723880) (lf 102816485367955) (lf 102816485367955)) (node (lf 8781650092566125297806) (lf 1153044114113036368) (lf 8781650092566125297806) (lf 8781650092566125297806)) (node (lf 140203773452495) (lf 6936777505910978658346) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 83418980732527781374738436) (lf 79169333723152) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 33539064487979) (lf 138550948364346) (lf 33539064487979) (lf 33539064487979)) (node (lf 2023641) (lf 8707745983091911983112) (lf 2023641) (lf 2023641)) (node (lf 70926621139061) (lf 8707800055974254477374) (lf 70926621139061) (lf 70926621139061))) (node (node (lf 6509813789) (lf 109960827043856) (lf 6509813789) (lf 6509813789)) (node (lf 17114325151) (lf 950362884595482632) (lf 17114325151) (lf 17114325151)) (node (lf 1040479) (lf 8560145011103226118156) (lf 1040479) (lf 1040479)) (lf 140204578889919)))) (node (node (node (node (lf 1138821) (lf 17249059068) (lf 1138821) (lf 1138821)) (node (lf 55528894308389) (lf 1143993478645940240) (lf 55528894308389) (lf 55528894308389)) (node (lf 8412670172896167502018) (lf 950362884863918092) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 1990885) (lf 6936714440123032567822) (lf 1990885) (lf 1990885))) (node (node (lf 110511187435657) (lf 3277107) (lf 110511187435657) (lf 110511187435657)) (node (lf 103915460059301) (lf 918844280247222300) (lf 103915460059301) (lf 103915460059301)) (node (lf 44535388872717) (lf 1004417077522071594) (lf 44535388872717) (lf 44535388872717)) (node (lf 7449976939) (lf 9445498667844487168036) (lf 7449976939) (lf 7449976939))) (node (node (lf 113810124955787) (lf 3211625) (lf 113810124955787) (lf 113810124955787)) (node (lf 64324987297813) (lf 138546787581992) (lf 64324987297813) (lf 64324987297813)) (node (lf 62128917192777) (lf 8559928836122088685576) (lf 62128917192777) (lf 62128917192777)) (node (lf 7852679219) (lf 8707908131370195288106) (lf 7852679219) (lf 7852679219))) (node (node (lf 10671562903) (lf 12215148598) (lf 10671562903) (lf 10671562903)) (node (lf 9224227824150619963546) (lf 13691125836) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 5973286937) (lf 8559928838321111941132) (lf 5973286937) (lf 5973286937)) (node (lf 16846315707) (lf 9445831971600308535400) (lf 16846315707) (lf 16846315707)))) (node (node (node (lf 2483101701) (lf 3211529) (lf 2483101701) (lf 2483101701)) (node (lf 10846928731713944436742) (lf 102264782405656) (lf 10846928731713944436742) (lf 10846928731713944436742)) (node (lf 1646665) (lf 950362884998135822) (lf 1646665) (lf 1646665)) (node (lf 7047258149) (lf 7674701296663068655630) (lf 7047258149) (lf 7047258149))) (node (node (lf 11476787339) (lf 3195205) (lf 11476787339) (lf 11476787339)) (node (lf 1400975) (lf 927828389891735582) (lf 1400975) (lf 1400975)) (node (lf 130306155323589) (lf 1004407183125233724) (lf 130306155323589) (lf 130306155323589)) (node (lf 68726792478765) (lf 8560226089090658467876) (lf 68726792478765) (lf 68726792478765))) (node (node (lf 5435957257) (lf 3408241) (lf 5435957257) (lf 5435957257)) (node (lf 16443154581) (lf 102266661453876) (lf 16443154581) (lf 16443154581)) (node (lf 1745107) (lf 7010510420318724866056) (lf 1745107) (lf 1745107)) (node (lf 68727329169461) (lf 9445831941913494585394) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 2080612379) (lf 1335416) (lf 2080612379) (lf 2080612379)) (node (lf 95509714816837451367415836) (lf 16912449632) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 1810587) (lf 8560027917512914272268) (lf 1810587) (lf 1810587)) (lf 139105067245757))) (node (node (node (lf 13221666949) (lf 3522835) (lf 13221666949) (lf 13221666949)) (node (lf 1333122667058069512) (lf 927828389891653660) (lf 1333122667058069512) (lf 1333122667058069512)) (node (lf 128107132035271) (lf 1153044110086504468) (lf 128107132035271) (lf 128107132035271)) (node (lf 15369543845) (lf 8560054943508725055508) (lf 15369543845) (lf 15369543845))) (node (node (lf 81000834017453136196747268) (lf 3408207) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 32439284441139) (lf 139648580960286) (lf 32439284441139) (lf 32439284441139)) (node (lf 61028197556239) (lf 1099000917376532542) (lf 61028197556239) (lf 61028197556239)) (node (lf 1135037413930598604) (lf 8707709970787567370278) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 10403094675) (lf 3219847) (lf 10403094675) (lf 10403094675)) (node (lf 12282290327) (lf 12214599734) (lf 12282290327) (lf 12282290327)) (node (lf 9003002018649834406036) (lf 7231970428395444469768) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 1135041811574325428) (lf 8707908141265799938108) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 1302559) (lf 6862900443329807499280) (lf 1302559) (lf 1302559)) (node (lf 69823216672799) (lf 112157703012428) (lf 69823216672799) (lf 69823216672799)) (node (lf 6241820749) (lf 6936777489418304241676) (lf 6241820749) (lf 6241820749)) (lf 2089087))) (node (node (node (lf 1122313) (lf 3227943) (lf 1122313) (lf 1122313)) (node (lf 33538124898341) (lf 954857684640038940) (lf 33538124898341) (lf 33538124898341)) (node (lf 8560262142083443769480) (lf 1153044111160246308) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 66528037642343) (lf 9445804903823055896596) (lf 66528037642343) (lf 66528037642343))) (node (node (lf 43432789811215) (lf 3391835) (lf 43432789811215) (lf 43432789811215)) (node (lf 133602945163411) (lf 13825065000) (lf 133602945163411) (lf 133602945163411)) (node (lf 44535523156041) (lf 1099008065611399276) (lf 44535523156041) (lf 44535523156041)) (node (lf 1144045712696983758) (lf 7231970447087142141994) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 99516071190675) (lf 13087408144) (lf 99516071190675) (lf 99516071190675)) (node (lf 94905178124558541550600218) (lf 900822187572265018) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1728663) (lf 8707800026287440527368) (lf 1728663) (lf 1728663)) (node (lf 13872528070710259515480) (lf 9445669822222513602628) (lf 13872528070710259515480) (lf 13872528070710259515480))) (node (node (lf 1946361873) (lf 9664462864) (lf 1946361873) (lf 1946361873)) (node (lf 1614019) (lf 950373879711924232) (lf 1614019) (lf 1614019)) (node (lf 1826975) (lf 8560172032700990390284) (lf 1826975) (lf 1826975)) (lf 9445881518900173848766)))) (node (node (node (node (lf 1138823) (lf 3187075) (lf 1138823) (lf 1138823)) (node (lf 88255274378863047984037892) (lf 927825091356753944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 8412670172895966150788) (lf 950367282910494732) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 1990887) (lf 6936723447322287325198) (lf 1990887) (lf 1990887))) (node (node (lf 900803498022609030) (lf 3408183) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 12684992677) (lf 109959216431132) (lf 12684992677) (lf 12684992677)) (node (lf 100344827939109294114947140) (lf 1071972721200316458) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 16040960235) (lf 7010609514903689986084) (lf 16040960235) (lf 16040960235))) (node (node (lf 13892837519) (lf 3178861) (lf 13892837519) (lf 13892837519)) (node (lf 12148170901) (lf 102266124582956) (lf 12148170901) (lf 12148170901)) (node (lf 101553901283135817486237712) (lf 7674512142180183867400) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16846348531) (lf 9445804915917683802154) (lf 16846348531) (lf 16846348531))) (node (node (lf 12282159251) (lf 13423108168) (lf 12282159251) (lf 12282159251)) (node (lf 33539064504365) (lf 116562057658446) (lf 33539064504365) (lf 33539064504365)) (node (lf 14564270233) (lf 6051198665889813790732) (lf 14564270233) (lf 14564270233)) (lf 70926889558125))) (node (node (node (lf 4630618117) (lf 3178765) (lf 4630618117) (lf 4630618117)) (node (lf 10847144912192639614982) (lf 113259898847256) (lf 10847144912192639614982) (lf 10847144912192639614982)) (node (lf 48933166948361) (lf 1153044109683851278) (lf 48933166948361) (lf 48933166948361)) (node (lf 7852564549) (lf 8707800029585975410702) (lf 7852564549) (lf 7852564549))) (node (node (lf 7453250302387237781643) (lf 3342661) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 1958055) (lf 98966650126366) (lf 1958055) (lf 1958055)) (node (lf 121509793800333) (lf 1044951124644003900) (lf 121509793800333) (lf 121509793800333)) (node (lf 62129722466349) (lf 8781695104366632828964) (lf 62129722466349) (lf 62129722466349))) (node (node (lf 9731956873) (lf 3506545) (lf 9731956873) (lf 9731956873)) (node (lf 134702322458773) (lf 116560312827956) (lf 134702322458773) (lf 134702322458773)) (node (lf 1744981) (lf 9445480638052814864392) (lf 1744981) (lf 1744981)) (node (lf 112434676557187076642734132) (lf 8707718990081450033212) (lf 112434676557187076642734132) (lf 112434676557187076642734132))) (node (node (lf 10671579283) (lf 17047249022) (lf 10671579283) (lf 10671579283)) (node (lf 139100906021037) (lf 17046683760) (lf 139100906021037) (lf 139100906021037)) (node (lf 1728715) (lf 6936723446222775697420) (lf 1728715) (lf 1728715)) (lf 141304224653533))) (node (node (node (lf 2617319431) (lf 3293461) (lf 2617319431) (lf 2617319431)) (node (lf 10994736881380184383522) (lf 1144001175226662940) (lf 10994736881380184383522) (lf 10994736881380184383522)) (node (lf 114912455598217) (lf 950362886474530852) (lf 114912455598217) (lf 114912455598217)) (node (lf 7047274535) (lf 9445534687845413175316) (lf 7047274535) (lf 7047274535))) (node (node (lf 112711552835723) (lf 3211601) (lf 112711552835723) (lf 112711552835723)) (node (lf 63225610002451) (lf 86869472575518) (lf 63225610002451) (lf 63225610002451)) (node (lf 100949364644900102929465358) (lf 1062965523690389572) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 1135037413527748780) (lf 8560226090190170095654) (lf 1135037413527748780) (lf 1135037413527748780))) (node (node (lf 7748434236364146507923) (lf 3441021) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12282405017) (lf 139650191573046) (lf 12282405017) (lf 12282405017)) (node (lf 729159) (lf 8781496930589865377800) (lf 729159) (lf 729159)) (node (lf 7986896951) (lf 8781713131959281877052) (lf 7986896951) (lf 7986896951))) (node (node (lf 86441664369572064459407374) (lf 79172353720336) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 105015911309471) (lf 1144030862041153620) (lf 105015911309471) (lf 105015911309471)) (node (lf 6241755165) (lf 7231970430594467725324) (lf 6241755165) (lf 6241755165)) (lf 115457138711704186097745982))) (node (node (node (lf 40134926016521) (lf 3424553) (lf 40134926016521) (lf 40134926016521)) (node (lf 59927477723179) (lf 12482723868) (lf 59927477723179) (lf 59927477723179)) (node (lf 7181279307) (lf 1044957720237375526) (lf 7181279307) (lf 7181279307)) (node (lf 62129453998121) (lf 7010510435711887654948) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 9961593097067841052678) (lf 3375457) (lf 9961593097067841052678) (lf 9961593097067841052678)) (node (lf 8929061900174174208146) (lf 983080) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 53331750412361) (lf 1153055659186454644) (lf 53331750412361) (lf 53331750412361)) (node (lf 70926084202601) (lf 8781496949281563050026) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 117110136316053) (lf 109962102112284) (lf 117110136316053) (lf 117110136316053)) (node (lf 103916399648923) (lf 102262098362426) (lf 103916399648923) (lf 103916399648923)) (node (lf 2023623) (lf 8707908112678497615880) (lf 2023623) (lf 2023623)) (node (lf 2056315) (lf 9445777908613570691140) (lf 2056315) (lf 2056315))) (node (node (lf 303139) (lf 139647641436176) (lf 303139) (lf 303139)) (node (lf 46734412161093) (lf 1062965519663857672) (lf 46734412161093) (lf 46734412161093)) (node (lf 106390194929471084095537232) (lf 8781587004781436207116) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 70927023841393))))) (node (node (node (node (node (lf 155653) (lf 70926889590897) (lf 155653) (lf 155653)) (node (lf 1368227) (lf 7600977371862391160848) (lf 1368227) (lf 1368227)) (node (lf 117111747322053) (lf 950340894631034892) (lf 117111747322053) (lf 117111747322053)) (node (lf 876647) (lf 9445777877827245113356) (lf 876647) (lf 876647))) (node (node (lf 79791760605869319544422404) (lf 3260715) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 59927477723149) (lf 13825064988) (lf 59927477723149) (lf 59927477723149)) (node (lf 13758980235) (lf 950357389318963242) (lf 13758980235) (lf 13758980235)) (node (lf 128108541542600) (lf 6567806592340562624548) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 87420906365063) (lf 3514795) (lf 87420906365063) (lf 87420906365063)) (node (lf 64325524299827) (lf 109958679560232) (lf 64325524299827) (lf 64325524299827)) (node (lf 62127843434513) (lf 7231754255613330292744) (lf 62127843434513) (lf 62127843434513)) (node (lf 70926084186193) (lf 7674728333653995716650) (lf 70926084186193) (lf 70926084186193))) (node (node (lf 7822230218758660702340) (lf 13087522846) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 105015911211163) (lf 13422690376) (lf 105015911211163) (lf 105015911211163)) (node (lf 5973385289) (lf 9445831918823750402056) (lf 5973385289) (lf 5973385289)) (node (lf 17114833147) (lf 9003056057440805912656) (lf 17114833147) (lf 17114833147)))) (node (node (node (lf 1597579) (lf 3285391) (lf 1597579) (lf 1597579)) (node (lf 810742502000967812) (lf 86871619387416) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 13893181639) (lf 1071979316256817164) (lf 13893181639) (lf 13893181639)) (node (lf 1925283) (lf 9445534684546878291982) (lf 1925283) (lf 1925283))) (node (node (lf 2885804043) (lf 3277117) (lf 2885804043) (lf 2885804043)) (node (lf 15906218125) (lf 113257214492700) (lf 15906218125) (lf 15906218125)) (node (lf 114912724082885) (lf 1153044111562899498) (lf 114912724082885) (lf 114912724082885)) (node (lf 16040943819) (lf 8781496945983028166692) (lf 16040943819) (lf 16040943819))) (node (node (lf 44531361898509) (lf 3162479) (lf 44531361898509) (lf 44531361898509)) (node (lf 134702322573477) (lf 11543642156) (lf 134702322573477) (lf 134702322573477)) (node (lf 114912791199944) (lf 7231862342004387381256) (lf 114912791199944) (lf 114912791199944)) (node (lf 68727597867123) (lf 9002857882564526833714) (lf 68727597867123) (lf 68727597867123))) (node (node (lf 1677893641) (lf 786467) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860061) (lf 14227865684) (lf 68723570860061) (lf 68723570860061)) (node (lf 1007699) (lf 6125057699778824273932) (lf 1007699) (lf 1007699)) (lf 114852675792889672658419772))) (node (node (node (lf 10000343173) (lf 3162383) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 138548666662936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 99135754491495030974873608) (lf 1004407180440879124) (lf 99135754491495030974873608) (lf 99135754491495030974873608)) (node (lf 15638241477) (lf 6567779561946705330196) (lf 15638241477) (lf 15638241477))) (node (node (lf 42333143965709) (lf 3490121) (lf 42333143965709) (lf 42333143965709)) (node (lf 16040583339) (lf 112160789856286) (lf 16040583339) (lf 16040583339)) (node (lf 8707800064226900869260) (lf 1098994320172548156) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 139104127639757) (lf 9445831934216913190948) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 14026940557) (lf 3375481) (lf 14026940557) (lf 14026940557)) (node (lf 11437512784544503480342) (lf 900818889574252596) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 102762974726248130400632852) (lf 8707628889501600137224) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 139104664330421) (lf 8781532987974186729532) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 837756402512576650) (lf 7526956208386795044880) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 138551150198956) (lf 918844281589432392) (lf 138551150198956) (lf 138551150198956)) (node (lf 2056347) (lf 6936741460621285212172) (lf 2056347) (lf 2056347)) (lf 139104127525053))) (node (node (node (lf 11208302727) (lf 3195173) (lf 11208302727) (lf 11208302727)) (node (lf 11611234443) (lf 112155286634524) (lf 11611234443) (lf 11611234443)) (node (lf 119311039013001) (lf 1004417077119418404) (lf 119311039013001) (lf 119311039013001)) (node (lf 15638257831) (lf 9002857866071852417044) (lf 15638257831) (lf 15638257831))) (node (node (lf 774698310208405636) (lf 3490133) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 102816619602099) (lf 900818886352863272) (lf 102816619602099) (lf 102816619602099)) (node (lf 131405532684431) (lf 1062965524495695952) (lf 131405532684431) (lf 131405532684431)) (node (lf 13503584176538450182222) (lf 9445777892120896274470) (lf 13503584176538450182222) (lf 13503584176538450182222))) (node (node (lf 46731190509573) (lf 3441023) (lf 46731190509573) (lf 46731190509573)) (node (lf 1531963) (lf 12483035194) (lf 1531963) (lf 1531963)) (node (lf 1777875) (lf 8560145008904202862600) (lf 1777875) (lf 1777875)) (node (lf 17114783927) (lf 7674728344649111994430) (lf 17114783927) (lf 17114783927))) (node (node (lf 8191210140077751713934) (lf 100065222246416) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 12819292319) (lf 1004392885984198664) (lf 12819292319) (lf 12819292319)) (node (lf 138553297895628) (lf 9002857861673805905932) (lf 138553297895628) (lf 138553297895628)) (lf 141304358953199)))) (node (node (node (node (lf 548883) (lf 17249059068) (lf 548883) (lf 548883)) (node (lf 29140078370853) (lf 79172354179088) (lf 29140078370853) (lf 29140078370853)) (node (lf 117111478853765) (lf 1004393985764278284) (lf 117111478853765) (lf 117111478853765)) (node (lf 106994141370981130044981282) (lf 9445831921022773657612) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 84122371432581) (lf 3162419) (lf 84122371432581) (lf 84122371432581)) (node (lf 12684992683) (lf 983068) (lf 12684992683) (lf 12684992683)) (node (lf 8634004080183119200394) (lf 1004407181917274154) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 15638249672) (lf 8560054952304818077732) (lf 15638249672) (lf 15638249672))) (node (node (lf 113810124972175) (lf 3309923) (lf 113810124972175) (lf 113810124972175)) (node (lf 33538661720085) (lf 8053981224) (lf 33538661720085) (lf 33538661720085)) (node (lf 62128917192781) (lf 6936615357632695353352) (lf 62128917192781) (lf 62128917192781)) (node (lf 13577380161132323209296) (lf 8707800044979138199594) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 3691175955) (lf 1597480) (lf 3691175955) (lf 3691175955)) (node (lf 7010609527555859234970) (lf 113263388508236) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 8120967257) (lf 6936615359831718608908) (lf 8120967257) (lf 8120967257)) (node (lf 17114816755) (lf 9445804936808404729936) (lf 17114816755) (lf 17114816755)))) (node (node (node (lf 1089541) (lf 3350935) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 83570400231448) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 13893165191) (lf 1004392886386851854) (lf 13893165191) (lf 13893165191)) (node (lf 1876069) (lf 8707709957593427836942) (lf 1876069) (lf 1876069))) (node (node (lf 11476770955) (lf 3350935) (lf 11476770955) (lf 11476770955)) (node (lf 8707709974640019669132) (lf 138546787581980) (lf 8707709974640019669132) (lf 8707709974640019669132)) (node (lf 112713566560397) (lf 1098994319501459506) (lf 112713566560397) (lf 112713566560397)) (node (lf 9224444023324234301610) (lf 8707718976887310499876) (lf 9224444023324234301610) (lf 9224444023324234301610))) (node (node (lf 1140957193) (lf 3309935) (lf 1140957193) (lf 1140957193)) (node (lf 16443220149) (lf 900814490990870572) (lf 16443220149) (lf 16443220149)) (node (lf 114912656949392) (lf 9445471630853560107016) (lf 114912656949392) (lf 114912656949392)) (node (lf 68727597867061) (lf 9445669812326908952626) (lf 68727597867061) (lf 68727597867061))) (node (node (lf 14563877013) (lf 1335408) (lf 14563877013) (lf 14563877013)) (node (lf 68723570745373) (lf 139652204838996) (lf 68723570745373) (lf 68723570745373)) (node (lf 1810643) (lf 7010501415318493364236) (lf 1810643) (lf 1810643)) (lf 141304224768245))) (node (node (node (lf 11074117765) (lf 3326223) (lf 11074117765) (lf 11074117765)) (node (lf 57727112224777) (lf 918817893310365720) (lf 57727112224777) (lf 57727112224777)) (node (lf 114912455614661) (lf 1071972719723921428) (lf 114912455614661) (lf 114912455614661)) (node (lf 15906676901) (lf 9445471637450629873684) (lf 15906676901) (lf 15906676901))) (node (node (lf 81000833945388945089052676) (lf 3440973) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 1417361) (lf 10604118046) (lf 1417361) (lf 1417361)) (node (lf 1695823) (lf 1153044112770859068) (lf 1695823) (lf 1695823)) (node (lf 139104127590573) (lf 7231970444888118886438) (lf 139104127590573) (lf 139104127590573))) (node (node (lf 3422724115) (lf 3473785) (lf 3422724115) (lf 3422724115)) (node (lf 16577388723) (lf 109963377180726) (lf 16577388723) (lf 16577388723)) (node (lf 134704470204565) (lf 8560090965708674318344) (lf 134704470204565) (lf 134704470204565)) (node (lf 1135041812513849524) (lf 8781587031169715273788) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 4093878285) (lf 918813493921284112) (lf 4093878285) (lf 4093878285)) (node (lf 34638576148511) (lf 109958679756872) (lf 34638576148511) (lf 34638576148511)) (node (lf 6510321741) (lf 8707628891700623392780) (lf 6510321741) (lf 6510321741)) (lf 9445872513899808129212))) (node (node (node (lf 11208417415) (lf 3326245) (lf 11208417415) (lf 11208417415)) (node (lf 15772115115) (lf 810742494416699420) (lf 15772115115) (lf 15772115115)) (node (lf 7969930299079227113608) (lf 1071972720797663268) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 15503777959) (lf 9445669795834234535956) (lf 15503777959) (lf 15503777959))) (node (node (lf 918828891447050372) (lf 3424599) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 133602810945683) (lf 102261024309288) (lf 133602810945683) (lf 133602810945683)) (node (lf 8781650092566125265038) (lf 1062977069569114216) (lf 8781650092566125265038) (lf 8781650092566125265038)) (node (lf 17114718439) (lf 8707664936990316838954) (lf 17114718439) (lf 17114718439))) (node (node (lf 83418980840614172431630340) (lf 711647910458277904) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 67624059232299) (lf 139650460008506) (lf 67624059232299) (lf 67624059232299)) (node (lf 1777815) (lf 9002893888271801679880) (lf 1777815) (lf 1777815)) (node (lf 70926621122665) (lf 8781587032269226901566) (lf 70926621122665) (lf 70926621122665))) (node (node (lf 2080579601) (lf 112159850332176) (lf 2080579601) (lf 2080579601)) (node (lf 1144019321196298398) (lf 1004406080123928584) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 778271) (lf 8707718963693170966540) (lf 778271) (lf 778271)) (lf 9445881521099734106334)))) (node (node (node (node (lf 1204357) (lf 2105598) (lf 1204357) (lf 1204357)) (node (lf 55528088969221) (lf 774702701744455704) (lf 55528088969221) (lf 55528088969221)) (node (lf 7822338331541218279556) (lf 1004406080392364044) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 1876163) (lf 7674584203072756809742) (lf 1876163) (lf 1876163))) (node (node (lf 684626317392527492) (lf 3309875) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 95119232770189) (lf 927851479636181020) (lf 95119232770189) (lf 95119232770189)) (node (lf 59928820162573) (lf 1044951123436044330) (lf 59928820162573) (lf 59928820162573)) (node (lf 7315742763) (lf 6936777502612443775012) (lf 7315742763) (lf 7315742763))) (node (node (lf 10671480967) (lf 3228009) (lf 10671480967) (lf 10671480967)) (node (lf 11363716799950764670996) (lf 98967589650476) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 53331750363153) (lf 9445372551661757775880) (lf 53331750363153) (lf 53331750363153)) (node (lf 16577896691) (lf 9003056036550084984874) (lf 16577896691) (lf 16577896691))) (node (node (lf 10268893319) (lf 13087719478) (lf 10268893319) (lf 10268893319)) (node (lf 9224218816401005428890) (lf 13691191372) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 8120901657) (lf 8707502790911056789516) (lf 8120901657) (lf 8120901657)) (node (lf 16846250171) (lf 9445804952201567518828) (lf 16846250171) (lf 16846250171)))) (node (node (node (lf 4630585349) (lf 3227913) (lf 4630585349) (lf 4630585349)) (node (lf 10847144912192706764834) (lf 837753100017549336) (lf 10847144912192706764834) (lf 10847144912192706764834)) (node (lf 40136939708425) (lf 1004406080526581774) (lf 40136939708425) (lf 40136939708425)) (node (lf 7852630117) (lf 9445588727742406836238) (lf 7852630117) (lf 7852630117))) (node (node (lf 13624270987) (lf 3227973) (lf 13624270987) (lf 13624270987)) (node (lf 1958059) (lf 86868935114782) (lf 1958059) (lf 1958059)) (node (lf 114912724033677) (lf 950367286131720252) (lf 114912724033677) (lf 114912724033677)) (node (lf 62129722662989) (lf 8707800041680603316260) (lf 62129722662989) (lf 62129722662989))) (node (node (lf 10035389073414974177288) (lf 3441009) (lf 10035389073414974177288) (lf 10035389073414974177288)) (node (lf 103915996881045) (lf 109963242962996) (lf 103915996881045) (lf 103915996881045)) (node (lf 1728707) (lf 7674593206973476683784) (lf 1728707) (lf 1728707)) (node (lf 112434676557187077582389300) (lf 7231979464182001549372) (lf 112434676557187077582389300) (lf 112434676557187077582389300))) (node (node (lf 1946378259) (lf 1597560) (lf 1946378259) (lf 1946378259)) (node (lf 11658900734476825231388) (lf 17046683744) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1827019) (lf 8707601870102859120652) (lf 1827019) (lf 1827019)) (lf 139105067180221))) (node (node (node (lf 13221798021) (lf 3178773) (lf 13221798021) (lf 13221798021)) (node (lf 1400875) (lf 954849988058529820) (lf 1400875) (lf 1400875)) (node (lf 114912455614601) (lf 1004393987374891044) (lf 114912455614601) (lf 114912455614601)) (node (lf 9003074085041038983332) (lf 9445498659048394145812) (lf 9003074085041038983332) (lf 9003074085041038983332))) (node (node (lf 81000834017453136398098436) (lf 3440975) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 63225610018867) (lf 900806794409476126) (lf 63225610018867) (lf 63225610018867)) (node (lf 61028197523471) (lf 1153044112905076798) (lf 61028197523471) (lf 61028197523471)) (node (lf 1135037413930598572) (lf 8781496947082539794470) (lf 1135037413930598572) (lf 1135037413930598572))) (node (node (lf 12013707411) (lf 3375485) (lf 12013707411) (lf 12013707411)) (node (lf 16577388711) (lf 12214730806) (lf 16577388711) (lf 16577388711)) (node (lf 9002984002601856041108) (lf 7674692286165279014920) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 2023543) (lf 8781695117560772362300) (lf 2023543) (lf 2023543))) (node (node (lf 2080595983) (lf 86871082516496) (lf 2080595983) (lf 2080595983)) (node (lf 1432179320012849182) (lf 954876377143345230) (lf 1432179320012849182) (lf 1432179320012849182)) (node (lf 8389369941) (lf 8560090967907697573900) (lf 8389369941) (lf 8389369941)) (lf 70927023726655))) (node (node (node (lf 40134925950983) (lf 3260711) (lf 40134925950983) (lf 40134925950983)) (node (lf 24741897609229) (lf 94565516541980) (lf 24741897609229) (lf 24741897609229)) (node (lf 8560262142083443753096) (lf 950352991003951142) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 66528037642341) (lf 9445831925420820168724) (lf 66528037642341) (lf 66528037642341))) (node (node (lf 9961376916589078724614) (lf 3440987) (lf 9961376916589078724614) (lf 9961376916589078724614)) (node (lf 6863008549520194945170) (lf 14227767336) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 53331750412365) (lf 1099008066416705644) (lf 53331750412365) (lf 53331750412365)) (node (lf 62129856946281) (lf 7674692304856976687146) (lf 62129856946281) (lf 62129856946281))) (node (node (lf 117108257235091) (lf 79171280199696) (lf 117108257235091) (lf 117108257235091)) (node (lf 105016045559987) (lf 927843784262795322) (lf 105016045559987) (lf 105016045559987)) (node (lf 1827015) (lf 8781587002582412951560) (lf 1827015) (lf 1827015)) (node (lf 13872496543863466164312) (lf 8707908145663846449220) (lf 13872496543863466164312) (lf 13872496543863466164312))) (node (node (lf 6509797401) (lf 9664593936) (lf 6509797401) (lf 6509797401)) (node (lf 1630403) (lf 936823495659749384) (lf 1630403) (lf 1630403)) (node (lf 8657838173) (lf 9445615748240659480588) (lf 8657838173) (lf 8657838173)) (lf 9408965512754617893054)))) (node (node (node (node (lf 1204359) (lf 3195139) (lf 1204359) (lf 1204359)) (node (lf 88255274414891845003001860) (lf 954846689523630104) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 1630279) (lf 950373879980359692) (lf 1630279) (lf 1630279)) (node (lf 1892547) (lf 7674593210272011567118) (lf 1892547) (lf 1892547))) (node (node (lf 900803498022609028) (lf 3359035) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 11611185293) (lf 927853678659469340) (lf 11611185293) (lf 11611185293)) (node (lf 100344237589254090412032012) (lf 1071979318270083114) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 16846266603) (lf 7231970443788607258660) (lf 16846266603) (lf 16846266603))) (node (node (lf 7600770206283894702214) (lf 3195245) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 16443154611) (lf 109962706092076) (lf 16443154611) (lf 16443154611)) (node (lf 114912858317001) (lf 9445399573259522048008) (lf 114912858317001) (lf 114912858317001)) (node (lf 16577880243) (lf 9445831937515448074282) (lf 16577880243) (lf 16577880243))) (node (node (lf 10671546503) (lf 13423370312) (lf 10671546503) (lf 10671546503)) (node (lf 33539064504349) (lf 13825212494) (lf 33539064504349) (lf 33539064504349)) (node (lf 761939) (lf 6936642381429482881036) (lf 761939) (lf 761939)) (lf 70926889558077))) (node (node (node (lf 2483200005) (lf 3195149) (lf 2483200005) (lf 2483200005)) (node (lf 12282290311) (lf 116558433779736) (lf 12282290311) (lf 12282290311)) (node (lf 57729259970569) (lf 950349691261059092) (lf 57729259970569) (lf 57729259970569)) (node (lf 7852564517) (lf 8781587005880947834894) (lf 7852564517) (lf 7852564517))) (node (node (lf 1155085) (lf 3375433) (lf 1155085) (lf 1155085)) (node (lf 1564815) (lf 100066161770526) (lf 1564815) (lf 1564815)) (node (lf 130305886822541) (lf 1044957721713770556) (lf 130305886822541) (lf 130305886822541)) (node (lf 68726792233005) (lf 9445777891021384646692) (lf 68726792233005) (lf 68726792233005))) (node (node (lf 114908697059465) (lf 3178869) (lf 114908697059465) (lf 114908697059465)) (node (lf 9002857884217955877012) (lf 12080382004) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 64327672045589) (lf 6936741458422261956616) (lf 64327672045589) (lf 64327672045589)) (node (lf 139104664576213) (lf 9445588753031174275132) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 10671579275) (lf 116559172075604) (lf 10671579275) (lf 10671579275)) (node (lf 139100905971885) (lf 16912449656) (lf 139100905971885) (lf 139100905971885)) (node (lf 2056403) (lf 7674593209172499939340) (lf 2056403) (lf 2056403)) (lf 141304224653501))) (node (node (node (lf 2617368583) (lf 3326229) (lf 2617368583) (lf 2617368583)) (node (lf 10994736873683535806474) (lf 98959536488476) (lf 10994736873683535806474) (lf 10994736873683535806474)) (node (lf 128107668906181) (lf 846766896274964516) (lf 128107668906181) (lf 128107668906181)) (node (lf 7449927719) (lf 7231970434992514236436) (lf 7449927719) (lf 7449927719))) (node (node (lf 95117487743109) (lf 3244369) (lf 95117487743109) (lf 95117487743109)) (node (lf 92484965266054652776169490) (lf 1144001175227334686) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 100949364644900102929432590) (lf 1098994320709419076) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 1957999) (lf 8707800042780114944038) (lf 1957999) (lf 1957999))) (node (node (lf 1220629) (lf 3506557) (lf 1220629) (lf 1220629)) (node (lf 1491124) (lf 109963645616186) (lf 1491124) (lf 1491124)) (node (lf 974937) (lf 9002857859474782650376) (lf 974937) (lf 974937)) (node (lf 8523800631) (lf 9003074060844199149628) (lf 8523800631) (lf 8523800631))) (node (node (lf 999886538786652302) (lf 1134986279256391696) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 140200551866551) (lf 950336496316022792) (lf 140200551866551) (lf 140200551866551)) (node (lf 8389369885) (lf 7674692288364302270476) (lf 8389369885) (lf 8389369885)) (lf 115457138711701987074490430))) (node (node (node (lf 40134926082057) (lf 3457321) (lf 40134926082057) (lf 40134926082057)) (node (lf 59926403964941) (lf 918836583665713180) (lf 59926403964941) (lf 59926403964941)) (node (lf 5167996939) (lf 1062965521677123622) (lf 5167996939) (lf 5167996939)) (node (lf 66527500509225) (lf 7674593222366639472676) (lf 66527500509225) (lf 66527500509225))) (node (node (lf 9961593097067773902854) (lf 3408225) (lf 9961593097067773902854) (lf 9961593097067773902854)) (node (lf 8929061901273685835922) (lf 16912449576) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 62127843434569) (lf 1153055659991761012) (lf 62127843434569) (lf 62127843434569)) (node (lf 62129856913489) (lf 9002857878166480322602) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 117110136283269) (lf 112155286593564) (lf 117110136283269) (lf 117110136283269)) (node (lf 138001394393267) (lf 112163608428616) (lf 138001394393267) (lf 138001394393267)) (node (lf 1630359) (lf 8781695088973470040072) (lf 1630359) (lf 1630359)) (node (lf 8523849851) (lf 8781713136357328388164) (lf 8523849851) (lf 8523849851))) (node (node (lf 319523) (lf 7527172381168909221904) (lf 319523) (lf 319523)) (node (lf 55530505183301) (lf 1071972718918615048) (lf 55530505183301) (lf 55530505183301)) (node (lf 843877) (lf 9445669791436188024844) (lf 843877) (lf 843877)) (lf 70927023841377))))) (node (node (node (node (node (lf 548869) (lf 70926889590881) (lf 548869) (lf 548869)) (node (lf 1400995) (lf 918813495263854608) (lf 1400995) (lf 1400995)) (node (lf 125907840344261) (lf 950349690724188172) (lf 125907840344261) (lf 125907840344261)) (node (lf 942183) (lf 8781713105571002810380) (lf 942183) (lf 942183))) (node (node (lf 84122371432583) (lf 3309867) (lf 84122371432583) (lf 84122371432583)) (node (lf 11068532865973856059428) (lf 14227767324) (lf 11068532865973856059428) (lf 11068532865973856059428)) (node (lf 15772278987) (lf 950362886877184042) (lf 15772278987) (lf 15772278987)) (node (lf 15638249700) (lf 6936741473815424745508) (lf 15638249700) (lf 15638249700))) (node (node (lf 9731956871) (lf 3162467) (lf 9731956871) (lf 9731956871)) (node (lf 29140480991253) (lf 113256140750888) (lf 29140480991253) (lf 29140480991253)) (node (lf 53331750395977) (lf 7674476113383164837896) (lf 53331750395977) (lf 53331750395977)) (node (lf 70926084153425) (lf 8560172049193664806954) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 954862087049461892) (lf 900809546275553310) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 138001528610987) (lf 13422755912) (lf 138001528610987) (lf 138001528610987)) (node (lf 8120901717) (lf 6051171644292049518604) (lf 8120901717) (lf 8120901717)) (node (lf 16980599027) (lf 9445777915210640457808) (lf 16980599027) (lf 16980599027)))) (node (node (node (lf 1335443) (lf 3293443) (lf 1335443) (lf 1335443)) (node (lf 1026919682631049378) (lf 7526983234382605828120) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 15503794375) (lf 1098994316951322636) (lf 15503794375) (lf 15503794375)) (node (lf 1990851) (lf 7231970431693979353102) (lf 1990851) (lf 1990851))) (node (node (lf 5033517067) (lf 3309885) (lf 5033517067) (lf 5033517067)) (node (lf 103915460010125) (lf 116554675683356) (lf 103915460010125) (lf 103915460010125)) (node (lf 130306155323595) (lf 950362887414054962) (lf 130306155323595) (lf 130306155323595)) (node (lf 16040943787) (lf 9002857874867945439268) (lf 16040943787) (lf 16040943787))) (node (node (lf 1140973577) (lf 3211631) (lf 1140973577) (lf 1140973577)) (node (lf 134702322573461) (lf 11543707692) (lf 134702322573461) (lf 134702322573461)) (node (lf 941365585509941392) (lf 7674584199774221926408) (lf 941365585509941392) (lf 941365585509941392)) (node (lf 66528306159701) (lf 9445579740334361378866) (lf 66528306159701) (lf 66528306159701))) (node (node (lf 10268893333) (lf 1335392) (lf 10268893333) (lf 10268893333)) (node (lf 33538661785629) (lf 14227996756) (lf 33538661785629) (lf 33538661785629)) (node (lf 1007691) (lf 6272631652368769122316) (lf 1007691) (lf 1007691)) (lf 114852675792889672658288700))) (node (node (node (lf 11074084997) (lf 3211535) (lf 11074084997) (lf 11074084997)) (node (lf 22542605918217) (lf 139648178307096) (lf 22542605918217) (lf 22542605918217)) (node (lf 99135754527523827993837576) (lf 950367283447365652) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 15638241445) (lf 6936714443421567451156) (lf 15638241445) (lf 15638241445))) (node (node (lf 42333143932933) (lf 3244363) (lf 42333143932933) (lf 42333143932933)) (node (lf 16040386703) (lf 113260301500446) (lf 16040386703) (lf 16040386703)) (node (lf 8707854109071898132620) (lf 1099000917242314812) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 139104127639725) (lf 6936741474914936373286) (lf 139104127639725) (lf 139104127639725))) (node (node (lf 14026940553) (lf 3408249) (lf 14026940553) (lf 14026940553)) (node (lf 12819292339) (lf 7822338320538517733428) (lf 12819292339) (lf 12819292339)) (node (lf 134704738771141) (lf 9445498652451324379144) (lf 134704738771141) (lf 134704738771141)) (node (lf 134705544077493) (lf 9445615774628938547260) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 33537051025421) (lf 79167521783824) (lf 33537051025421) (lf 33537051025421)) (node (lf 1135011022429913260) (lf 918844282663174216) (lf 1135011022429913260) (lf 1135011022429913260)) (node (lf 9224371956932425629850) (lf 7010528436916257636364) (lf 9224371956932425629850) (lf 9224371956932425629850)) (lf 9445872513900345131228))) (node (node (node (lf 13355786375) (lf 3227941) (lf 13355786375) (lf 13355786375)) (node (lf 15772000427) (lf 116553870016540) (lf 15772000427) (lf 15772000427)) (node (lf 128107132035209) (lf 1044951123033391140) (lf 128107132035209) (lf 128107132035209)) (node (lf 16040911047) (lf 9445579723841686962196) (lf 16040911047) (lf 16040911047))) (node (node (lf 918813498284261508) (lf 3539285) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 100617462112403) (lf 98963563118632) (lf 100617462112403) (lf 100617462112403)) (node (lf 8781650092566125297862) (lf 1071972723750453328) (lf 8781650092566125297862) (lf 8781650092566125297862)) (node (lf 140203773485263) (lf 9445795906519405789222) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 46732801187861) (lf 3473791) (lf 46732801187861) (lf 46732801187861)) (node (lf 34638710399027) (lf 12483166266) (lf 34638710399027) (lf 34638710399027)) (node (lf 1827033) (lf 9445588724443871952904) (lf 1827033) (lf 1827033)) (node (lf 16577781943) (lf 8560172060188781084734) (lf 16577781943) (lf 16577781943))) (node (node (lf 2080612377) (lf 102264245534736) (lf 2080612377) (lf 2080612377)) (node (lf 17114325175) (lf 1004393985495842824) (lf 17114325175) (lf 17114325175)) (node (lf 794719) (lf 9445579719443640451084) (lf 794719) (lf 794719)) (lf 141304358953151)))) (node (node (node (node (lf 77978150488493595035746308) (lf 17249059068) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 24741763391493) (lf 79172891181072) (lf 24741763391493) (lf 24741763391493)) (node (lf 125908377247941) (lf 950352989259120652) (lf 125908377247941) (lf 125908377247941)) (node (lf 1892581) (lf 9445399576558056931342) (lf 1892581) (lf 1892581))) (node (node (lf 110510650499205) (lf 3195187) (lf 110510650499205) (lf 110510650499205)) (node (lf 11611234445) (lf 16912449564) (lf 11611234445) (lf 11611234445)) (node (lf 1679437) (lf 950367284923760682) (lf 1679437) (lf 1679437)) (node (lf 15638233288) (lf 8707628904894762926116) (lf 15638233288) (lf 15638233288))) (node (node (lf 13892722831) (lf 3342691) (lf 13892722831) (lf 13892722831)) (node (lf 64325524299813) (lf 138546787516456) (lf 64325524299813) (lf 64325524299813)) (node (lf 53331750395921) (lf 7010402333927667777544) (lf 53331750395921) (lf 53331750395921)) (node (lf 13577380161132188991568) (lf 8781587021274110623786) (lf 13577380161132188991568) (lf 13577380161132188991568))) (node (node (lf 3691241495) (lf 12080930868) (lf 3691241495) (lf 3691241495)) (node (lf 9224227824150620029098) (lf 116561923440716) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 6510288921) (lf 7010402336126691033100) (lf 6510288921) (lf 6510288921)) (node (lf 17114816747) (lf 9445831958406169002064) (lf 17114816747) (lf 17114816747)))) (node (node (node (lf 872488965) (lf 3514795) (lf 872488965) (lf 872488965)) (node (lf 1368103) (lf 94568200896536) (lf 1368103) (lf 1368103)) (node (lf 15503777927) (lf 950352989393338382) (lf 15503777927) (lf 15503777927)) (node (lf 7315726437) (lf 8781496933888400261134) (lf 7315726437) (lf 7315726437))) (node (node (lf 13624254603) (lf 3547567) (lf 13624254603) (lf 13624254603)) (node (lf 1400999) (lf 10603528222) (lf 1400999) (lf 1400999)) (node (lf 130305886871693) (lf 1153037515030003762) (lf 130305886871693) (lf 130305886871693)) (node (lf 1941613) (lf 9445588739837034741796) (lf 1941613) (lf 1941613))) (node (node (lf 44531361882121) (lf 3342703) (lf 44531361882121) (lf 44531361882121)) (node (lf 12148056213) (lf 900814491527741484) (lf 12148056213) (lf 12148056213)) (node (lf 696403) (lf 6567788562548890320904) (lf 696403) (lf 696403)) (node (lf 66528306045013) (lf 9445777898717966041138) (lf 66528306045013) (lf 66528306045013))) (node (node (lf 14563877001) (lf 917571) (lf 14563877001) (lf 14563877001)) (node (lf 11658617006051033448476) (lf 917600) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 1810635) (lf 7231862344203410636812) (lf 1810635) (lf 1810635)) (lf 141304224768237))) (node (node (node (lf 13221601413) (lf 3457297) (lf 13221601413) (lf 13221601413)) (node (lf 1333122667058085924) (lf 10603446300) (lf 1333122667058085924) (lf 1333122667058085924)) (node (lf 128106595147973) (lf 1098994317488193556) (lf 128106595147973) (lf 128106595147973)) (node (lf 16443547845) (lf 8560036929110215540756) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017446539126980612) (lf 3457357) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 1409168) (lf 10604183582) (lf 1409168) (lf 1409168)) (node (lf 44535523139599) (lf 1062972120357503038) (lf 44535523139599) (lf 44535523139599)) (node (lf 130307497500845) (lf 7674692302657953431590) (lf 130307497500845) (lf 130307497500845))) (node (node (lf 82814444134824463330082835) (lf 3506553) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (node (lf 12819292327) (lf 113261912113206) (lf 12819292327) (lf 12819292327)) (node (lf 9003002018649834406084) (lf 9445534681248343408648) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 1103514964915290292) (lf 9002947960054632546364) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 33537050976269) (lf 79172353622032) (lf 33537050976269) (lf 33537050976269)) (node (lf 69823216705591) (lf 927853679867445324) (lf 69823216705591) (lf 69823216705591)) (node (lf 8389402717) (lf 8781415867995595816972) (lf 8389402717) (lf 8389402717)) (lf 9335178535360133824700))) (node (node (node (lf 13356032135) (lf 3162407) (lf 13356032135) (lf 13356032135)) (node (lf 8633913990596238000266) (lf 11543085084) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8560226109437932765320) (lf 1071979317867429924) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 9076870068535266164902) (lf 9445777882225291624468) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 918828891648401540) (lf 3473751) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 102816619585683) (lf 13422362664) (lf 102816619585683) (lf 102816619585683)) (node (lf 8781650092016033906830) (lf 1153049062921994344) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16040911055) (lf 9445534699940041080874) (lf 16040911055) (lf 16040911055))) (node (node (lf 83418980840616371454885892) (lf 89619861667856) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 34638576115755) (lf 7600959380553625829434) (lf 34638576115755) (lf 34638576115755)) (node (lf 1728711) (lf 9445615746041636225032) (lf 1728711) (lf 1728711)) (node (lf 113643749955258445950943320) (lf 8560226106682844512324) (lf 113643749955258445950943320) (lf 113643749955258445950943320))) (node (node (lf 6509813785) (lf 113259361976336) (lf 6509813785) (lf 6509813785)) (node (lf 565315) (lf 950367282642059272) (lf 565315) (lf 565315)) (node (lf 1827023) (lf 9445588726642895208460) (lf 1827023) (lf 1827023)) (lf 9445881521099733975230)))) (node (node (node (node (lf 1335429) (lf 2105596) (lf 1335429) (lf 1335429)) (node (lf 88253503491431971867082756) (lf 10200776728) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 8412634141899923931268) (lf 950363984375562252) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 1876131) (lf 8707601871202370748430) (lf 1876131) (lf 1876131))) (node (node (lf 900799099506311300) (lf 3522869) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 130303739125925) (lf 954873077803057180) (lf 130303739125925) (lf 130303739125925)) (node (lf 51132458639373) (lf 1062965521945559082) (lf 51132458639373) (lf 51132458639373)) (node (lf 7449960491) (lf 9002812838871671652388) (lf 7449960491) (lf 7449960491))) (node (node (lf 113810124955783) (lf 3309929) (lf 113810124955783) (lf 113810124955783)) (node (lf 12685058227) (lf 9297969755648862617644) (lf 12685058227) (lf 12685058227)) (node (lf 62127843385361) (lf 6124985639985762959368) (lf 62127843385361) (lf 62127843385361)) (node (lf 16846332147) (lf 9445777894319919530026) (lf 16846332147) (lf 16846332147))) (node (node (lf 12282175639) (lf 12483584058) (lf 12282175639) (lf 12282175639)) (node (lf 9224227823600260169882) (lf 138552156323916) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 14564368585) (lf 8781289767206029213708) (lf 14564368585) (lf 14564368585)) (node (lf 9372081034555501134010) (lf 9445831973799331790956) (lf 9372081034555501134010) (lf 9372081034555501134010)))) (node (node (node (lf 1409392645) (lf 3293449) (lf 1409392645) (lf 1409392645)) (node (lf 10847144904496058220550) (lf 109961363914776) (lf 10847144904496058220550) (lf 10847144904496058220550)) (node (lf 57729796874309) (lf 1062972117136277518) (lf 57729796874309) (lf 57729796874309)) (node (lf 7315693637) (lf 8560172033800502018062) (lf 7315693637) (lf 7315693637))) (node (node (lf 11476885643) (lf 3260741) (lf 11476885643) (lf 11476885643)) (node (lf 1564839) (lf 86869471985694) (lf 1564839) (lf 1564839)) (node (lf 130306155323533) (lf 950373883201585212) (lf 130306155323533) (lf 130306155323533)) (node (lf 68727060930637) (lf 9445669804630327558180) (lf 68727060930637) (lf 68727060930637))) (node (node (lf 79724190736521) (lf 3457393) (lf 79724190736521) (lf 79724190736521)) (node (lf 134702859460773) (lf 112162266251316) (lf 134702859460773) (lf 134702859460773)) (node (lf 1990867) (lf 8707610875103090622472) (lf 1990867) (lf 1990867)) (node (lf 112434528969722038816768052) (lf 7674701321951836094524) (lf 112434528969722038816768052) (lf 112434528969722038816768052))) (node (node (lf 3959660571) (lf 16912769148) (lf 3959660571) (lf 3959660571)) (node (lf 103916399665325) (lf 983152) (lf 103916399665325) (lf 103916399665325)) (node (lf 2056415) (lf 8781388846397831544844) (lf 2056415) (lf 2056415)) (lf 141304224719085))) (node (node (node (lf 7231862348606289805445) (lf 3227925) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 58827831877675) (lf 86868935032860) (lf 58827831877675) (lf 58827831877675)) (node (lf 128106595147913) (lf 950352990869733412) (lf 128106595147913) (lf 128106595147913)) (node (lf 1892455) (lf 6936777493816350752788) (lf 1892455) (lf 1892455))) (node (node (lf 95117487743115) (lf 3457359) (lf 95117487743115) (lf 95117487743115)) (node (lf 32439284424723) (lf 900806794946347038) (lf 32439284424723) (lf 32439284424723)) (node (lf 100949364644900102929465414) (lf 950373883738456132) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 1067481769849749676) (lf 9445579733737291612198) (lf 1067481769849749676) (lf 1067481769849749676))) (node (node (lf 12013723795) (lf 3391869) (lf 12013723795) (lf 12013723795)) (node (lf 135801968418983) (lf 12214796342) (lf 135801968418983) (lf 135801968418983)) (node (lf 9003002017000365523092) (lf 8560136001704948105224) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 8523817079) (lf 9003056046445689634876) (lf 8523817079) (lf 8523817079))) (node (node (lf 2080563215) (lf 9664004112) (lf 2080563215) (lf 2080563215)) (node (lf 11732696719070832541726) (lf 113257214640206) (lf 11732696719070832541726) (lf 11732696719070832541726)) (node (lf 6241820701) (lf 9445534683447366664204) (lf 6241820701) (lf 6241820701)) (lf 115457138711704186634747998))) (node (node (node (lf 40134925950981) (lf 3309863) (lf 40134925950981) (lf 40134925950981)) (node (lf 59926403964965) (lf 12080021532) (lf 59926403964965) (lf 59926403964965)) (node (lf 1663051) (lf 1004406082137194534) (lf 1663051) (lf 1663051)) (node (lf 66528037642313) (lf 6272640672762163413028) (lf 66528037642313) (lf 66528037642313))) (node (node (lf 9961593089371192508422) (lf 3490139) (lf 9961593089371192508422) (lf 9961593089371192508422)) (node (lf 8929061901273753084066) (lf 786472) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 62127843434573) (lf 1153051261945249900) (lf 62127843434573) (lf 62127843434573)) (node (lf 70926084202605) (lf 8560136020396645777450) (lf 70926084202605) (lf 70926084202605))) (node (node (lf 99516071190661) (lf 1335324) (lf 99516071190661) (lf 99516071190661)) (node (lf 105016045559979) (lf 927843785336537146) (lf 105016045559979) (lf 105016045559979)) (node (lf 2023647) (lf 9002947931467330224136) (lf 2023647) (lf 2023647)) (node (lf 13872528070710259417176) (lf 8781695121958818873412) (lf 13872528070710259417176) (lf 13872528070710259417176))) (node (node (lf 6509797393) (lf 9664659472) (lf 6509797393) (lf 6509797393)) (node (lf 1663171) (lf 1004417075240370184) (lf 1663171) (lf 1663171)) (node (lf 8657838169) (lf 8560226075896518934540) (lf 8657838169) (lf 8657838169)) (lf 2105473)))) (node (node (node (node (lf 1335431) (lf 3219847) (lf 1335431) (lf 1335431)) (node (lf 88255274414894044026257412) (lf 83569326391320) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 5302198343) (lf 1044951121422778380) (lf 5302198343) (lf 5302198343)) (node (lf 1892515) (lf 6936741461720796839950) (lf 1892515) (lf 1892515))) (node (node (lf 1138699) (lf 3391803) (lf 1138699) (lf 1138699)) (node (lf 15906218149) (lf 954875276826345500) (lf 15906218149) (lf 15906218149)) (node (lf 100344827885064449117683724) (lf 1098994318964588586) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 15906726091) (lf 7674692301558441803812) (lf 15906726091) (lf 15906726091))) (node (node (lf 1187857) (lf 3244397) (lf 1187857) (lf 1187857)) (node (lf 103915996995749) (lf 112161729380396) (lf 103915996995749) (lf 103915996995749)) (node (lf 114912858316945) (lf 6272631650169745866760) (lf 114912858316945) (lf 114912858316945)) (node (lf 16846315699) (lf 7674692309255023198258) (lf 16846315699) (lf 16846315699))) (node (node (lf 12282224791) (lf 13825761358) (lf 12282224791) (lf 12282224791)) (node (lf 68723570860085) (lf 13825343566) (lf 68723570860085) (lf 68723570860085)) (node (lf 761931) (lf 7231790286609372577804) (lf 761931) (lf 761931)) (lf 70926889492541))) (node (node (node (lf 4630683653) (lf 3244301) (lf 4630683653) (lf 4630683653)) (node (lf 15503646887) (lf 10201333784) (lf 15503646887) (lf 15503646887)) (node (lf 57729796874249) (lf 950350790772703252) (lf 57729796874249) (lf 57729796874249)) (node (lf 6778560549) (lf 9445777878926756741134) (lf 6778560549) (lf 6778560549))) (node (node (lf 15944059559947) (lf 3408201) (lf 15944059559947) (lf 15944059559947)) (node (lf 1958079) (lf 102265185058846) (lf 1958079) (lf 1958079)) (node (lf 130306960629901) (lf 1062965523153518652) (lf 130306960629901) (lf 130306960629901)) (node (lf 110016824881924623630630956) (lf 8781713118765142343716) (lf 110016824881924623630630956) (lf 110016824881924623630630956))) (node (node (lf 14026940559) (lf 3277173) (lf 14026940559) (lf 14026940559)) (node (lf 1499191) (lf 12080578612) (lf 1499191) (lf 1499191)) (node (lf 64327135043605) (lf 7231889363602151653384) (lf 64327135043605) (lf 64327135043605)) (node (lf 139104664576181) (lf 7674728343549600366652) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 12550660251) (lf 10939662432) (lf 12550660251) (lf 12550660251)) (node (lf 103916332548268) (lf 17046683768) (lf 103916332548268) (lf 103916332548268)) (node (lf 1728667) (lf 8560036924712169029644) (lf 1728667) (lf 1728667)) (lf 139104664527069))) (node (node (node (lf 2617434119) (lf 3391773) (lf 2617434119) (lf 2617434119)) (node (lf 90068884532266470469812234) (lf 102258474024988) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 119310502109321) (lf 1004406082002976804) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040927463) (lf 7674692292762348781588) (lf 16040927463) (lf 16040927463))) (node (node (lf 112709673787525) (lf 3391829) (lf 112709673787525) (lf 112709673787525)) (node (lf 92487031319406406334308386) (lf 11543085096) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 114912858300615) (lf 1153044113307729988) (lf 114912858300615) (lf 114912858300615)) (node (lf 69826572574799) (lf 9445669805729839185958) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 46731190509587) (lf 3359103) (lf 46731190509587) (lf 46731190509587)) (node (lf 12215287960) (lf 112162668904506) (lf 12215287960) (lf 12215287960)) (node (lf 974919) (lf 9445579717244617195528) (lf 974919) (lf 974919)) (node (lf 17114783987) (lf 9445795918614033694780) (lf 17114783987) (lf 17114783987))) (node (node (lf 999903581552459926) (lf 94567664025616) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 12819325087) (lf 1004379691844468744) (lf 12819325087) (lf 12819325087)) (node (lf 14832804045) (lf 8560136003903971360780) (lf 14832804045) (lf 14832804045)) (lf 141304358985975))) (node (node (node (lf 79790579942186610048679940) (lf 3162411) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 33538124849165) (lf 954865381221548060) (lf 33538124849165) (lf 33538124849165)) (node (lf 99740291179273090748661770) (lf 1071972720931880998) (lf 99740291179273090748661770) (lf 99740291179273090748661770)) (node (lf 108807751488355205487820872) (lf 8707610890496253411364) (lf 108807751488355205487820872) (lf 108807751488355205487820872))) (node (node (lf 87420906365067) (lf 3440993) (lf 87420906365067) (lf 87420906365067)) (node (lf 1482805) (lf 17046683688) (lf 1482805) (lf 1482805)) (node (lf 44535523123217) (lf 6051162634893771505672) (lf 44535523123217) (lf 44535523123217)) (node (lf 70926084202577) (lf 9445579735936314867754) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 810731505810817156) (lf 10603487262) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 103916399583387) (lf 113263120072776) (lf 103916399583387) (lf 103916399583387)) (node (lf 2023575) (lf 9445777875628221857800) (lf 2023575) (lf 2023575)) (node (lf 8389615675) (lf 9445795923012080205892) (lf 8389615675) (lf 8389615675))) (node (node (lf 352291) (lf 7600959357463881646096) (lf 352291) (lf 352291)) (node (lf 97926681079912863791333380) (lf 1153037512211431432) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 876645) (lf 8707908114877520871436) (lf 876645) (lf 876645)) (lf 70927023808625))))))
set_option maxRecDepth 524288 in
private def p35844 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x41447cc85fd046a0cfc1a08d4b04121c647cd874b05ee0eec56d50518c920bfc1118d2717e62fdc1248d710546355456d86870d1a0c0430d861f0cc619846a58f9b0e9e0d2c827c5970b01412e11190551a4d411e43182231a4e00e48238d71209e352c82882ff209541663208686a0af0fbc1118d270072246c45886950932402c1ff8d7708663eaa82ac30f20a70a8c6aa50518cca088c69381fb20a1413e8238d710cca218c1118d27007207ec8279051843e18b4343504fa08e35c433282231a4e0c246bb904d8c861a1a823c91b10c6088c693803903f618cc10f9045054635cc82386f5057635d2823c69505fe1b045e8848f1ad2411c6a5904b86920d72824c06f0489411e1118d27060e0c2468d8d7700a63f1a822c2ff040a088c6938d5515b60c041878d4b1aee0d2438c8f9a922b250c48a504383860704015504183fe21bc43f82370012097241ec953107940fe6b987a10d8540f64419005179140ee34b8d7490332064007503983820e4281bc7191aed40d632686d4a06705a4818c1a306bd40be4a1891ea05b1f143da8f9ea05714ec29f8d6920530fcc813c4bd083540961f7863b0a7e100a811c4b90956171a153c329054d22364a8888ca0431704263501f8e7205bc4a0c82912811f4634986590d7e183448d8951120d1f263e485b10fa140763328686a0370fcc20d501980de160280bc3ef08061ce480ac8b7125624fa153c203009a0a9c1124bd18d2a07fc051849917a1404e32882030662089a5e8cbd104b920b64168922a0232544437500f9fa6097a806c20300aa194c115500b8c6a0fbc01d849908061ccc36150098cbe1a1a803c23700ba3442802c82310e5400e44490018c1a20b44874fd59faa35027ffc69504b53ff634e8ffb8d3e171a7fcc2030ca21c64116801505f13fde38c874a90371ee43a542239036088a7fac8711fe7254c4404ff1829a0b727f7c0a304c21a4434a8d731fdb1f0436a4825904a224a7f5cfd310753f7e1f980550ca6105a3f4c7e91029216e1f980550ca61062414c82910b53f4e4a8887e899721c44a9888e898b132c2d784c49037080c14f829b053a0a2c6b98d551a0e35047ef8fd31ad2194c1158fd31ad2194c14f8d730536355414e8d07051635047ef869504e20bfc1978d1b10360c646a54fe981a63f9e4908fe591f2210240dc037039e0fcc05181ff06d6053412f887f103620ec42a80d302de123c29d841a9fa70a74683828b1a82028c14f8d730d2a07fc14d8d5504e218dc24c803b1fa63f946a5836b04be21fc40d883b1236034c36181cf0f42346c19d8d769fcb00ec1f78323064a346c6bb81cf0a7e034c2018fe3907e3f864a188b49fa70a74683803b053e35cc24c863707de0a6c6aa828b1a823f7c051869503fe09c4101822b0c2619446bb87a10d86246c48f881b104621fc45a825f08060d941b5853f1a963f4c68d4fdf81461a540ff8271040600540168055044201446b48d1b07de18dc24c81cf01a620ec41f881b104621fc45a825f08060d941b5853f1a9635dc1e3c71905f5088e1018fdd1ad23f84016804d00a2341c68d8223044e0bfc18c83310652352c6bb8d5504020534389853f039e05bc7ef88548447014468d804d1a0e00b400a83ef0406184c31686470c9a19441118d711ae635dc24c853f080622c445a881b104621bc43f8907107e247c7f18d4103fe1a54051827d04be034c3618365039e1e641e38d549fc70ad415982af1aea344469a86930cb201740fe860d04761c4c19f82f91a953f867ee8d690406089411482ff065e0c6419883290c5a193468d8d4b1aee35546b9814d0a7e080438987a10e7224f47efc81b111a0b8c1b583671a820ac46b14fdd8406015432982289fb7250c4334fd98c7200f410f4fd78d5602e41374fd586f235527e9c15505f535b6411890b0c192f46360887f12a2246a36cc6d90c221b6a5e4c1ff00ba08da430c96110c12f0e3228684965f192c3e34ae18e320c943a74adb9a4e35541868d1a93ff27fc5708adb0a1213cc50549ff965e2b6c50184f713fd2cbe5978bc709f22f22597c5110a0a2f0a570c5170a1613fc5e84adb940a282427e89fc95af016c32d823695ab0fbc020840307fe2b5421b853f1a352b566bb84371ad92ade570867b165d2ac605c85c68d1f1a3c5588ad70cf22b5255ac94d118724e4461468f8d1e2adc33b8ab48d1f19ec33e8ada8d1b1a3c307868c9f7317bc7dc4e7783fa07ec0ff8e769fa302b414780e49f9f11742278580982f305c60c85808e3716042e3871b0c561e3c3b44fcd8f2a1e4c3154fcb9f5a07947e4c1bd005511d632d823888df11d42b4846e9f8f0fcc2a6864f08351f9e3f388148d4b1a9435185c69f8b23f47e1c95911bd3f064ac88fc9f7f11e424e48d9891213ba3efc5f10b021f7c2e347eb8be216043f585c6905f20bc46c4fbd8bde1094240851d09d13eee3c5826307760e4a7dcc42509d93ede3c887f09f6b1e2c3e74fb38ece18aa7d8c1b7073a0dc246dc6ab0b8d0e3e459895311b50e361c785c507193ebe32c86970dc53eb60cc81bb03c93eae32186849f531b14365862a9f4f1b1c366862a9f4b06fc0ef4fa38b2a1dca7d0c6fd0df23d4a7cfc0ab015e171a7cec1ff06d2096a7cdc15505f13e660fd821a9a4b349401c80331a0934966d7802f1a49) (ReplayFast.packedGroup 6 0xa8c819c7c1079124fe1118d2703f6087c431895110fe096c12c8697104702946ba82c11a21017e5f98bf70a7614fc6b4864b104500a610482231a4e07ec02f905320be0bdc17a86130c4e1c4438c801502aa35dc68d863d007a0c4c10f886710d2250c495891f127e00a46aa83bf07860a3415187991a8235cc39c86950a7614fc361903f1ad100a61118d2700be082482f82f70e3235dc17a81551a360c4c82981fb0c7a00f410f8869125621640ac814b20660d7c0e781a31a0e00a40b6505fa0a6017c1118d2703f60d1c82f83bf05420a341518d071a8235cc833c6950146207c7e9825ca0bf0d2469a834d06960cfc829805f0412088c6938bf317ee41b46bb8719078e055468d8adb007a419c82f90571ae1417e1118d2703f618cc32d8249043e417c4a88862a0af0d8c3a5874f0bc2415a836cd55068e358c829805f0446349c1878a771aaa088c693830f16662c541b48d41051e0734683506b82aa012c0bf505f8446349c0fd905ea0af166482b8550a0d312b42e350678446349c0fd862d0c86087c6b888630cb609244a8905f90de08d2819d05300be08241118d2703f60bdc17a8719029605546bb8d1b0c7a00f4189821f10d224ac42c9032a0a7017c10482231a4e09c439a8d4104e6414a39ac2710e6a414e1df8d548e6b088c693827f05021cd4683405f8412088c69383171aaa017c13f82730502341c6a087359ae60bb605686a106d9017e1118d27063a35dc31e831b1a3600f418b8d5505fe08240fd821f10c62544437887f00be1cd417682fd067e0d1c1a48d631a6a1f446a080ad06da1a9c815c2b31aea344432e900780ba08ea3e8c36904b60964302800904750bb61118d2703f618f417f803d043e21a449588590412052c0ac8029039605ba014c029002a00845f98bf70a7614fc6b487d11a82072c17647d1851e0db47eb86110d52106c25d85c685db14fc6b482231a4e07ec31e803d043e219c4a188a3123e1f44322864b1ae235cc3d083b305da0da46ba82bf1ac51f4629f8d690a7600a400a82231a4e18f420d902b091e35cc3d087378d2a1b0a39ac05f0446349c0fd831d1aee18f417f831b1a3600f410f886b11f222e4434892b10b2219c4a1883f123e218c4a8887f062e35541048bf317ee341c0e787d11a6a1cdc1248d71200e0bf400a80290296055c0b7853b0a7e35a439a864508323f3c825c6610c551cd63088735207f123c20d50078446349c18e8d770c7a0c6c68d803d17e62fdc1a5834d0d1a10cc7e7905e8fa30aec15b82af1aea358c7ce8d408e6f0c6c68d83170446349c0fd831d1aee18f417f803d043e218c4a8886f0e6e1f4432e82b51ae91f461118d2703f60acc80347379a0e21fc4378d550446349c0fd8d4101460974823860506d22f246b182bd1a211cd634882231a4e18f406980a31a821a8481f436d851e09ba176c6f52095017e17f831b1a360c5c6aa831d1aee1cd417482231a4e07ec31e803d043e219c4a18869125624fc8318d7106c2068c176871f0e22189c310861310b220fc1048bf317ee1cdc39c853b0a7e35a402f8d7306da341c0e78169001a002c065811f059e0ab415a8d750dea1f421b6c04f0832106c2cd84bb08e63e7c0dcc4290055017e18d8d1b063a35dc1118d2703f618f417f803d043e21a4495893f0e220c5c6aa88590c26188439a82e906c2068c39b87390a7e35a402f90531a0d017e18d8d1b063a35dc1118d2703f618f417f803d043e21a4495893f0e220c5c6aa88590c26188439a82e910ce250c8318d7106c2068c39b87390a7e35a429d86270c36228c41f886312a221fc43782d10412073c1d98169001606e4069848f0dae106c14880111a8209141b683691a6a092402f47378446349c01e87990f421cac6b981710daa073c1528d068e6b1c4431086130446349c0fd863d007a087c434892b127e219c4a1883f0e6a1cdc3cc87a10a7e35cc6b486d30daa123c25e82911a0e35040e790658146034a831c61b20c3184c343505f9ad241761f7853f0801409e00e82fc9f3b1a5c7ce4bf5862e088c693863d1aee1c641118d270c5a18e46b987c10e952fc62a6874e8a7b19241118d27005a010401e80391ad2346c68383f30a9a409a02fc2231a4e07ec01e821710d224ac49f863d17ea2fc482e825d0c0a182434c8235046e1cd439c805f0eb214f41a185a911362564479505d8446349c31e81fb0012028c11b8d070c0e196c39c8d710a7e19046b49053809e40aa825c6930d7d411e43f886f04b609643028009046d208e811841a903f028c1118d271ac607ec40f825d04b21a541b490531ae5207e43182231a4e00e46b181fb17e62fdc44188231122411c69a881f043e180431686390c7a18cc31f8d731aee35c46b482a30d1a1a1c6aa844f08ba186c30f866106d216048258d4b06820b7a825c31d0696055c17c481fa08e34d4440881f10e2246c45888630446349c01c8d6317e62fdc17f904b1ae61a5431c8f99049235c482a8d7706120c4c8058d4b1a3635a482dc64506ba0d8c1a5834d035a415e7e785810cc61a2a82acd350446349c43180390c723e641248d7105fe2fcc5fb864306ba0d8c0cb90551a960d6418387670ec2346c82b874f0a9a35a282ac1970c861c641a6874f0b321604828c6630d0d412e17f82231a4e07ec8258d770c92)) (q (ReplayFast.packedGroup 6 0x341c6a0838b1f3a152c6b484c509322c7a2a5cad51aaa088c6938d73050215342a58d770f9e0c3c3d08b169f3b088c69381fb00be0cfc1be8d551ae60a0445c886312a221fc1a48d35068e358c43787d11a82098c0144bf58c0a08ea56ac053030d22e61be8d550446349c140805f068e00a41a5836503f62b544a1888317ea00e468388b9051e3ffc6a04bf586fa35541118d27050218e402f802905e20b940fd8bf317ee087c311830f1ae235dc321905b0a931d3c343868d0a92198c2364ad586fa35541118d27050218e402f83491a6a00a4178834706960b940fd8bf317ee21cc45a83b31a0e00e410f8623061e35c46bb864320b61d3c6b4853b12470fbc24c8402876735541118d270502358c19f836503f622e41478d410fa21a54440888912a622b4454892307aa2b5402583b301cd2b561118d27050218e424786c30f321e7c40b8d789173088c693828117ee3e9453788a3957207ac591484180960f5407483b381520eca1eac139076734440ec83d486fb017c1a48d35068e00a417782f1069a0d2c17283650446349c0fd8bf317ee2fd41bc837d06f635041d988a31ae61a547ff88831112250c45688671246210468382a111722b5402583c901da061c2f08f9e95ab088c69381fb17e62fdc68d803d1fb20c4c10d8d77049235c449fc64320ad22e6150848f0d861e641e448418446349c0fd8d351ffe22244568923110e23e44208883128622d4433887f12a21a545f98bf70072028c40f893f043641541248d771ae20c4c8058d1b1ad20b3c1f980531f9e191408f8417091e033a451c2231a4e07ec5f98bf70546228c45c8d07007241dc12c8883110e250c47c88671082086c1248d710c820b3c08f80cf091e0f2436b87c51ff522e6837841a9147088c6938d1b207e00f46bb8313127d0ece02f802906f235041bd837d05ca088c6938bf317ee09c484182771a0e35cc837841b1a3640fc6bb8313076603b40278d690a7e0f243e285571675106e02580ed076740b41e4405f8052088c693805f1ae60ecc14082771fa90ece1d98d55062e0d721d9c2231a4e0ecc683803900be35cc82f8ad51aee18f4014836503f640dc3d0821f10ce250c45190808767017c6b982231a4e417c56a8d770c7a00a41b281fb08360a841478d551a8240dc3d086951172087c431886712a2250c43f891f1146097c36183b3013e02942478d110272039c02581cb1a3522e61118d27007a346c18d835c8837017c6b9905f15aa35dc01482090446349c5f98bf7117200b4020803d1ad2346c1f9831b1f36184c38f8f9d1aaa40dc3d08b170f9e178c2f0841a9f3b0c6c1bd83c9030e17842e38f9f201d22e682f8ad51aee08241118d2717e62fdc45c8f9d05fe40dc18982f91aaa346c38f804b030e05fc1e481ad0bc2171c7cf854f201f12b40764f9d80be35cc1118d2720be2b546bb863d00520d940fd821f10ce250c4518f9d1a820de46aa87a107613e76431895110fe017c6b982231a4e00a41b281fb1ffd22e602f8d730446349c82f8ad51aee18f4014836503f60dec1c48d551a8240dc34a821f04b60e0e7e9886280bf088c693905f15aa35dc31e802906ca07ec45c805f03860dec1c483831aaa35046b1903704e6403c10f886312a221fc411cf9d10460962807c2231a4e00b402080391ad2341c25e82a501d92b56104831d0e320be245cd05f00520d9410482231a4e07ec34e871f06fa0e2c3c582f91aaa350417f831b063a09cc68d8d77007a18f410f886310d6254447c887f11722b541528d0720ee096256ac2231a4e35dc31e86d50db2192c320848f1ad22b546b8405fa0be00a41b282090446349c0fd8bf317ee017c247902320de35a4683863f008241dc841907f039a355418b837906ea0a8c17c83c91a82186c310871d0f8a1ef42e387ef059e120408f86f3019e35d441d8697201d421647c88b8a107088c693827504fe3f5283fc3650446349c0fd80d3107e20ec4a1895110ce21fc10f90371aaa0de412c8d40a0ef028c0508d410566344202fc02906ca017c13882a305220a941c98d411a0e028c83b907ea10307341d950378412088c69382ff061e40dc17c507d8c82402283bc2231a4e00e46aa888711f221040e680cb057a048c688405f80be1a8482f82090446349c0fd82af056a0acc69a8d751a22197402e86d70c2618b4325864105f235a46b882ff0082092410e823720eb4044431405fa0be08241118d271a82017c13990751aa9017e02f802d1a8200a41b29077072641f4431895110fe41fe1118d2703f60afc81d825aa0fb188c6b8907b8c821b5c822c6190d0d017e82f820920ea017c36c46238446349c31981fb2089017e1118d2700be35546a0827300520e4c3118d071a82088c6938d5504e6073483c82bd1a22048c4e4507982020522311c2231a4e2fcc5fb8f9f0f7e35dc1878a6f162a072c18d8d1a80bf350402f80ed1a0d017e36c82231a4e00e483b8d5504e6417c1048bf317ee1e6483c86d70c42188c34f82f90b8e0c6c18e85e11a3635dc02f81cb14e541e682f802906ca08241118d2703f6184c31682f905fe0c6c10f8d1b10ce072c4a188a30765411610f821b208a414a83bd05f041241d618b82f920e7184c31086d6a0e303b4837c4af097e171a836c42708e5417e01482eb06b9414e1248d34a07f) (q (ReplayFast.packedGroup 6 0x21c40038d710c860b246b9820f1ac600a46a582231a4e07ec343861b0cca34d41a0823b0002017468882b31a8209dc16b8d55065a206a003c927059235cc1118d2703f61bd437087d3097635541d98007008200f43068d691a361c44327833317e112ee3dc8810859314f432482c91ae20ecc6aa82a30f821b54310832d0e9511d63ea86fb0dc1106e17f83c887ab04e407243b3841e358c0148d4b0446349c0fd830105ae09cc6a082b3055e344469a805d0682092423a907504390b2629e820f1ac600a46a582231a4e07ec1648d5506ce0b5c139827f1a82341c15982af1a2234d402e8341047621cc4a188ab04e20f5416742d78052352c1118d270602083c6b1836703f6087c431895110de21fc12d88b91a8234d41598341200e3442164c6490a7a083c6b180291a96088c69381fb05461f0436a86210d4235041b782191a0e09d47f788831286219c10f82ff0e95086615186490f821b5434d869d0d421b645f98bf7097e3e7c10c88a91a6908661078d630052352c6a0836f0446349c0fd822f06820b2c09c80e50096346c1838ff1112624ac43a8885042b08ec0048260841f088c69381fb04320ac46a0821504e209dc1398275042235cc6aa8d07056e0af415f8d351a2235d4124805d014a1a5c32e8d71041e0984441894310e6242c11d833f076600a46a582231a4e07ec6bb841b0e261832107c2231a4e0ac46a0821504ee35cc10c82b71a6a09246b882bf1aea197434b82bd1a22029402e82751a0e09cc6aa8211041e09c40148d4b03f60d941648d770e26106c306890f115a21e4415823b05ae003a20dc64117e62fdc1f78d69097a013c36d902d01d9085610a8943110624fa10ac0291a96088c69381fb10ce21cc4858215056e0af415f8d351a2235d402e86970cba08ec19f841b1aee0f041ae8d7305fe14f410f441b83f60c243898f9d043d0f061118d2703f60d7417f83331fb2346a155c2ab083508564488821043200a46a582231a4e07ec300863d042635dc10a8d1b029a0b84171833f06d635541d9c32d06b90b263e082a3065a0f0210ac2231a4e18f46bb86391ae618fc6b48219042a180c0fd80530a9a3f1c25e8d0701460adc15e8d351a22017400783330296061a10cc219056e34d210cc0291a96088c69381fb056235041648d730c721a5413b821905fe0c1c1848d1b1aee0ecc16984bb1286220c12e80030012086c83a8232897707ec43388730436000411943b38446349c13b863903f62fcc5fb8fff208e220c4a8894310c621cc10d802d0002010401c8237046635a468386570cb60cfc1f9864f0a9a3f1c25d8d7108320624256818708ba113c0d3802702a61c6a164c3b31aaa0ac46a082231a4e07ec1648365057a0afc6888d75014a1a5c32e903d04c10ece1588d410052352c1118d27060209cc10c42c98052352c1118d2715b6086417f83091aee1f041e14219856235041118d27043217fc4318d1112a20b241d98d7495b70ac46a080291a96088c69381fb04e20af415f8d111aea1a5c32e8bc910de21c44a8895310c6242456d8b171aee18f4389821d1f3b001c3064b178f820f1256dc0291a96088c69382ff06120f043e08d7685330a643e083c08433088c69381fb042e08640168041007a00e431c863d1ad2346c6838d731aee12f47e34ad5816e171a49fc2bf2076088c69381fb057a09740528d1081df19243e540eb81d6004c07748b9855e208c6a0435784121c741ab9027048922a6320901c8a9708242a548a58c9e1d2a1d9c6970765210634b85488bff01740fd85ff046e17f43028219070615222ffc1fb10de21c44a8895310c6220410c85ff0a91207e13882231a4e07ec15182a11ae6419c683406980d216023e8c92b1149188e0fb8a168a97055419383c68a93029412e43b38cba41021bec859125621a202fc3570b0100a61be8d5500be0d2469a83471ac600a4178834d06960b9419f82231a4e07ec5f98bf70766346c56d803d0c4635041c4838b0a92152c13890830502341c6b9906f0d420ad41598d751a22197436b805d0c8208ec6b8886f04922544431821c8a97188c6a082231a4e07ec2a5886312a221bc15a902a8a93088c6938bf317ee18f431985488a97088c6938d1b007a2b6c0fd8bf317ee152a311c2231a4e346c01e8adb1aaa07ec5f98bf704e61f444a888630a97087c311863d0a9335c449f8d7687670df46aa805f069234d41a38d63067e088c69381fb076615241388291054a350468387d112a2207a2a4c3b306fa355401482231a4e2fcc5fb85491ad2152c6a0827317ee2fcc014837d076615246b4854b1a82017c1a48d35068e358c6aa82e5067e0d941118d2703f61f444a888631082188c82d8d709083088c69381fb000600e412c8d07110212f44a988a91081152e325838907161a8481186d68a930ecc1be8d5500be0d2469a83471ac600a417882e5067e088c69381fb07f218fc020854b1a8209cc2a4886312a21f46437887f0fa115266aa82231a4e07ec10f8623061e35c46bb86410a91208e1118d2704e607ec411454b80be0d2469a834700520cfc1118d271ac60d940fd82b5056635d4688865d00ba08ec439894311560b3c1ea814887670df46aa805f069234d41a38d6300520bbc1a582e5067e088c69381fb1ae60a0445c886312a221bc43f83b30fa2) (ReplayFast.packedGroup 6 0x425e386881b12614256297858702ce1cc42eb8544917314cc45c42358a6608d2849c67d0b2201ec20f84ff089142463868937927224da847c5e30f8d42360fb89dea117102c2a7429987c617c414c50898be60a627e0c5330bc23f02843c5e30f99420e5918ab9210228be0fa8a2ea103064c7d2c5f307be3e9283fc5331f8141de3b99049a092255a833d0270ee5417e2f9819f037e079282dc5e10f9d415e24085c6a0ab170c264502b8baa40aa824c959128d40ae3be87570a5e161c395902aa08f1dfc3969041873e1e9a68dcd1b0edd40ee297872b0a8917fe2f985fe841f0f74107503786560d8a816c59911c120ae2d985ab105540ae2a288df11ca2564482894712c625743b787d70dea1e8a813cfc3128d226e046808700550d0e1a183711136403e4ac889ea01714bc1fd85408e6b1df439a489992c22262374c6e91fe1401e40d89449ff7107c474c96111d2158a7f8c75f0ec618aa2a9c5990aa53fbe4b388d79272235a7f6c7450bc21f2a7ecc5871fab1774297872b0f4e072c2a24fb185a63ec27e3c5f307c63e927e0c17b0aa53e762c88d778cee1dda6bac58b0a2617ea6b9c10d1f7935a633286889a973e7c0154d358f0e1f2a68dc55f08913446323822697ef043c7de4bf58b8a1f2a5f8c30f1d312c5e3c7878d0c552b6e025817f004203b249fc5370f1a1c82487c5f10f220f8c3fa490b821a13a2470c5330bbe154a45fc5330aa522e6202854e9157147c24084c29127190436a48918a66153a447c9051205220634d8004813b055417a409b8136004404e487f8cbe21d6320868890e71b74386486f8dd21bb4315486785ca0e3242fc2e5072120ae0cf81de904706f407f81dc903f12ec46f481d91f6206e4b0895e8e6b17ac3ae83d30fb11c6e11f83588db725644ab466d92b618042a2460791be180e4ac88be8c03252c47045ff87b6067c7d2453d92ae12ee4ac89628837197c3f643d79f82255a1e0c95910bd0ece4818905129d0b263be87a68533064c7d24259837a077a10dc041043508d62ef84050aa10866041821590de254441842138cda19ac2c0420f8f2200a63b287ee801b08143369048800f012c07640058c821b5a000c20f1ac600a46a582231a4e07ec0008d77061218f4389800706ca0dbc1b38d411aaa081c15982af056a344469a8d7500ba0d0432e823b10de21c44a8895310c6223c1708005029a087c68d832b0e69001e0148d4b000235dc38982231a4e18f418481fb000e35041098d3505760ae41648d751a22029413088831286219c448890b05c60014006821f0c1a09dc32c8d73115235c2109c0071a8200a46a580011aee1c4c1118d270612083c6b181fb06820b7c449892b10ea22141098d11058235d434b865d0429084e052805d17ea0982003c0291a9600046bb87130446349c184820f1ac607ec15982af056a344469a8d750682017432e82df099608ea000c20f1ac600a46a582231a4e07ec00380010c5a17f431f86391ad235cc10982b3055e0a443508d111a6a1b5c36a834100ba12f43cc87c10476341c6aa886f04fe0d9c180895111420ec2109c0070002083c6b180291a96088c6938d4106de096468882b91a6a08641a088831286084a10cc20f1ac600a46a5836f0446349c00380010c6635c431c8d730bfa07ec12d882304ea355410c8d06842718042fe81fb10e6224411a821305bd096610782590446349c00380010c6635c431c8d7301e222a41654259800e00042fe820f1ac600a46a582231a4e07ec15a82bb0582350469a8d1106de0d0402e80a504763fd41304007841e358c0148d4b0446349c0fd86910c0a0b2469a8341053235d415a82c1000e35046888d7306de01740528649047621c44a9888104b2208c1388fed1aa90a660148d4b041e358c1648d350682181430586910446349c0fd86970d2635046b9820705660a4429e8d1100ba08ec4388953103a0ecc1b2836704de355404f800f029a346c19c82988767088c69381fb059234d430280291a96083c6b183410d2e35041598d1100ba08ec4388953111e1a4c6b982910c120b7c17f83012066355216bc12301990b2615782bb20763502000c20f1ac600a46a582231a4e07ec00082c9067e0d0469a82af05760ae46a08d751a220dbc32c80a51ae2098444188a9128635cc433827707810b2632b82c91aea0aec69a865b209a35c2164c607041e358c0148d4b0446349c0fd8bf70cba196469a8d71055e0ae46a08d1106de029413088831286224416f82ff0602355440f835d11520d4c6b9827703c6076455c4001841e358c0148d4b0446349c0fd82c91ae6001c6ba8001121e22b443c888905ae350415982af1a2234d402e83410475001e1078d630052352c1118d2703f60ad415d82c11a8234d468882d7068201744419005047500061648d73041e358c0148d4b0446349c0fd800112a62194440888f05ae350415982af1a2234d402e8341047621cc4a188ab1252001c6bc83b306ca0d9c6aa87b9051a0f121d9c0291a96083c6b182af1a6a0d041118d2703f60ecc13882811aaa1ee420d8ff11a360ce41e443b38052352c1078d63055e34d41a082b31a22088c69383b30602355425d87d303b20f5a1d9c1fb05ba001410f42d783f60dbc13b8ffe80030b246b9820f1ac6249c0008d79000f1f5437b86e08003)))) (q (q (ReplayFast.packedGroup 6 0x405e3b287ee9fff191420b4fcb8bba1dfc1d287a692c325843b74bd18cee112a56bc81910a929be02a8653045925862af844092b319dc405877892a71e143f6495188f2135a4a5c053082d252624084e8841f083c5374943808a01242a849398342019c2c0492f820600aa495c19b00552496196903e8a9f14cc2a749238b9e42d248ec63b202d24662f98fca921b161485c49098ffe40aa23ac65908e9241e13e8bd0843718fc10d436d840e0db22a4c1fd0a91241631b8922915f092c56b42e183fe3ffa119c1fd0465080610082e085bf080416f42e384020b8a16ec20105b908de0fe8236847707f411d425d83fe097212fc1ff04bd096e0ff825a84c307fc13043ff87de0ffa200c3ef0801100e1f78402843f07ec10f44d98bd213622a2c52f0a89150629785408bf7179c2fd47d98bd61f620edc5ed03b51f6e2f587da8faf17ac3eb44dd8bd2137226bc5e909ad136e2f484da843b07ec10e421783f6085a0a7c8af029d225e457889691db24144764853920a214a462c9051189003e4a1800e90af250c42b4835928620d2477c95311dd22ce4a988b290cb254c43248f992a62472467c939119d213e49c884e90fb24e443e48c79296231a43dc94b10f523de4a5894891d72564475482192b22082465c9591195222e4ac888a913b258444e48ad915a24ba47ac8ad123122ee45688ba909723e4425483791f220da42cc92b10b118364a8860c9033254440c48f392a22492422c95110891836483860c91e3243430648ef921218322d4c8f50b5123b647b85a891d723cc2d4456391de158a463c8ed0ac5214e478856290a323ac2b1447f918e11fa0a7c853029d2086428814e801f2084007423983fa08e26bac5e71ae9417e18e871902ae0d2c17c48b98b2e177c45c4fb18326077a3eec5eb0fb93e8e3ac8fa296471784591441b8be2106a335c59b1f6109662f98258813b082404e43578cd60d5a812c03f204921060ff884095c3194457043c784120f1a7fcc3251ff13ede2f88fb691b317bc46c422d840608b2115c2030455104e1f9841288330fcc20c47218a6e1c820adc53902b5089e10182268453080c114422584060892122c2050489155e29985568aa314cc2a845558a661552246c3f7091910561f98414882f0fcc20b44e98bde13a2218c3f5086109be103826e89d717bc27544e78bde139a276c5ef09d913be2f784ee8feb17c43fa47ed8be21fb23f8c5f10fe1349e1118d2685f7082417d42fd84120bf217cc20905f10bd610482f485ef082417b4f9b84123e6a0f1c5f303c507762f981dc83bf17cc0ef47ef8be21fba3f9c5f10fe50f6e1ed905e927f1d7c49f42ed840e0bb27ebc2071fad3eb62f98faca19706440d850b98a1642e285dc19f07ca07962f981e4a157109c2c0508b884a14842395051904600aa817c10b165706fc1ef81e18be60782594c04301292c9e291846c964b190c3a4861b0d0d2c8e29987412115106e3b1841a963f17bc2128580963734046dd824b1bbd208e2f988229633115c2c04b1587f21abc262466d8e6619b245ad02f1169230685588c08cdb14bc2ee83ab0cd92396472895c9573107c7df84430c07180c46549df8c8e1a22336c7a702ce19b2303c6070881228e8138774841f083c451495781fe0414015490388de11b43219050841f2cac2f88b2710e62ca42ee8adf1646201c2c68817164a19e44ef88fd120625644828957129e430458c820f162a2c6a4efc5e70bf607dc0f58b1f0a02277c85d8ab8a16b163440390b4a1931d643b94b2b91462cac59150c78eae1fe43be85dd07561cb485ad0770f4d3f564a3876e91bf1d5c3fc877d0b0e1cac3b9894712b2237c4ab8fd496572c9c595875710e62ca43fc8adf0b1a2c9433c90c7163607ac85a8ab8a18f07ac8408ab8962b411c1ad8b14a18b144c3864d1184063442861c5910cfa1dda85fc7890f0e18aa85ec51f098142362d985c50f9d420e4a588c09f63064c04981b0964306c458ec32b077d257e4b085eb12be1f62517c3b30eed227e3c085eb079e1d743ec44bb8976227a468c781079e3ec2439c873114728bc591487391462c8c8418b2b0f0a2c9c2e890bd211a2b7c59286790fee16342f381930be642fc2e18873163a242c59085010bf623ec4818961120a23444a790c10eee2c643aa855f07d21fd40f186dd01e21372485c5f3084a148448548738cf216342f385f31aea144c4818905129e24ec8608b1907d21d9443987f4a1831d643bb50bf8be60fac0ef50bd964e16342e885e721062cac3c28adf00522c643ac8b25101619e43bb8949129623fc2fd81f7163e14044ef90bb821a2c8285cc67d00f60fec2254fc18b323f02014c5f307d200a285bc0df0055150e2978542a1072c9c3ab908316362b7c591858d10022c9433c90b58eee1e042f5894512c2257c3ec908d2167064c2f983cb0216078a2a7c54f1172102c36b4b2d8cf219f45964f7b87f63dea858c41f089142be38790ad929242ae4a58934a1530fec2204b1f8a1a144c2808b1f163a3ef459050a78e46154a413c00f11f2209a7e0c7451f81154e29985e10aa542960e184850b8d428e2f8820ea1072c8c0f59082a14306c40cb835ca13f11b484ec57d036142463bb86df1a7342444a648e5920a2392695cd7d1a56092469c509b92c2234284cc04301c9) (ReplayFast.packedGroup 6 0x2ade56f8b2d156e2cc2697cd4d049a09246974d4d9d92091c6a64da99b523a14775827f1b853a1613982751ba536a67428e9504f236a2747ce8f1d3e09d46ee4e8f84f209cc6d84dcd9dea372413f8e8a9b8b37347478dc504ee36aa747c27d245d37366f08ea304ea3be26dacdb504f209fc7474db59b9a09cc6da524584fa3d2a921c139028a13a2920c013004206024e9c58d0a1a274a91fcf1704e63af291ed23d247e3c0413c8deca47f09ec1428dc6a47b3cec778827d1bb148963269225045148ee02392398c9a08a24f4c03d008200e46cf49d3901646924e0c9e9138207e40f789d2a46f1a6c91ac2710dad48ce3288226862b1cc418a5231a32a1a1a917c2831d0d2cbe0268224912f17843a08b2f11210c5684a816711ce225c18a522d861239d28d1d1a30eed48ae0108186a453193411352278096061a912c01700323fc2911c5db01920742910c6610ed1487e3f887f30ec62c5a90ec617082d40ae3ab902aa43717342fd52198b9a14342fd52178b9a141c2fd52158152039a909c67123d5484602880550aa1483e3788fb6a41b16c42d98392a41742fc8b152099f5a48240f289190b8610b427452098afa06742749207891200aa902c4ed09d615f42e181e4846b165c11a52038d3e1232900c59708e547fe30c8684a3fb012c027855092af47844ab456391ae158a4abc9571f9347840f181e1033a3f228fdcff10fe547e60808107005528d60268a34a3ef1dfc3d351f5962e1ba63f786e90fe147ce34088f510d945c61fd841f0b9645c47df88cd1196420c47e84410eda17ea8f8c781031147be2e084c0a3db06fc0f051eb8ada15f423851e98a4611ba8f3c3ff1166211a511c42d021213a24e0ca2303e227028f2c01505f1478e310874ea33f1d5c8cf51e1837606640ef517da2fa0ffa85cc1bb2171477e3b990490f5547762f191db8da21f328ecc6810106234641b89168977234425d889ea3af06ec2e351d5900e3d8a8e9c4e10a51474602180e6a39f13d48e6c47909b5472e3c58390a39317043f850e5833a43928e3d1c51cdd214e42987769ff717a47fd51058bd2107c88248a38b0e228c2a251c583963d628e1c77f0d6e1ea28b9c5d307f645ca4afc8070b9e257a8e0cfdb107d46fe35e87a892bf1cb44af51bd8c361d3a8ddc0512373194411651b780a6406a876c5d308f2181c38090eca36b1f7440ec81d0bf5114e23184530b0146ce33186610b0146c63c391af8ca21d3a8d6d0270a8946563219194a33f20048d64bf1a33e46bc5f88f26a35f0c141848ea8a33f3b148cf8f6295831d740c4c1890bf528d632691ae93d32b0451a81ed13d146be154822ca35b172c89351ab8e62174c89351a999ee1e8467e51a787f6150a8d2c77323470ecc2fd51a198e633341808cb0a33f0c04799519d84c60e4a8cdc5870e5617548934fa39f46401e803889e92bf41dc823418992be23ea0c1c189002a060a8ccc72b0ee5465e2c290ec88ff35b423f51958c821f228c9c481023613ba8c8c77d0cd9463e30688b0a06b1a8481a518d8e321d3a594c0651651462e2bf81e4a313013411651878d3618aa820c77f208123c6478908507fd46163be87570f461dbc37a87d6a30709b41c951819fc20ffa8bfc21f22fb22ec43646e78dd61b9c315517b917e22443e3817922f3192c20b5177956a1dd28bac4310b0145ce2a090eb094545c62e98fbf21d615028b7c54122db409c3b7516b8ede214e429894ea2d31d744638964a2cf186c3a55165890a13228b1c7170e95458605480e4a2bf1e443fa515d8af611ca8adc52122b3109427351578cf21de24b0c8f7210625828aac56b0afe06c28a9c04f082945462e184c6a29f193c20c514d883e2542874c5cb0b06141c1fd90e8a297042401551498832192c263514783ca451608881150055450e33e90c0a283446c3e74d1b80f619f468d513f8d5e1c3a89ec2f10e4144ee3ae90e0a273194c80d513791ae240289ac4f512a144ce2128528a26311b41fc8542a25f1a6c36b512d87f21c8c448512b8af613ba894c3e903bd449e8338544a24b013c20b512391ca1e8a890c5eb03161d7442989690fad447e26b8fef0fad44762bf81de8887420c221511b8b82132288cc76507d21fd2887c8050efa1d5c887511787c6444a88ac01d02fd444e3c887eea22342fc2e3510f8dbe1f5a886c04b01c9442e241862a85d31d841748720a213169c3eb510784d60e4a882c56311861122881c9630db63f2a47cc6930c5e1a0436088f9122544063be87570fad0e2e1c585c6a1ff14bc239846f083a0fe44288fc30a810b9e0df81e48337066c17350fd8f021d5c40087d889c71a94271848ca1f7109427450f9890a130a87bc049082943d61f581e4a1e7120c2e3492b834224aa878c77d0f453f167e285408f6b1ed42e350ef91ee1dda876c3fb0a86126c875c8cf11c543362e58731219943a62a18fc311fa17ea303c5d307f6181c2a1482f89ae1c24417893aa1cf1104301849aa1cb066401550e38eae43863be87d8a1bf170c27750dd8d6e1c2a86dc0bb00550b9e173815aa1b3193c20b50d781e2052286ad0270a811d4e24084e68e9b1d4c309874ca1a711e426c50d18c663e62867c5cb100e1cac866c5fb1f8a151285cc19902b542d63c287f09aef202c6bb503f904e23c2815c7810fb1)) (q (ReplayFast.packedGroup 6 0xf2c2dc85b70aee0aec15c82af072630c464e8c37185915de1e585b90b6e15dc42f8cd307220e4c13582eb0be62b2c4c28981075e315495a8aaf159e200416785f1113620545f3485f86b64ad22bbc3cb07a215dc42f8b6506b607bc519457787a60f2c2dc85b719a60e4c15a82b316aa0f4c2f78b4f0dbe076461c44cb8b7216dc1e5825507260ebc2bb8579041e334c57f8c0306b20c6463b82cb09962fb462f926504ea3052265c25504e609ec13c8c6b1812132c9328be498ef16e42db83cb04aa0e4c2f88c7704e60da45b68b6516d2200493c4c7798ee317c64c824924f632f2601c3af041e16e42db83cb04aa0e4c15d82b9180630b41b48cc30be217cc61b81d915a530de2f785f307a22b1c36f8acc985b17cc0ec8abe980730d4139827b04f230b461b92391805326664c8c8904ee330264cc2730502326263dc6ad0c5522be0fe88ae97db2fb462f824718ed31562dc85b706520c645fcc39105620e525f3cc8318e6091c6004be597ce3154634824b17c92f9e63d8be704922fe263dc247049a31ea594c1411651333e6668ca504e631ca630d2ab199e0bb4646827318c248e60269238a55709ec1408c8d18c202b4137804d0c2208a267cc6471877013411444cb915249ec1678139059508066298cb119fa320c61d8cf9029a1c4c02e865d0402132c11d52a3994a09d461542e38e260b8a94ec03910e64b02573c59115cd498e323919d808e08a260bc083138320dc435479b8d120ed630c86d6875f4a1c1da82bf056e0ac415e879b04e20bfc2f885f31382498c6668ca5187633e464188410cba01744418885200a1f4411d833f07da4a741b283af0762072c0e68c5318560c9c152879c93831e6c2d585b70f961e6c1da831d253a0d6c95e479f8b7216dc8ce43b58f3616dc2d592870f3e1f341da831d0f3a4aaa1dac5ab0f364a1c2db879f0f9a0ed42dc85770af20e4466989c1055e0d623cfc3b50f3616e42db829107264a8a1dad2870f360bfc2db85ab19aa1e7c93187cb0f9a0cc46308cb304e215d42bb85790be6159c14882a5191a305c01c80a3039a0ed452792cd83e22a224e0c2cd0f36334c1ad92630be63334652836913814b2e2338096a5933fac42052c7930a07ac4bc52c595122a344008a90a587201c54452c1a53e087a95fc5750af208f40838070a57b4ad495dd2b9151207bc50b52b983ce07ac51f42418c3a090401552b7902a1f2a622c5f1102717cc93a479b876e0ef43cd83cb19a6204c62252a399a617c41ad92b524e74a8c93952b58be64abe5658a4f03ea2892951c3d1251b2d940f58a7aa4df2b241fd8ac290270b3415c82bb0be2204c2f785f324de4a345688ac7159a1e7c951528d8be2204c2f783d116d62d844f3879f01e630ea937c5f30be249ba669c5f10be6334c94c9289a51a2b4a669c5f10be62af45ad8ca187a22d2a622c5770af2303618b83588f370ef41db82ff0be217cc62283ed067e0a3414d82a105460af415b881325121e6c6698639181a0cb46504cd38be2204c9318c728f37334c3cd8c72a51317c44098cf724c71e7c9554cd38c7a3034652879b8f364aaa606c2710d2a303401c80a30706087a606d28924c6303460188830cba0174802823a920f18dc4834c45988a0ca46304c4584e20bfc195832d188a334c01e863d043e218c7e992aea5671994958c06504894abe13885750aee15e42b3828d05420a8c6468c17199e028c956c69504b94aae2f992a9976649f656891a983d62a3a453c1f514890ed61da80cb1fca229a3cfc799235249f42f8879ea3531e643fd927c99eb1a4c3604cc789a23eba42fc5b90b6e217a3cfc80917691e763ce8cc7199a1e6c660479da3521e7c3ce8cf4a54f048c06552a5a0ea49fa951c6df19f14a862c58b80a53f4704065529d8b7216dc2f885f307da098c1ca529b83d62aba57fcaeb0be217cc55783d115fd4a661e983cf157d4a5e567929583d62ec2949c1c901954a460ec80f4a51f016c93b528d879a2db2945c0a504b94a2613885750aee15e42b38c1724c6210415e8c028473016c11c52878be22052932c5ef0be602a4932528588ce14aa932c13724c94a0e32c8680a503047c073527f80ba49da93ec5f117762ee43fe8baea4f7197c2f785f10d361bca93cc81518e549de32e8236a4eb2b4c939cbb524e307ac548526f93f62b4c0f48a90a4db27540f389caa4d7017432d8236a4d32bf41d28aeaa4cf1a0447a8878a4cb018408e52638aea15dc2bc8567184a0afc60b52618be6497e57b8aaf24bb07ac53043838706097292dc03b07fe3f8c066525980663e628f9c6590c6647cc92bc0391f31495622d8fdea4a7107c27d84d8a4a31d5c3ff87d6a49f1c6417c5215808604dc90a524d8d361b4a09ec4e709de04f429650e38ff2438a888c5e32221492e2308645009210628b9c58522e549262c584fb0bf502c60a980b10055491e2c591378b9e17ea4b3c5010dbe259c3eb855d0abe17ec89b84d692cf259c4b488d7111e135c2ad85faa45f16640468179036145c62c5851303113bae024864508c2105a764c6a10c9a0a5c36b4b038cf219dc5814295852a01340764e858bc2178c80d4dc388661a126a6c64b0c9e1f22531ca990cf2298a573c50722e129a6534867714c52b96573867715c92cc66ea8f9b1b412cb62f186cb0f99) (q (ReplayFast.packedGroup 6 0x13029afc5cf234b16348d2535d8e621572983c765260d4d6e378933e914b154445288bea6b319dc2c888f70ef2157c7ce4ca187a63282477c6790cee2bba46bc8d726b11ac635888ef124e1b929acc5870ba615029abc19526152ac655885c6a1571d9c85553558a6e4d4e3b08580a6a31d941ee915ea69f192c209534d8eb2477a9a5c4250a42469a9a4c7430e7e18aa8b7c58722dd4d1e28490a89f7f19e42ae4ab18f222ac41c986ab8d56123227cc4f91f7d4d168418440a6873cfc24c8ddca6831b7499f45318cee14c21a5c34b0b0106e61fa81b8a65742fc995512d907a20ca3bcc8f721061de48968440a67f1d941f387f4a67b1aec250449b87f2126a99dc8af00b6086299cc72b0f4d4cde3a1873f10dd4cd640b87eea6671d0445f53318e821b343e747739766205c2ec872d0d6e428c3b98bb4a65f14847dc532d8cee1424386532b8f9a1f2c39e8fa6a653076426d48d791ae238a3a5c6290e954c9e02692eca2cf183c8b353258426091297fc60f25fd1a168d98684a647185c30f8686a2af043c292502b8b0e449a612c3cb20552bb62c38c2526061dfc7e18aed128e455a89ccc7318a60c1c6584f7b80aa44e2463c6771ef516a646385a8a64335342095231883648c298fc41b0d0d41163089044a63b0cbc98dc05104554c663248c38a62f1aec387531588ce1a32989c05104594c460aa82faa61f1d9c3b08fa6a15f1424857530d8c2e189436b530b885233c2251c6a104dd127e24f859f09454c2633c8ae49fff11647ff5307847a0d62982c15506360be2981c58720754c06326822aa5a7171c35292d2a5ff186436952fd8f423e4297dc06101291dce3ab877d0ee54be6328829d18754bde14f86d881d30a3c0744749a5de1d2297ac7650fe54bce15286d8a5e319243258556a5df184c31086d29797161c2c88bca8f473f0c81d422d8c9a08b23b9c7a30ee503a605680e8a297040c8a5426984d20e4a976c65104551d263248748a5d710b427752e98f0a1f32973c10f09d54b962f7842519e14b8e33e85d307f64352970c58d0b9a1cc47e252df8e563f1296ec3d1205546fe1d191bea5b73d44788827b1f1513d627a8b9ea26711c4899846ea36f192c8db52d9884a122296bc065012d3f1628383fb1f8a17ea96ac4eb09de109429652d38de21232558c5f10f222ac41c951e38c22478a501c5071405153e2cb854ea5a319443e752cf928606c2960d0490ab942be8578776a57b1cb435b85a091df1ad435888ee8f4741243d14f298eb21d5c5ad4b3b9e521cb43958b3a9e532d043988baa9c4738b470b82731c453bb67768f011e520dac79d4eeda57a3be41b38eeca57b0dbc1b48f22a56b09bc308822ca5570fd429a858094d31aec3854a6394c619f4534527b8b9a35d293cc5f10a6617843c28f9e81bb035c06e802aa19716640ba90caa1ab161c86a51bb85760adc3fa4107820e08f48dd52659c1a0c246eb524d85d6481a909c5650ae606c2903c19102b547c60ca8070a39b166c04990a0a38748a411386510f8d42762b4909ca37710a403851a788e611b4322901aa33f01840218096a1233c44796836b1ea11dc63ab90908abb1dc42ae87789fdf1d5c36f87dd1fde4732894c5d30b0e19dc1fd90d5a1aa1de2891c5870e5615043bc83f9242543ee0ca808b036123a608788bd8a4243ea26cc7570f021b7c88f41d78bda11e420f8441117a426c47481d709b143760cf83e503c5433e08786f109d9433636f84f70e1541de2e991a692cf200c4b350678b1a467a827c5d9238535de2c58d76a053163486646078b0a181a4acc58b12b130e63508c38848308141205007828e0b3a771c643201116560cc81dc8a631654860414f8a62053a410c531104130b62e58c2c8f57193c3d54295815a0a5275dc04704493a3e0cf9128843707ec10d490580762412740c33b23752c8e2cb8b228fb31d5c3ec4dcd89da13ac21692069a5735d42898901126e1c3a678c533209d334e39590670a81334627d841f09ad138e2e380b509c5333e3ab90770591019e03384510861330e0df85f30f16178c2e34cbd837e077265cc78112cd32ce30e86150d0d32764b186db059132366468d2b049609347404c618a46318264cc75723e1006600c86150451324e2e287cc991b35f477182471d75274e3ac85cd13a531de7478dcc98df082c6e282811b690e161c285c698d717c429a83f5188b1d946224c6187e60fd4049859b08d931563158c37136931160cb858098730a4436b4c37901626aa1b6c0ad06d91226081848909d130c692686d30d3a1fb2616c5830bf530962ea91230a89306628890dc8f57153420c47a587c2444a351c65f0d4618aa2d0c7a50b421eaa604c58d219d217e2ca90072181204e00d80e48997013c3259028875f07c44e14201875e0bfc2f885f3188a132c15b82b1057a0afc409820f1812217c62a8319065e0cc41f6833f102a0802604ccc3193a09ec13c8cf124723092601cacb13aa07dc527481389960afc1588c45075e17c4107881310be20546674bed992609cc65c4813998632741398c6e8997132c1d7820f10260ad46688c450be2217c40a8cd497cf2b345a7c1eb1515217e2f7885f10021ffc5d7485f976e1b7c5d04813996616e42db8c8d0726318413c8c18899717c426588128aef49c456944cb8996) (ReplayFast.packedGroup 6 0x2ebc5178af70cee1d640c7852f135226943e985910bda450c4a68853126e10843584a2f86b62d4a430d14314c1076e95d82311f8247140d99003145e0d6c794934b174a2ed45a9858707a6063c5d7931f10c2206c0ed87dd01e21b7436f932f17394d2e0f591c4a00747148018a2ea20f410c883802aa62f23dc98b500383d6400c5d7531f928a4c5e96f8af6a6170e8410752df8cf24302801d2bb06b62d4c1188fc1174a161c5c88af70cf243044a6893720064af698b924d859a083a8f4c19102e606c2801c4f109ee400c5ce4a2f945e47128efc6df150947165458231257646fc2c38a831512143490d88ff11ee1c2495d835b14f21d642c38776a37f3f04543471b87b21c6a8d6c1630a8946a67cf80eca33722fc2ab85971fbd4616289850d16f945be27d8b9ea2d7192c80d5135a67e1b743789134a253148c5c1512382aa3eae02881868837106c43a8fab0f8d1eae02987aaa1b310bc0384879915a21e2862c6772189433e2a890d9117d42be2f180e10da24dca84fc05104490df61be821e98d705cc92646a5a696040c7de42f18b3605e49b642c3832e0f743b2906922be166c63585f10f1614cc59185e119e24c2c917842720861a9416182f10c5541a6104820506b1416e2f085330f161ee41bd906911214106160933e82cb059481f503b8e7a44f20d0c1a1260d409e33c870ca00710948674107811206840834f9d8412081c1c64c319a9a406a604c73d26d52bb63a2905a92130af43fa48998cf246b42ae47a3918624022d2cab51f3908c611891a9176508c62f682310b4a14bc3958587257622646048baf12122d4c0c787590f46147c2918b9d1706107c33b916a8f47161c39585d50f462e0c33b8aec8f47161c39585d50126166c3d14909a57630245d78817113216942f6890906b62cf2484c58702ce19b4484877f176a428c5b2455986b62bdc2ac8b3c981307ac44c4b0386b64aea3d1d0ff0ce21dbc3b9894702ba1e8a44cd2bb0b4a1cac2ea8a89151622645408d7512b323fc47b895891331cac0498b03113229e2581c59b0b0e1cac2ea8197036229840ae8fbf204e40ea576c76f22de251c1fc8fc30db64e0481d81cb0b41169695d85a5113b2e943a5c1eb150d169611885ed0bbe1d2c44e85dd15da28bc2c88b0303d62cf45a98baf0e5a0eac0c78759219219dc8ef89470d5e1ae436d820f0f4e03842d28853083e4dcc5ce4b03902e16640bd868d117e07ac5d78b031cde0cb48e24aed913a1774118874b102e0d6c3468a2f0b2207ac59e8baf16061cb41d58f59199e0f0c8518bb4913b08c43a58a89151616342e7889d11fe23dc5768a790eb235dc540474b8a461d2a576c35b14ee29843968fbe913b17ec6ba84f115021d2e11a817902f622e48f4889d0c861d2a517c1eb170523b65119042913b16642ef8533046a1014049936102ea11b42ba81b91f3e12148574773a13a4dc423642c38eca0f748af835905860e5a384ca8b0cf229822acd095204e3efa118d37d0462156451f8a8917222e942ee8baf0d6e1c245a987590b0e1cac2ee91df0396466a384c72b175e44a45c1859b01261adc2c3819703620d6c0ae8b3d0ee62bb22acc73526fa08c42ac81eb0b9e163454387091516024c2cd850d0bf6302447e88ff02ba3f0c47b9123036122663ac909e8e6b07ac54147098b9e163454392df1501156695c8a16846308c42ac8a8917222cf41d5872d175e4af44ad88f71f7e2bda2acc2310b1a07ac2e78a8314ee1cb440b8a8b0a1a17ec47d88fd11fe206c36d88f7208246148648a7b1522428c53c440ba19600aa118c81711324ae40f5835b17222ebc57b8b530d6e19e41188b65081625144a6881b126e1cd45da83e11f6e1b743788709091313dc5ce440b91324ae40bd81eb17222ebc1ad8af716a608c45b2924d0cf21adc4d389ab0b3217740d988170bda450c860855d17061564391809321f622fc2aa9155213a16c4205840d005622745da877d0e6a258c4758479173a1484244489d98624c7c7c84231831e19e44d489a50bba06cc2f683a50efe0f34118904f228643044aa895d1706156443088ed03b611dc23c80f1117a2e7244cd37d1512285c5418a8b0b1a173c1ad87298a1a298453c85fb0cf21d64517434584d60b2a118c77f031e0e940d98759079a0d0c16c85dd128a251c4308899113a1b6c0ed834506e63f2c8df87a904621a54052825d0e52400a9c2c64b0c92224289ad13515094e0e0258180a7031abc35c84c526ff0384107537d83de079c54449498a3e2522996c1eb14ed4b8e33b867d15f1497633e925c96ef07ac5404b738c321b525b7cb6f0a2613ec5bb4b6f96de14045b9509f8b36173c2c6919b19a646940ae83f909e2427a40fd0e3103e4c0a857c523080a130a034c06b00d11ac633c92e3215e107c99687270d614dee030802aa6f3166c2918472a15f164485751438b22450a9bbc5870e564322926c1c1249945268a484c2a6eb1d941f393348e8f1d1c2078556962b2c542d053738902147c263537187f243528ccc58723314dbe7cf848c91af0fec46b914ca6db10344a191fd2422015a8a6c4f322994dae437933ea607175498153698cfa15728f4c405012647a29b3c8b9080a024c2918902a6cb410c2e34443888623fa9b1c48304da1ab29b0c5c10b6222e420291630c92))))) (q (q (q (ReplayFast.packedGroup 6 0x4b625e8c3fb17a12dfe0908d66969f173c8234b038d7a128255ac4850175244e48989eb0a322e12517ccb704e632424acc4c9098a1204295492f9d263b0413e8db89227145428989f4916f0bbc9034853821e1dc628f874b890213aa394c6d10f9d1b9e42c88b68bdb17bc82b459f88221542223d06f0f9d110e7a887a11f150c564598912858701ec2244231890214748ac41db87c21ba20d9c231257606cc2f181db0bda0b0c0398443167a0c540d58af70cfa2a242238ba507bb1cc41ee444795ee19f44d389ab0866178c2cc88e10aa21c8c39e874107f2111c20e841f173a147c3a986e7102a1a34517431595ee19f44d389ab00e6038406c8143026e2a24107889b074e083418a8ba50b3205d447085510e460fe42568447083a107c3944443888617b40ed8b4f0a264cb40f58b0314c1110e2f6835d25760b0c0d58231257606cc0ed82c30b3214cc03985910bc623842a8872307e60fe4221859f25c61574223894d083a230c22584f10a26218426389ad0bde1b143a5459f858617b40ed84330366050c34692e303d6214a221c3f90b2212042cf84470cfa298457985d109f6110c92444478b22157455a84468b3f120c24085b507e614cc20e841f133e1d2a1eed0951f86251c2ae42c38bda167c59e82c3174a1cc45d78af712b23efa161c5ed06ba4aec2cc85ed214205e42cf81b315ee076c219868d134e26ac54490cb175e19dc59e8231032e0f741618b9d0a3e12040a48a23125d0b0e11881b32576167c5d781db0cee16442f1841f09fa0b0c49a87710e1a2ed458fc6dd0ab10f7607080d9041e089401583a7041a31a47508ebd077e20541ee905b260d25664a38fc3212a2a222cfc5ed0b3e0d72430c51322dd167e0f581b310c2147c27885ed03b608c42f192bb0b3e256453b8b03950e1cc461683b326d1256657c8af512b22b8a2cfc59915162a149ac88d511fe35d42cf8cd10dba1b7c2ac8a9090c34aec0ed85ed036607ac971819710c22a2c53b8a870a262566398895918592186219868d10a60524865922f12f225dc8fc485381c2037c5308a8b14ee083c1128513041a3aca417cd711d66091c76d474b832e166420785810ec23eca2f6cb0304624aec7e0874b16a62e9429785ed175d1dde1d08b648bdb076c33b8759031e16440d985ed10a6107420f8b9d0a3e12043a982c109d11d2e0f58b0304624aec7e081db150e2a2c2e58d7511fe23dc3bb472989d22e72352c23d23e115663c2933e8a8b45b42a241dba57606cc39481db0126148c3528559105e2cf45a98ba50e62161c86489471f8642543a5482f8ab21a940d981db0a464aec049872903d61d2a2acc6a50e524aec4178b3d175e2e943988559151120be95d81db0126166c0cb81b102ba1a9439481eb14ee2a2c543889914c11a960d981db0a464aec2cd80930e5217b41ad86a510c22d4c5d78ba5031e175c58f815d15ee161c29787590cf220ba58fd2bb0366024c2cd89a723d2148c63090fb213a11b4204802b01b241e2430c1eb0d4b4aec0ed80930b360d6c11881b30a461ca42f691bf151629e454485cb031e1a940ae87590b0e14bc5458a610e1220be96f8853128e10747e191308d4b161c4bb8a890126166c1ad8a7923d2148c63090fb213a298423692df0812253c015888f0d4a30b42808a848ee714045bf474b8b3617b453b8a79150e2a24398818f0eb2161c2e5912721fe057433887728e534aec2cc81b326ce076e5bb8b8283671ca40d9874b03b62cf45448ba50e6242547e1894726d22bda3eec573032a352a3a5c7290e962e423bcc42b0b011d2e11885e1257606cc39492e3175e14242cc9359126a4af2394c7350ef21ca40d992e10e951ca639a858d0b9a06cc28385fb0e5223fc0f588f714f21d646bb8a8a8ef3076c996477790c229e2394c7350b9a4aec0d982310e5249c43ab85070b1a17ec47f88f724ba1dda394c5e10b32065c29985f10eca160420e92e30e6a163428385cd0bf623fc161c5990ef106ce0ed81b30e522e445da8b3d15121d5c16181db06ba4aec3948b8304621784591853303662ed43ab859b01262e440cb8af70fba156c40a8baf163e19e45ce84f70dbe11e4417911f09b21abc35d877b16ca1f34678c3bb041d1f7695d87291706065c57b8231164614cc0d98bb50eae166c0498b91175e19e43bb89452136206c58f8b9d09ee1b7c23c93290fb92c7e2f7908b15df46cc343472983661ca2463c73120cd1ca639a81eb0b9a1634548870915161d5c28691a283671ca40d98b8285872e942c38167235506ce0ed835d25762a240ed8b3d17222ebc0d98ba50e6215620d9d2bb0126166c0cb81b102ba1d940d982310f0a17c429982c319e22c7c5b2841d173a0e7446388d30782488c92648c789ee4d044a84729a5761ca40498b768e531ca439a48998b1a172c39888988e53231c0f585cd0b1a1ca454548c783b617344638aef03b62d3c0f5850d2576166c850815d150e40a453b4aef8b1a2cd45778b851702461439885fb07663efa463d2bb032e16642f887650a66160420e82310f0a07ac46344f58a1a13d2463c5cd0b1a2a2c28685fb11f6426c89a46b1867e0d720edc1db26962e4495d82311f822e9454486b1175e19dc40a84330d1a231c20a915302ee28be70281c91cdd1ac695d82311f824d2c5d281db1722) (ReplayFast.packedGroup 6 0x24f6249812f13f91b9e19892288c1b1b9c0b84257927a095c306501f8a7e00fc0a687130616407a48ec53f007e1c4c185891ca7d7451448c53e99fca033a9f3ce8f0b8a44629f2c10b21b94f8e872858089b7136c6164ac18f022b029f0c3cd16cd0ba63c382e8a7bf178c36893a6a393058c2a151c5837e171a1c5c389071546b62eb91aca2574724895417d82fa471227cc5db018a13e29eec5e10b8d4f6e2e185b30a46102406f84c2a283178c36891409fef19441c683251fed2bbe3238aeea5b3194496c4b098ffe2004584516f8c6245ba9ecc1bf0f220f8c1c9538b8cba1a5c9c54605a0223f4c5e486050a914f5e2ba85690afa15bc8d984570d114f567828e7d049620ba782c20b049a20ba6a0cf05087a3502692c0351a494f4e1f5811b0fea17042e284ef0afa079276dcedb100e202c5dc502b8e6240aa56acfd70d422b5413753d18d2a028c0698feb9fd609729e7c209040e0e5a9e6c53705f54f2e0c981dca79322ec41c80809fc73f8c06953c7887a496a622c5f118894dbe9b785c6a5a7126492d4b738c1e2dca59dcb3b177a2ea43998b3e8fbb06443ee47e18be21f8496953c58cc23f3e7e7868c9f434f147d08f490dea3d2a9e2cf4d1eaa1c0c7ad530382720772472c72b1f96239498153c3837a077297ed2fd1f25315632f869b18a948c63c29230a783022c04882698056410c13453bf810e024c0d49174a77706ac9dd4239806608e483a8f98a77b0a6c75d53bb808a04ec97d53b98c720a0c92b4c19832632f2498c6df0a0a1df460c893112a3426c40d8951276f157c3eb476f90061d5c3b74cb78bba0eb465b53b5808a061a9d9c53d209d4ec61eb921aa75f1dfc1d281b706e14eb60df93aca1e743cc31553ad87be3eea26dc4db11f54eae7af8ea904ee3bfa9d4cff112a54e9e3c583bb0f994e964138886a747250c86753a181b6038c015535f833e077a478c3ef11e140f681e8548a59b4bc42ab88bf097a165c8924c7b8a6a14dc2dd85bd18f51cee31d873aa54b1ff45d78bb50ff62eca945c69525154186248843907fd4056346864320be0c7438c86872366165c3a7473b8a7e417480a873a9e4b1be4268851a88a7114c3464e978ada0d4c0364d779aee4cb440587ff1769399614d8329044d01b6006824500da160272cc4611785395e952821c9b4f0d441b08da701261a326d3c3510cc2300c1f58da69c97201c9af4c039806391672292cd139539160f481eb13e5371600d8013012d0c067228dc51cae0c3c1808e589c8b39147258ea706163a52725c30306223a5a722ce451c8e0c147254e579b8a395c1848e649b8b0c4c18683071e4936d600d80130129369e830922098df369c637820e9b4f083c6e28db5050a09ec6d3539f807e4db29cec6f919e94e6e0a082ce9fa305040218fd0a73306bc234809aa72f05340b6539588c61a329c9c63d062600f410e5391814a21049c7c0f71096221a9c6c63304394e2e11b800904b94e262cd81b90056022c2365387823643729c0c195020a07729bec0930b36177c20282350a460bc423681750372036487c5373947e07dc4e1473784ee1cda9b8c9e103ee2cf24a0c14d0a7e1c4c0b689410e714db60b686e708054d9e0a68168a26744cc29643af944a0ebc51f5361a6c24d9c72683031d314d9e18683011cb54d867548e67060e3c9a9a5cd5f087a3d1a9a0c42708e10c9e1938f9a890f121c277532d977620045d74d779aee2ec2586cb0d15ed4ca6008801d030e43ea7f7c4f71fdd4c7e0a981c4a6374bfc82c4b0f8b9617342e88a9e961b2c344058807161d2c4e3db8720961b2c344048b1292bf1d644af51a38b1a468a3b7c58d0cee35d41d9876ea613011c983c64704552d0e29c8533030d1ed63e287b495cb4c24572867d16854b3e2cc8179259d4bae38c82f6a5b30cec98d52bd80b200bc0908082a56b18bc32d843f0e061a02938c631115e49761ff88b310e12ac61f181bf0f2217c4558518b89c6462a83fc59920fd47162cb936c8d531aa4137517182160f6a26dd09b1036136a18fc31f05260de48b882fb00424ad2724c037039e032a6d7c33125d9366e05080ce93d327a47248d9b007e36ba724c037007639225a3c53f06262d1a8dfc21322e92b5e1ec835e82d72b5c0b5510982a605fa3a8c5330a6e1d4226ec7650fe9136e26e84db0abe44228d5c19303c51a2e32191670d15096e34b825aa33f29dc59e81eb157545ee00a801105f2186c1225171802a004c1bc829304de188417d516f887a0ffa8b6c27b05c1257e2c6895e90c32eb44018ba6823304644304b17962e4daa45bcb6d0dbe2d9a0e0c1c1116d44f63b0913c979716345e550778b0a41da8afc137233d43ee2cd90fa8b2b06ec2ca50ef8b2243ba876c4fd21d9346e2c88d1aa26b17848bd5131900645c24b0c59112c12ae62798ab89973200c65c512ba2561fca893c4830d593db64fd880313e93dae7b68f6b0dea3da2377c6ef09dd43fe1f0915ea11719ec695507980f619ec6bf505b87ee0fcc26447a98efa1ea282bc5390a6e0be2801c6f110a53ece13580ba9db72ef44048bb69aef2efc6b3c803176d1ff63fe8bc110122eea3fec8030ffa2ee26a5c42b09d133467de82c10461218624092ea8ee71dcc4308b848ee7144c3b94cb78d721ea2634c76507ce41a49b54c618a42)) (q (ReplayFast.packedGroup 6 0xa94607812113f5146ea31947521b62b7c94e8c0f28f22fa4019851b0c7a51c410e886310d6404441b947b18ea16f42b891bb102951ee02d88af192a1a341678433023e020aa3cd0db28ea518c56f929d2736303a94ec28304fe325c3de8c86a1b751d428d863d21b63254a3c8249049a321c63a8be9061e0b3c15c811f028230bc60780a104fe4a7286dd4630b7e16f42dd85350a7215c43469323102a0b3c8dd8c75048e2fa4044813b0282023c86d5479992a09241268c7517d251d4a3187bd192e16fc2b9947905720504a355479981e0a0c107547786562d0aa3ac81728c7518c6bb8ca2a8c716f42b887ef057e1fb29b9c36505c549c621e92708a37327c9b983330a36458464382cf041e09fca3a8c0ea6e7327c28d86490a6e14cc3a75161865a518a28dcc9f041e146c6438c970506303c1968b430b7e15cca3a93731806010c8b081dca6e72fa462085730aca06c40d29373142d51d62df85730aca4c0c0a081b1255d51ce29b853328b551c617f8313168631028c3c5370a6a19048c3546f824e020aa36c53f193d2d0e0258b42a8c71f04a3151498b7614cc2d69149082951ae0ee8c02a6f7010c29a853901524dea4ffc52713fe324228dc28104e6325a1c7c3ff071e146aa2bc12928ad51560929454a8af1244a2b54698cba49fc43cc8790dc5519e268927f10ee212c07b54658932335aa31c6490ea1518624a8cdaa8bf145428c8bc69dd33ba47c9824b1b09402e2c2900a978b2f14288850d14012f164fe851917893dfea2f8df51ee612547bf493d887224f2a2fd45f1f16124c704545f892212646fe545d97120fec5d5545b8c861d3a4e0c033042e27040424ff584663fd417043878d2e4a3c7fa825c870b0e1c1c25459805e04bc041545580ba5152a2bd06108723f8446e8f24a8ab0284426504b8ec2412aa29ca3f13e607cc5445101886e45f240ec5cf0b1a20748805451887a1002498c7fb12611cee01f873a9d2f15fc74b41db8f22076a938c03524e12f462848bd09133202c44c4cd38baa334a876c41f21d945f6020917ca8870a4ca21501f8c76407a8e4c5892391418631b9060969f201c5a747378c721cda7e2c5cd1f89100e31f8402a06b0a5c81a42e386160b8aa01c347280534960398d24a35b16248d6505d8c764172880c7f9220140ee3c9903a83430f9c0d0544f808e36ba91cc29d19f11aae1549238817302e435541d789e6075a5e8c58717a115162c3854489b31ffc26c4cd38b0e334a876c58521d944d62cc9134960717645814fef8ffe3fba8cbc5d3232d40ee3b0903a8e371d9c38d44038082100aa26c193245e255a89ec7932279512e34a80a31162421445d8fd31242210c12f86c3074a034a8bec63f22fa086aa24c051065e0892900c04f099612f49009178a88f00e424a8125019d0c86190837b02b20f1aa20d44113995116183830b1d89167e2ef859ea8870ca4a2140b38be6171c2b981de804b081c009802501663f22a21c227044a1844009826ea88307cc0fa8a06a87f18e492c543d8b3602440d8543b898e14ac20484c8a87303d4a1ac84510754aee5688ac90e562b3a957d2bb255d4f4e37893d2a1bf1bc40c983eb02364f4c0f2857b21bd3f660d98c028b4f169c7ec433b91220cec2a8490fa86a243aa1bd117286b15fc7e35433812611c24b3c5cd08f21df44b347d78dbe1d743eb50b18cf642c2659c59b07e60fd4659846a961707dc4f84b0996122c2a7eac72b0f4d30de2648145098126867608e0904ea3c624c6c53507ea16646224985930a50cc4b94985935626d42c6898d134226c461b8501130a50d42fd88ff11ee4b7c7ea4985936a26c461b89849fab4f944ca4985836626123d3c7a70db63f52a1ac5d112f13f162c18fc4a86726ac0fb8978a8630e9482754118b8a1f1a8b4c18b22d2227a649c5990aa12f662cc941095bb16f42db85809427284c56e80f317b12c462d98c9296172c444058b0a866f0a6c19b542f8bc22242a16c015038911d623a942b915a2222a14c76510292136349884c866b014419a8224a84f0a2c8ce5425896a039a372c6970dc9508e028822888ff107c210847ea2071fe4871872b220540060fe865d200150860d28d5ea83f1d6433c8501234550760e681cb1b41506e2f185ec92a31b7c4a844db8a021b7c26d54198bfe0d72a0bc1dd0b86242a20dc7850835250e49c8943012950560b3941485d31cfc17454158bae1d5c81554138b861302a08c17b0aa9503e1f5940d821646aa9a6c193021607729a2c11b1655475e2c3872b269941d683a9258a37f48448dc5019a03246fa46ac53923ad0c9e38c8326866f0cdc919476d91aa1db49a2516f806a45baa05c523098d2ae61fd8ab8a81306b40d38580a80f48a491987c8a80b046c173540386ea0c5c17b540180ba2f249ffc0f5109621da7ffc4b51ffd4ff63229124a71f0294268938f04c14fee2c083552649244632c868112224044457484d8df2197426880f70dc622b442653f9828a0b3a9e4c059006a18dc21c906102524f229fbc1ff014a016440c536d8a7e18dc0a689410d7a4db29fac5991121499e1259266a7e7010c0a09160a4cf196c21e80350c6e49c445786bb24cd417601f905c8c1b409401f853f0c194fc603181a901290b8e0a682e287ab02a41ea53ef83560d8a9f6c04922f1) (q (ReplayFast.packedGroup 6 0x303e0f58ad097ff1914321889095b32ffc0fa8c0f17fe1e140f38ad8981f1714747835e97ff1e145224be983d62eca5bcc015012d2aa60908d308fc71f8c7b14a738b8a3a3c1ae4a4994923b4252fc89b036122962cc88a494bb17147d84a49849a39e24ffc19f021607924e8c5392799262635b8a7092df0f7c8a3460b8c1651946724869990231c41238bfe90b3312c679853f19b50ca691d8328905316ec29985ad1ef6216c22c84c68fab00e401b8c3c8ea314cc2b7856522d64d3c02484728c17124ca30451b8c160972194c32917d5061618a8680813f027c62b851b053616fc2de85370a72061418c82fb05f214d61a38392830b027c62b851b053e325c14d8c87053a303c0c28be90b7a16ec29985ad190a14d419783311882327c3e781cf0f42407c6478f7b10b604b4263852313a114d604f8c570a360a6c6438c850a6a0a7c64b829d181e16ec2d6900d191e132424c8b368a6b027c62b8303060a310496c8c9e8a37027c62b9013193e146c04f944918ad146e04f8c570b7e16f42998c411fba323c29f851b192a191c67c8d111cca303c18c8c87190a0e540e7901f14fe0e8c539451b9882027c62b8fdd191e14fc0c285730aca06c42b78565030a19c42388be9191e10f429981a51491061604f8c57008e16fc2de85330b5a36bc64f81851882146c8ce8ebb1fba19341948319191e325c3e78c87190a0e5429f87a1203e4c2c5bc451b813e315c0c28c41008e36bc64f85bd0b7614cc2d6829d05360a7c6078c87192e1f3c3d081cf155214fc6478f7b10b6116c2634185808e14cc29c832f0356061204fc09f188251d43ea41698a6614e40c0409f8b7e15cc04f81dd185e16f42dd856f0ae205a463a82bb193613bc15b91bb191607645638acd0dbe2b4a0b4c09f185e00f44148c950492196c02e918710c6404411b409f905232543a8803d230e21ac842886910b2146c04f8c8f0faa14d464f813b00c220a464a8633012a025c0d1843307fe05a49bd8c0f0392126464b9161190e0c3452e9367063a32120b4c03d230e21a442c8535193e0824642814d060e26240b4832d0396321a28dc09f191e1f5429a8c9f0b7e16f40218c0f039227fc28d8499192e4584643830d14ba0af418e8c8b072e32141b38a5e8a3700f428d87d5027627fc8c3886b1fca21a442c8043181e07242d6809f04e216ec4b7843301a6002c04d8a65034613241518c87061a05a24ffc8290ea232524b7c09f191e146c4148c9504e245f43a8c2492539027e28d87d50a6a327c09d803d1052325431982710a6e14cc29c8049229e193c22d901b1922123c04f821f05fe0c1c1868751190a321c1dd82fa813f1f540248829192a21ac4368fe511ea027c1028c7504924fa44b7409f8faa436c04f45358faa14d409d89fe968f01248b549ff985e14d408f851b04e200f44148c950c660c4c10f886b1fca1f540a08c0f01424a4a29ac51b04e200f44148c950c660c4c10f886d11ea21ac7f2886320221f544ff8c8f009239245a38c750492196ca36896f28c6027e3ea851b04e214d429c806126f600ac607809f019d51b64148c950cb609249f49463985e017411b53e98faa01244148c950a66018404b843308b62a7c64881310e06303c2658c96968f1f54024820500ca025c22d8c91168e04aca314b478a6a14e43ea8049040a0194015809f0a3609c44148c950c66087c4358fe50a66033c60780db2036183c5a34e498faa01244148c950a66123c87b901b22d610cc22d860f0c2e325c6488703092a303c9bd8c2f02562a7c63a8b478faa0194122809506b6278254fc6330492196c34049ff8a3609c401e8829192a18cc189821f10d6421443488590faa14fc812905d0866123c29993e913e120a63ea851b04e214cc9258c8f008218fc54f8b47188227fc7248c9f0a7e27c4189821f10d64214414902520ba123c21993e9813637140d18171018a47446074e49865a51ca5a3ca9f0faa14cc9258c8f0c7e010428d82710a7206ac022818501360bfc2198467043e3244435908507fe12442498c97054a303a4ffcc87153e1f54299924b191e18fc020851b04e20c3410f886910b227fc64884670136068c0e5936702e2321429f8c9f063a51ca4ffc4f10a3609c43ea85332496323c020863f190e0c3410f886b210a3f9454f85bb0b5a27fc5a38c0f0986073c24989cd07fe145c5504b478b7616b402182a50152130407349ff89e2323c13885bb0ade16b461784e9168e303c1528c97098212441ff843313fd2d1e09280a11c912a7e3ea85332496323c31f80410a3609c408f9471181e51d46208a9f190e0c3409d8147043e30bc648886b0142124c9f44a9f8faa2a7c0a38c90953f1f54a3894751882303c299924b191e07242dd85ad09e2124c2618b47153e0cb4a3654758a6614e40d58045030151c60a087d4968f1f54299924b191e51cc5a38c9ea8c730bc86dd37b0262303a72bc4330135328e1898e568fab2fa465187d521b5328e166851a8fab2fa41238c750b7a15c43ea91bb102a328a94ec2b918e9436e019918710c6404486d8c2f024e275a8c3c51b04e23e6410b863d0c660bfc64f94731929436e16082b919364a3c63a4a138cbe461a3eac51b0b7e16f42dd856f0ae215cc1238c75057246ec15d82b7185e326c2778c8b03ca1f5450986f7192e) (ReplayFast.packedGroup 6 0x169627e85a52031407e80f90391d420a146d9503985020a0c6ef501f9bfe3ae413f8f528b47447c2d19120a033164c03e90b085eb17cc17c82f520ae1c7c8e2500b96662d041d28a769d1f3674731827d1ca139966af8ea9049a3d62724ca230902327a695ca1d244d33d62d9839499cf1d648d14ce58b3206ac9d14ce38a6647f48d447698e2a1da266bc1af277d08b611691b90f91327e008801b01d9327602d865b23b1326e2b4856b0cdd325e3c58394992b0fd41fb84e7130932461759038991f1aa43e64761815a1d82645c0ad04dd321e2e9900a990b17843c3873d0f95295634b938e943b008400a80ec8ec3010c07646298a664f72179c6290ec20bcc0154721943a29540f78aa685e70bcc3904c7fa28a3f2263cc50907f6127a636c8032431316e2c685fa8aaf17842ab4891a37e224262ac01502b241c2626c013245530fe022817e987b19448c44c238b5616dc3e34c1d8dda1d8c87f4bfda7ce0b1c0f14b0996122bea5f9c5c50b66476a3ecc77d193a1f62394c5e30e512fbe02893110c2608aa5f1c60f0c3247ea5f0c78b0772441a5edc5230da213125ebc89f074a4eca5ead00f275d29b62ef91649497170c2d980df0a3e043426180490291270624090bc8d871e441cb43af8c6e1d4445a86c283db0ebc4e081f903da2b2a516cc03255e28ae2bd856b2865061e0a9931f0772061a003cf9f000d28862b8918a94371b2c264487390e629b250ac5e12665284e38c9402938349b41d748f9864a4bb23a9c6f519e91d4631b803b07fd125e37a88f8842b01248a441698b0216ec29985ad255604fc09c84970ea605a46038f7b137a131a0b4c13902762f7409f85bb0a6614e42d68a1b042a45245ea81690866131c13882a30572304c605818100b6091c60281a5061a270210ac13902762f7409f811f002e014c60281a5142608546108a1505721d441238c0a942b2f7460e8473183e1c0c21f8a4a8ea300cc29982b90c8a302c209805b086602144198865287e28b435d8a2a842b08543a84a13827204ec5ee8053180a06942d68017027e307408f85bb098e102410a8c1f087e28da10ac0330572284c6058c2300b6091c03f8215251d05a609c813b17ba00cc09f811f0b7616b48a48bd50866131c15c82b31816027c02d8247010620cc4328169180a06949c98c2722c2304c0e582731429286e09c813b027e14e40d880532292286c2394753892e160409f813902764aac5ed875300a64524239853914374c8c8fc4753827e04ec09c85bb0b5a131c4de81b10ea526f614f8fdc8ea70ae43a947d58c6609347cc47538faa0acc04f80a3091e04ec08f875317c609d4067883b1fa626fc1608bfc8ea704fc159809f0276047c16087d50146123c3a989bd1436033c5f0883b18fe3f4c4df4a1b84ea2f5c61e81a5143e28842808a1a97c3016c3ea80a3019e20fc41d88351fa626fc6368c4d048e069403f4bd797ae07245f08c4d10c230fa5edc5810272125c09f813b17aa014c0d8810b255d2f5e0e48c3c97ab14cc8d3914896fb016c1238082937f1a5c12e49bd97e6318c673886118f1268e13a827918b50ed630783b49213092c63a4497827604fc2c089bf17e6335c09c85bb0b5a130c236849716fa10f4671813b027e11b434648618146091c13a8386892f04ec09f8581137e2fcc66b8c8708da14cc56e860b17ae125c5c185bb0a6610f41fd8ce3137a284c2738ce717aa1b7c4848bda892f125c24c813b027e2fcc29b853317de10f41fd8d2b19c61fdc4308641134631543f64bef82162dde5bb8ac297af2e9c1fd8b84937f16046438139027e16ec2d684c3027611b46428c8f17de10fc66c8c8b0c16141c279850917ae26fc50984e6991704e409f85bb0b5a130c6458b92991f04fc09c85bb0b5a130c2498b93027204fc2dd85ad0986322e2898b90990f04e409f85bb0b5a130c09d846d183a2f7460d8439190b2df45c1850d170932062f184c698eb00bc99d4c578c8e1a1a620c5e3098530be6fe812d1af129264c291f50de51e3e4048a4886df354469e836f1a911e363c6878f10de47ea52ecf3d14ba3c9a5a7c011222929761b78efe949314349d8904e93231a347ac47e3949234c2384c7e30e1217144c8833f06bd26469578e8f146207d45a9498f84ea49324afc19720320d623f1c7e30e1229744af899118064a5c5a7898f15952d3e39681eb100e2d3c4ad88f7155e3efc56649918b8a0fac7d8498f836620145d748a583d62b3a3f1c785167e229459d874d0f0a1e441e1870914ba257c1d285c5233e2cf47d888070fc522964c789910e121e343c285c50b6222940ba8179233e4dc40c9938120a129ce855862a92bf1e443848b650f2207ac5398abe8e131c242e28a5d0f2229ec53b8a8d0fee2a244af8a791d1e2b667ec8a4e8e1329dc52e8a8d0e5a1e4453d839f15b2285c3c283c30f1a16c43849311114a315a384c78514ba1e441e18ad9142e29dc53d839f18ea2a34396897912ee1e343c785bd0be230bc1698a79032e1c2462091b30c56190c9618f6298eb29dc546872d0b32315e544874d23a9310653b8a8d14f60e7c1e192c31eb11c263848a8c985f29dc5468a7b073e0f0c9618f2695b32a240d18a5d0f2217145468a7b14ee257c53c8e8f255d29763c28a8f185e0fac6178a5d15b130be3c28bb30f0a)))) (q (q (ReplayFast.packedGroup 6 0x4022a4ec64d053e4672a4dc751210a248431b8fe30ea602847b091d31c6152660509497824a51f21c1c3830492525615c8ed687071a5c1c1821aa9273f4c12e5491a3a60aec7188ed7291f0924a46c60510c6086a7f1c03b1fc60ffaa45c29f07f241ec2375463825a0352a2bd43328c63d643ea945710d5518ea19864118723bfca3180cb107e3f6c92c8247291322a476b5463823e04842948e3109c20ae4a315487825e124c92d54859d52357c01d84990ea20a0c8be88bb048e210c76b944729070ae47185481886e0ffa501c6951dfd27f64fe850d140551f621b947c9fcf03547f3939ca8ff051c296547d892618c492d53c78c5e12649e3543381460284a198efe941314b47a8812f092a27f6504851313f951ee3259124a7fb10fc21c8f5927fa3d1aa3cc49509263d7c9f68f46a23b3534320911ca8eb19ec4c85473824638c2a38c49509323d44a36c45b1e8d5096a128de6a8cb0a7c73254639ec251864308ed6a8af3f9409680caa8a33d1c24c812d1399511e0508121019550ce1598e30a8632e445d283fb17050f4e5da83d316a550960968d5ea3bf477c54854218d2e211c7f9825d280b09c4167540194f62a441e78a7894af16cc2d883eb14ad44769a58f5894af44743f74a078a12281a528ca5714b219dc52853e984ea379a54dc2bb1dad298e5318a9aa7bb2a343958a86a5831cac9604b998bb21ea21e8cb9907a22d7a4c4c6b913113f563ab877d1fa9009601284a2a7b32da40d98abea4df49bc56244d788f21b7c27b84d6a76f2b345eb8ac497ab227c1e78bd491a72d8c5b4872b16d5135e2f588eb11a6258c9db84d6a7ab0504a1053cf90a62b128dfc59914de46fc9fa50978cf2425a476c51f090223b42f653b3a7662b2a913c155244d1af635e86b90d762e5a35ecbb90d7a2e4a9e6cb8507f62e4a9e0cea51bc609d477d45a38b464ece5d88fd983a63f622d1d3b303460d8a2c9c4fd0b261d742d153bf823647b22d1c6df083e168a9d9ca3f167a2b2c5da8bb10eae4ecc59e8bb528322d9425d8b531356269c9d753b3a0562e929d8c77f0cd94ebe1f2819310564b3c86d47d98bba1f62604c741181130360cf83e90eca30329d4c7230e5641fc1f153a3859a300a9c7c14103614dc647b9142a6db05dca1e496f837e25ba9b1cfb10b664b3a133c26726914d3e01f936c881748bc205533d866619aa99dc3172171235e2ef907e8edb235c3b6914c996f1df465b5333902e50dc957502b8bae059c815531f89024142961c4810ef2444295ac04f284908e61238238928300fc4a04dcd992a3732955c79526c546f630791bc8ea718bc3a94a1b8bc6286a5edc0e117b54a7601a9456a52f18c4a28481d900e20728ebc283252d474e09f91d2998f1bf46634e978ae63a5a5f7c24b25690c8e1918bee8fab00cc3ea475189321d424ffc3e513fd1b9e14f86e6a393175c8e45061806a41822cfc5990b3d3ffe0278ffe88ff3e749e043f187e211fa883cf9d220d213602e884c968717548eb4911849624423eec5790fb9250631d894085572d0c15552978142511a936c0a528013c160398f04a47701cc9ea44978cb2125a915ce610392377a8fec32d20fd0ce611a8339117147ee1f586e8a3eb05d40e050db832e0f9486d51dba172297a8ecc59902f641fc52f831d21711de62f787670ef1297e0c9882314bd28561fa83f721611e363c285e1142a302445f46e98f1a1ba28d3d1a721b9452e8a5932e8b3f05e42cf49438a66250a828c3df0236414427451d5837e0f7c9e7896ea38b24fc43750f39f9a43ca8d3c17502f245128c5c05508dd461e2748984a2eb3ff436a5165930a47e28b0c5b30b8a4ada8a7c6af162142a628390a8a28f16b42dd84c8a23316fc0f2510b9e923a7c1248ecea1c3043460c48ab8bc622aa869c4c5098e101c88550bd82361d2a85bc11b183140661f2935e9f6719046b44c25883e13cc84d90d2975b0ef48ee4ba78e861b2c8474b7b8bc61e1459687cd0f961b1499b93a896eb192c2374b7187d61fcc8f0898518fd1fce1f593d3023615fc0f145e58fe617943fa46c792a61b1c7f84b6f808637140734b51803a06448ba486f8de226144374b0b828e1312510cb6f16f62dbc5b88b6f09fa2dd23b8c10d0ee12526086894887c72e9c1f18ba892cf0fa40f147ff820a01c22f2c785102d0f8e5d290bd07c62eb43ff858d243223ec40d90190bca2c2c840940d184a2d8a1f1c3e320322e945108fb31616064c85e858d243223fc47b88fb21361e144b390b716a1259e1f4911903c61b74078810d239e2e6a2f2cfb317490f8e5d5914720322e9440b90bd0b1a486424788fb11fa179440d86db28622d8c7d9819307c62eb43ab896721c22e6c1e59404a293067c4ff810b020e4f6c48c5019a0322e928a3cba9174e20145d54bd597aa258a893c67919cd44862e085c30721447e27791178b5e17043e5511581924cf285eca871f6642f49f28b0a84cf099c89350dba3c245140f150bd9f662e3c5d38a2116162d442e88ba90b1a42f42898501170235cc5cd50bd8bf642f447f4fb383d62b22080c0d9090a070c0808fb2a17b23dc85bd2df15e942c62778984a0e31fdc8518d76a0af036485b50518afa0b9a81cc3b704c64f6280cc1f5147928865d3880b17510f8e3c881bf0be60f8c88b8a211f6d) (q (ReplayFast.packedGroup 6 0x3d445448a710a1a29d222ac0ef1ea20e0c2198ea901ce032c0748de7286619047758c391e8e3bfc13a84548d0703bc7a8838308663aa407380cb01d2379c01c9433151209c4148949f1dfe20fc41d8fdb11e611547a38eeb1eb218cc92b82491dae0aec7b0867f998e520a22ac63f09263f8a1c1c0e7019603a46f38a8928f22a4c2898aa081df3aa407380cb01d2379c54484f1028e51fc29484550cfe1b6407789cf139a272413a8eff056630e43248b2313e230b4480893714d21b7488f40ef81ce3aa406580e91bce03bc13a8eff056651ca077c67f0196039ca3f845b1e8e11549418f59028e14a40748de7286603bc8e9947281df1b647b0838309de121c2d785c101de1b5a1c1c2b307063bfa33fc0cb01ce51fc22d8f4725063d640748de7007250cc13882911dfe52447b083831c6221044438fe5254d03a6152814101d5032e0738d5f01960a7c3558de70cfe3d44074948b1fba3d1a33fc0e701961aac6f3864d053e357c97b83b50dae1a7462b8f590cfe10cc35991eb0d06047c4848ed704520044028943d048a4f9495746b39ef63fb4537468381ce032c326829f225e14a436b869f25aa19fc21983b518ae3d643558de71abe1a0c48494948d07039c06586ab284919fe06580e7053e0ed462b8f591fbe4d2c53140cb9abe039c75480cb1ea21a0c6f394330cfe3d64359843316fa3d1c31f94868cff357c0658f510d06379c09780e728663aa4a3e867f1e8e192c8f946b38c8235a461c8ed71dfe218443f8f608d07032c7a88d5f1d5200cc07382a501d6047c09c8e3100b21a0c21986b31eb239942378083009e192c41880ed225e23cc0568f61198e3bfa359ce311ea2039c54488811ec23ee42688a9d0a1a2a92341c0cb1ea2357c54493fd1526143454c40cb9abe3aa401980e702e2379c065843316fa3d1c31f945704e209d48f990731dfe192432082b31ec63d647328e31257a20cc41c8865116623d49c69393252e0bfc3988bf11cce1a0c7cd83490cb63b5a065c0e702e2379ca198d5f1d5200cc296811f027e38c402c80cb1eb219fc13882750db23bfc61c911d150119fe019929f0fa9032e073852d027e38c429284cd023e05c46f394330c8230e477f827501ee50d40654171828a0a9407540e99fbe3d1c24984391525039e7af80e71bce03a47a88495150503a60738de71ebe03a40a392831eb218bc0b88ea9008e49547a3803b093225f44e6850308661d44a4d908504e209f448b919d1dfe19441578f630f923b5c551865b13121acc33f872511e1140e04b806128e505c607492831eb2039c6f38f5f050651fc219947108b6526c7a340e981ce379c7af8d5f005e03a4281811f027e38c405089e31eb24f1c7a386531ef63f74806931d0a7609c417f8e67288e069441f885702e1278e0738de70a0604fc71880a1023e3d7c346843308b23d1c4e3c63725a5140e07480e71bce357c0178f5f0a0638c4090896b139a12647a38fdd201a09c4145832f0632511c77f8e671e4e20ec0a693f68a07357c2818f5914c2092ca4a450f84e208a2281cd5f01ce379c7af8a8914121164a2840e981ce379c6af802f1ebe2a24754828301d22824292811f027e133471880590142511c41d884501ed03a60738de71ebe10cc7f394851e8d039e7af8a8901ce051409c81411ea238c46af80e9053a48e47ac843f1fba3d1c2378491152503a66af8ea9140609c413b8eff015a0ad40768f61009e4a747a340e79ebe2a24075828f053a3bfc75486c1242a010c0738b6f015e03a47a8850f0a063d641248a9b1229140e7a88a891dd6115c7a384e909222a7428189cc8a1f271c2878a6481d34e5407446c181d60a7475482711abe280c0198f51224a50fc43588370d8238c402c852d086651ba360c0eb04e20a74754943f10c63f4c808828f1dfe474c7b0938b292918d631a86c0922b18cc7a88e310036332c6668f6109d61bf42688faf1252249c48a8ff31082517c124820d012e36d476b859b03524c94095835b13c5517e32c8681086637129fdc4d128d14e560a08043199633349418f5904923b5c9f88b2900ca06bc04b932508aa4b2e1aa858081d3010c0a080e91dfe09dc31c92831eb251fc219845b1e8e524410d8f6110da23d45f7528388ce51fa232d3f1012e115423293faa443010c0a192ca93fb27f48bec50f28bd44ae3818f50a24b3aa46af8ccb199a39941238ed70a5214b415c8665272a3a5c212858106aa418c91082bb056e44aa5f7c6f52505280e7548d5f22fa3d1c5018e65048e191480e8ed69407013c31c8d5f006650fc435886d106e20b447a8a03224a19147ac843f0e062fbc3408ed70cb25282892cd5f224a10cc041805900b652547184a03823e143c28c80e914061b028becea90c72357c21c849120c245f4842824712423b5c9ce94a185763d82a4fc0cb0a1e034a5becea91bce357c017864b086647cc5be812f1ea2515c22c86331eb147ce754827518723bfa468d2bd11a21a025becde728663aa401780cb107e20ec7ed88351fa61f547ac91f31c620ae45be8ed6a3e730e477f884120123d827f4c0a30d2a399c36080371fd13f9e75482831abe00bc2198fe71ea211647ac8e650faa21ac7f294471c62474c7b086f523e53f9e75482830c72357c017812f092a3f9c06a8f61107e3f6c7cc8e650c8a) (ReplayFast.packedGroup 6 0x614072867f8cbe315a0c2c0cb01ca039c76b81851bce3d7c2478ea905060e1477f80a30e4a25f21c2c2b501c9034e051827d01a50b5e2478283277221ac7f2897d056a3bfa0c2c65f1ebe123c91c8ea9056a3bfc34a827705ae091c6af82c11c62017405285491106061402088b485af48e475482b51dfe09dc32f82c11c621814431943f0436357c0c2ce591e8d039e15d80e58196123c7b080e701ca52746af82d71eb20e1476b824b030a379ca19802f24e24a3c7a38871096620f47a8812f0199061632c8d5f091e12dc25e8f511e8e4d2c37e8631030a45ba1c2c2d71eb2039c072949d1abe0a7c065848f0d563f746f38f47269650cc318925b0242520a16bc0e701ca193414f8f610196123c68882291fba01447a38e6707de0b5c77f81ff0d2e0e1476b865d0dce0c647b18f270c761b5a1c2c8a901cd0b5e07280e7053e19341148013019640d425185e30f161b9c3e540e581ce3d840658ea901ca0e147ac867f1dae0b5c71882b31dfe09d46f384b7097a1ccc7a88f47210a1bf421b8917153d0b5e75483851eb219fc76b824901ce3d84065848f24fe21c441e88b30e66379ca19803905ad1cce319848f096e12f47a88f470082520233fcf61070a3d64754863301ca039c065848f055e3bfc13a8de7096e12f47a88f47008210dc1ff88b111e619fa1c2c0e51d521ccc0738f610196123c4548ed7070a3bfc13a8de7096e12f47a88f4708aa1a0e9cd8d5e88ab18fc020824700b610e492e9276870b032c0738ea90e6622a476b8f61091e1a8415988931c6201741c28de7286600e409180cd107e20ec802884524fe03dc12384cd09a2357c7a8814725090e1606585e301ce0acc7188f611996333425b84af05da3d443a58cc3070a134479e81d914a50e0e02c812901ed039675480e70196123c4788f590c66115477f80e51dae09241c18de712fa470492b4383891e12dc25e83831ea10396073891f1abe3d8434b87330196123c34184b7095e0ae40218141122a039248fc0cb091e1f544358fe5210a25f48b78f47097a379a478cea90e663d84065848f08aa3bfc34b8adf11e23b5c1238d5f27361a0e6f394330d0523c607386411ec2032c24782b91ad238c421988411106221c7f08fe512fa379c25e8f47008218fc1ff445581ce3aa47b080cb091e0acc7188455055e3b5c02e8fd11bce50cc01c80d3107e20ec42288b51e8e12cc7a884d1024a03da45acfe11fb607ec1f7863f0806003c10f853b0296058417f93b51ccd1156754873308aa357a399c0e71ec2032c2478271054a0a446f38eff28661a5c341cfeb12f9039e7b080cb091e3d7c349868304e2039c3998eff03fe09f413b8de71d5248e497c8ebb233a3d647b18fdd0c5a196445a8f468e6709c47af8693091e1ccc9318ebb233a0abc7ee8f590c5a194476b8f470cb23d8c0fe88b587de1d4ea248319116a399a399cf5f1d520a0c7e88de681cf1a0c1388f611ebe1a4c065848f1abe1ccc0738eff03fe09f46f3804d24723d6431786591fba3d1c9a5803511e24be41128f6306321c4c79340e79abe3d7c065848f055e3b5c3a98f590c5e092c7ee80e68ea70abc76b805b03fa032c24792390c8e34446f382291fba00bc0288f471cce0fbc1598e3102420284066883f1fc2003c812814d1ec60c7479347339abe3aa43998ed71ec2091c7af868304ee3bfc1418de70d26032c1598e310ea63d1c25a8f510df24fea3a9cf5f0506379c138929d27f23d42399cf5f0d061ccc75440e79abe039c7a3473384ee0abc77f46839ec23d7c065848f0d063d643a9891b123e3f4c7f087331242357c4c48eff108226fc71880a31bce0a749f94989a84e0a2c32886531ec63d1c81294491ccd24863998f610196123c3a989211fca247c7f0891b202245bc7a38989115e3b5a4c4c0cb091e0abc7ee8eff053a379c051802f01a51cce7b080cb091e1d4c48d8fd320223aa43998eff108238c415c8ed704924e2a4bec03920c91cce065848f0ea6247c7ed8ea90faa357c48d9011055e3b5c12493b924fe379c718828f27e51a0e7af8f610196123c34192390c8e379c3998d5f2612509c77f80a3137e221c7f280d301a200dc01d811f1cce3d1c96c924b08c2177c83f809a8e6748e46f38f610196123c01787330c8e1a4c157828b1dae08a46888fdd03fa19740288f471cce0fbc31b833106323d8c45acf270daf4094389918e8d073d7c7b080cb091e3aa43418d5f0d66379c01c86d70e674f4477f472590763f4c95646d781963d847af86831abe1acc6f382af1dae0acc71894550dad1ace7548639091e3f4477f86b31c622104444882d273a1b5e98a8f508d6718e4030915f244210cc2308f511e8e4e7402088b507fd1a0e75486391ec200cc3418de70d663b5c15c82af1c623bfc96494468d6700cc065848f048e49644358fe528c51a0e31c8f6101961a0c77f868b1dae016c123865d20ea08da345c0330c72123c15c8e311082220c4448fdb1fc220b410f939d0e6e0bfc7a88799096a3d1c20183ff0e6610cc3458f628d070a3c22ac2af1dae091c56f4383a2023d1a18ac4610d1903be032922081cf4d2c8b7831517dd032e07380cb293a039c06580e91bce50cc75480ef1ea20e0c34184551eb21acc13a8eff056638c4a4b8f470c9644bc7b08fb909a22a12359c68301de))) (q (ReplayFast.packedGroup 6 0x51c424b8f9881872b7c7ee80c30192276c4ec86b9109a421c4ee40bf81960b3c4eb8271051602fc0908eff1c620e1c7ccc2c11ec1245602d8914932310cc9718990938b08c476b8495023a379c7af8ea905062b7c15693b910c6404415989c500ba38c24e2c2b524ee3d8245acfe12049125608e82311bce3b5c7af80cb138a3e646af813b028e38c47a881c91cce3f8c24a80a11dae01747548283007209248eb8f59107e1a3445a84611e8d271608e82311bce3b5c0658f991abe271402381c91cce0cbc5a7c1ab169e025233fc647262a19fc34694271ea23d842308eff0df2241c7a349c5823a08c476b8de71f32357c7af80cb1d5209247ac93150d1a07247a8947108c2399c09884c5035651044e24f998196091c1258f991d513f8e19793ee9f333d64323931d1cb307247334a03940636340938d009b6b21343e64c6f89de14aa550caa11b752fc60998d00846308c44904b0d8b6240824e6c2bf0fdd21362d8911a8e6707dc5d742318f921ccc08e8d771fa21e143e685af0bc2178c7bd884d139a0b3411849cd8a521bc496a82bd2169213663789cd17251cce3998b0d023a278c15a8db48e6704744f182b1056a1c1685a8d768d7b16cc8a846b383260792341c7c904630cc4a03411d823a08c47af82b51ec20a3c1678139028a0ac47188f511e7a076426886f9159a48145cf4231823a0a3c15a82cf028a05047f38bf10e0a4be4359411d823a08c477f8f5f0e663aa414e92f90d06083c3e486bc8e6709dc9264231823a05040a28231053a1c147e88c6f15f11c16382850317c508c608e8141028a083c7f3823124724be463786b38f921cca118c7050a06272208ec11d1ebe08c477f4683891e3b5c91c8fdd1eb23d1c938868284633b5c06582cf04e20a747548f99048e09246af8f59070a4c547a88c0304620b0490a86b31ec108c671881e3014a04ac15f884d1ec10476167829d1fce3f8c0218e5901520af4160915f242a4bec0308231023a3fa46dacdb50e653fa65888fb09cb30b3c14e8fe300863fa49528e5916e2300a72cce5913593fa6167829d1fc62c441c2946a9fc73f8c7f3caf915ee202c57d4fe38fc63f466bb9231124324843994faf88661a327cdca611f332bdc0fb89d69b6b36d43804e659a7a356413e8d008e031c047a986f71ea936d65f893151b690ffe31383f710de0ffa380c6fb0e023d6a6b4c14100864b5a382cbe30e0a35a25f1cbe31aa939664d38809136d2f1628b8bc49b6b330c37b8d699d463b4c1238d5899873b5475282471ab531be6378f4b0e023d22637c7050e0e3d4a5f8cbf11e9a1bdc7a54bf18dfe1c147ad4bef9c26091c70d4be39d3e091c7674b7d9aaa34040928d0c942328446ad4b6f954a3d0421f8d52954b10dc21c8d56939f273c55081251c5609247094aa19b5609246ef4a6394c63d4a54fcf491d3e09346aa4a9d8282026a54ccd211ab209dc69e49c993923d2a549c1270256000253acef11d3609dc79d4a03824604b468649cd939a3d2c5018de0941f048469047e3941e1f8a538ce2d1b1a0a0c7094a6985063762532c8f3056e2f8c1224a639d4209dc77b4a0f941e09241258d2094a7384c13b8e1e942334f44208d0c941f3a846ab82471da128267a08d5304963b32501c4931e85278e1568c6e93ab3d2c74f82831bb9273e6dd81251c3527369a184950922376a4e4cef504ee3a7a4c4c05d274a15224bec80b1519026600d80130131248676d8bb1100a2eca48fc5f327c5245e87281e481ab3f8482e40d1809a0154264400381a2000c06a4915805e020a479c3e725e923c65468a89100e2a3a43cd2311aed1d4e323901c8e673b6c5d746d7942228344038a0e8c5f331465a853f188511967e9938a82870194021814308c9140e2fc8bae87ff0fd485840e783b22752072c433082d034e32e8879251d032e07280d301ce52746af867f1eb2032c1258a9a8197039406980e70cfe3d64a4e8d5f0196123c3558de7286600bc15d8ed700b60ffc2598f51025e10fc066912d01050ffe065848f01ca034c073949d1abe19fc7ac86ab1bce50cc7a3934b0c6204b492d40e781ca034c75480e705763b5c124907d1eb10e16021814127e10b5e75482471535039e75480d301ca032c24780e71abe0e1477f81851bce00e413a897d107e3f6c7cc821b0c663d1c7ac846110fd0616152939a81cf3aa407280d30196123c0738ed700b606147a883851dfe0b5c6f3827512fa247c41f8f59106a190432f8dc328b10b5e02d8033091e12f47a3863f08720ffc45d88390266020a0c2cea901a6032c24784b3096e3d1c6f3863f070a3bfc13a897d23824962069c0e50196123c7af81851eb218bc36b8de705ae1ccc6af80d31ea2131438186531fba509c98e82711fd23bfa069c0e50e66357c16b804701963d7c0c28f590dae379c247814705820ad47188eff014209f495688871fca034c068803b28da140a399c1851eb2039c76b80cb01ca3d7c36b8de7005e123c3998e3101420484066883f200a22ba399c2c101c90b5e0c28f5901ca3aa416b824915350b5e06580e51ebe06147ac86d705ae379a36bc62f091e0ad477f81ff0d2a1b5c754804d053a4be41128fdd1ec63d1c1f782bb1dae196c3a94725a4e23d1a36bc2bb1dae092415d8ed70cb60ad477f82770d2a40f41608e30830b) (q (ReplayFast.packedGroup 6 0x9c40648fdd0e4917e6125805b017e49fc07788771ea220dc094843f0bf1115605f8d5f0242092c02d8019115e31d443b84332696212c25980f7099a1492114cf51045202fc00c81390d560a941ea80eb1d52013c24784551e8d08a66f388611d520a7c11480511cb103be05f8019019603f46f3802f024250cc02d928f10ee20dc42580ef00fd17e605f801928b2020c6f380330d563aa22fbd07d0031134e5b784d286a70d4c96540bf8bee02fc6bb82b71e6d17de15d80be8beb387c13a8e1288eb11d468043fd806a4a5a05fc921003202fc35588791fce06143f140bf9aee1e1405f80190bea0ff41678fe70de248c416086d10a52140c4e7910a87fb006405f8d770f0a17d443c8fe715421f8c0a3910b059a0ff22fac69b053e48944e644d589aa04c45f845e7914a2a322d4cbb1148607d4546450393ea27cc40589f687a70f4c56541ef83de188a26acddd025a3552269cf491aaa10f479f44759a7a09d469043fd8bf2083c15a8baf0e0e0fde77b82751d410fd6023822a85fb0fd41fb9186817f02fc6bb82b11e6d07be0fc9452817f0ff40f7813f192a006405f864d040635dc15e921e83df02fc50a8019293a0a7c32682031aee248447981db0f32254c2b5857b244a1d7c35582291fba48a47f392310d8a121c00a805108e20bfc50482fd0a4a1b9c1b081a31636134c0f7847489a73d3c72f89411e3d11d65528493178d0ff600c80bf053e0b3a0f7c7070dfe3d520eac09f1346304a0d4cea11bbe09d477b41719d363bc413a8dd881fb12dc0b840f38d9a1b1a05fc0bf12420af438240bf80323f9c05f8c351c3630cc7098bef04923434715868d20b235dc23491b311e606a41b040bf817e1f8c34580f3028e442c37f850281e7285400c82cf054a2a8409182cf0d8227d44f986cd101227e205fc01903aa047c16782a5017e048c6f140bf8032075408f82cf054a190405f86ff01e64f5c26a84d281e7006415283fd01e6091c0908daa81e7006415283fd0cba017423a80bf04e2047c1658d3d14220294a108889115a07bc07e811f0a522e7436880f3254a0fac56541ef823e202440186e5099a03cc29486d1254a0fac56840bf854a047c32081ef27ae02fc26ad28308ce129c63740bf89da02fc269c1231bb907be08f847507fa07bc5078daa87fb2aa46dd41ef975e09c432e82471a7a284434b8889115a1b8437187d3099a1ff4368852883ab00643208a150d8207546618ea51df605044c78de283ab006450a86410d820b3436b820f059639dc05f879b200e05140f781d507fa2e7436f8bb524621b6436a85230c3221d21fecd7724623b6a0eac0bf173e135426981d483df3b1c73c898f1b7507565d785f50bee179c00c86410ce22854357805d0cba20cc62c8dab1a423a1c01780a10d2e35dc3e983eb0dc207545668929124e07ac0f78835107a020406683fd21cd07564d789ad17761b8447981db07d624a45aa8b67159a35b43ad818f0f0607542d44833848e34f44c78d008f372f8c0a08c76817f1bfc05f46d78c82214c997879a8d830b3c4fa897113e620247b686c713f11a2e76a8f5504923a9231ac1a3255d02fe2688b9e803302fc1578018855b0a0c6f340ef83ce03d200cc0ef0c6a00647af80bf29421bd43a98f5881df006477f8f5f1d5209dc31a80bf041e0ab436b8af7294209dc37a86f91eb23d4407781451abe1a2c36046d780323bfc7af8ea904ee083c15680bf2942006477f8f5f1d5209dc31a80bf0dea1be47ac8f5101de0514892868b1abd18d636b80191ebe3bfc34a80cb017e0ae471888331bce09f4483820f25163d1c166888900aa27d44168daf018a18d47b14833809a4be414e82251ec6083c7ee82cf28920bfc18c8f471cce3c9c9ea934e8e0307dc4fb46d780323bfc75480191ebe09dc341c20f059a264233fc1eb159911d633f8b7c803302fc15780bf05761a0c13880191f323d4c54f8de11df2028c05f8f5b0d2e0adc12e84751e75006605f82bb00320b34341ca9f13c61a0c4904019953e3e64380801900e602fc15c8832803302fc00c8065040a0ae450a8a651aed006600c82711f3202fc15b82b91de900667cc8701017e2a7c4f18019056e0ae450a89db0ca21f2450186d693b7278c05f8205044e1ba495289e306621f2200cc20500ca011c00c919d0c1e18444ed8a6525493e6654f89e30ea602fa54fc0bf05762a7a79bd0b512412a7e7e88701175e2a7c0a08914953f1c0405f8f99027228540a28139175e081415b8fe70bf22a7c7148f37009a07647e48acc9f331c044c84ef59a7a355c5088d5b1aa21a5423a4af9a856331a409c01110252b7e0f581f5159a4f2c52049dd83ea270a4edc7c9269208b248ac91513e9276677a92451bb927163c291dc93231ccc4fa491583ee2a2a07ec4cd1c8a03f2459c4330a591cce3998a8a8c47188ca294833940627d233fc67f1bba0484714467f825e04a46c64497a7324fc48d94495808e4bb2118c1f713e904760fb89f8818716cca0940bf892a08c408e8de71dae3d7c4e280bf15f2030c6af867f028e44ac7ac40c3805e047c57c8af715f6264448a8831106620f445987511e8e3f74138828b1dfe028c30280cf1c62143409f8f50817f379c76b8f5f0196030c138828b1dfe1a5405f8d5f0cfe011c7ac865b207a38c403080970866) (ReplayFast.packedGroup 6 0x3f64601881b111e494488792190dba4f3c5634455977e3f6456942c986ca168419c86c3254a173c1cc92af0aee1ff44b186db0592179c7ec8abd149e1ba49db43398672168495285cf08aa17e42d485410efa2d2c53c8a3116ae1d5c2c685d50e8d17e62e78bb7177629045b387570b1a1df448a85d5a112438419583cb0ee606222a0c4550672168495285cf073216a43be8541078a083c35c87a912aa257440d888f0fae44ec1e585d50b1a17ec90c8519211221e44e145d5948642dc5d04541867211541cc83b714662da44cc8a7b132e07dc4f3892907c6234c2a045a9948e14f68408b6c88ab16a419c85a1254a27c42c785cf073211543be8991076e083c35c87a912aa257440d888f0fae07d42fd9219150a2a0c278931e88ab07d4548433993ba168495283390b9e0e6453c8a3116b62d5c4c989950b1a235c195892911923f541f1433993ba168419c8bb7177629044d689b1151607dc4fa88df12520f8a19cc9dd0efe168495285cf073217541e7875d113e44c44b189690db6223c164904f0a7a1c8c19c85f9065626744a084548bf316841cc8a430dc217e22eac77f07322efc4dd8a91148e1d640fb85d5124627ec1f18723128114f62e785fb185a16345d48a8d136a290a19cc5a1254a0e6428c891313ee27b419c853c93bb168495285a913ba27c60fa8a8a93bb07d45488a8d13b7298433c885e8b5307d453c45a18b4216a45d849cf8b064a824e6ca7b03d62afa2d4c5a90b42179a2d4c5a90b422ec44e68a8c936b2ec44da89b312521c024e6d40f0e0121e651c85130a0221e451b49af83ee17ec4e1850110f335cc51d45a98b4216a23fcc7f910f226124c8c1f514f5263e289867723450cae195866a9283064c2cc817b12522f6491788e10cd648722a0c759100e173c2c690c91686334c725894709e212447e186db16be03842a049298b3205ec99d8a5e920f1d64403898e8b43241c1f585a1134e2ecc4a0819321be50345ce89f31f622dc42d985c502ee50f48fe933515ee2e0c5e58ba50eaa19f4849872b22ed16861f585a1151e24a4a06811c8b431684107903907d60e64494940d1f6216cc2e291fd266a1d544c889a394f607dc4f34991900e263c0fb85d5150d263e2ea89f0925324a4085894983de27744e5492987d624a24a0c90707d6514c085892983c2078c2e2857f2669241e2d088f1a746083a46bca790e8f07dc4f245a18b422ecc13883c5151e1d1c14c88a68e8f4aa42d0c7470b422a323a3c2711252235c3a385a115b1235e14c83c48e8f23c42d0c271078a24a42d0874705322b3a3a3c5a125291ba639188d7257515062c3872b162a15022e9c17b0b320cb447045a184e20f1449482991282163440b8921125209c41e285dd0732174c1f0898512922b344c08ac70d721ba428085fb11fa232c36d89070b422b143a392ba929324847ec4941924225023a3c17b0e8d25067ec8aca925309c499983c4924f04344a4857d03c5241e06484f708f22c0a3a3c5df0e8d23ce3ac902a91932d545a6867716ad21e637888f290c3383c71283071c31214e3988a868edb0fec2c2841f0ed9174e1f0920e89f30fec2c280c50ba613e40938c2511911a2e3fd868a906735bc68584991b0120261248d3a8ff30f9c37445d58e5617548cc904923ed1f663fc87d89007477c54547fda1c644ec5ab479b82e6481a3c1c9e525be275a392c5eb22d11c1e57d81b3155d1c1696085f68dcb18448ff46e394660f3c51846c38d864a245ad46c399421b0a370ca39067228da36bc35b13c91b1e8f08c7e8d874a6455e46c1981a067c1f48bfc8d171adc5cc462387c21b0a2e9c5d3157114f64fc853d13e117e65238a45147a14f63be90e30a7a17de2ea933888ab2e045c58b87171217543958587199d08a602c8a5481df03bc6cb812f1c7903be09481211bf5032e0658dc90252362a065c121025e388200cc0bf1abe03bc1598eff01963d641148f6100320b3c15c81391dae188c6f34019817e08a47b0801901de0acc77f8d5f054a0a7c6f38ea910c25252114c2c101dd032e05f801901de0acc77f8d5f01960ae43208ed70bee3d8411480bf0bee3d8407782b91dae00641598eff1abe03f409f8de7059e218414f8ea881df02fc6af8e3101de3d4422a8f59087e17e47b084d10dfa1b1a2fcc68b017e0aec15a8ed71dfe092c3604455817e03bc7a88d5f1c621a2c2fb8f6109a211544f989ef1f72244a22ac0bf01de3d4471885f71ec2134400c86411abe115436b8b9f173a14343b98b8d291202fc5798d5f0032091c7548fdd0dce4c747a38f631172399c29f8b9a88ab02fc00c82a50dc2379a16bc50d13d903be05f8d5f1c621a2c00c80ef1eb20b5c7b085f91dae0abc77f8455059e51944eb4455817e006406580fd1bce072473382cd041e09d4754864d28450b5e05f80ef1eb2115454d40ef817e357c718868b05ae3d8400c8641019603f46f381c91cce522405f80ef048e4c7475446e18032190405f8291053e3bfc80e94611d510b5e05f8d5f00321b8416789d7053e0b5a370c87f0d36148c16680048d1702fc34580188d8f2e147dc8b9e8d8310fc32d8059017e00645e48c7510ee379c35588371d5200cc0414455817e38c400c80fd1bce50cc22a468b825204847a880fd1bcd188e12580bf019650cc43083871d52)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x3d247c2853f039e3dbc8a98df68e73178c89f87ce8daf11540fb89eb13ae450c36b47258d1a205c8e347018c021b8a374c7e9124d1b8e25d8815011e1a348e386c191de4b8c5c244bb89761c02133c7630ebe3e9c3c2808f175a1ca43f28266883b10748c9469986ca0e74805467593f6227c4f244bb8c0212ea339c02b03721ffa300d40f08a912ee30084550ba220545db8bbf0f024f945ab934d09761d741e78b3f2262023c5c3933d0b39189e08694168c0311541b283710b42205c00c8093176e2e1ca3a8afa8bf31a342cd8aee8bdb073470545e7839607346d145d5873a2daa2e9c58d218d16861d28bbc8b3b16cc5fa4589875a162222ac36103ea11522c4c3a116d513de27b895089e713cc3b645858b0a4d1a2bcc80b218914c6185934e8937023c81942fd85fa4822155c08f055508a6094822887e3047c5e241ef823e07ba1e4c08f0b450f0e01794468783392440943bf811e2bb21dec08f10cd0ee62bc8e96875f023c7f6433d811e0cf21ccc08f07910dce04783be86e3023c1e14343897a51ea19cc08f277908060478200865b416c869432b80423152194c53916a10c5e1f2914885e7092c64e42d9865248a212bc27d289507e631382f283af12641d741d1823626148a240bf8f2a460a053c7f7017d023e053808f1511062e240851f144617b40de81bb149600aa053c18b014e023c4d389ab03a2075c601819307d64db436341d783a207e4047818b014e2ec43c283b9077a503c2e98acb0afe3f643fb87ef057e254a0e8c1f9077a0b3c0fc808f175e029c0c58bb1170619dc7e08ba50b0e175c29783bd041e503c5658fd90fee07445c8943101921aec2848c7922e623343b590830c02075c5e88543173a01cc0ae86f10ba9074604781f9281e2b2c5d886771f822e942c3852f0f0a269c1de83b920062e9c5ce87f909fa2d4c3ac818f220a01cc58e8317065a45548e289528317029c95786c106c1029e0fc808f176a0cac5a983b916ca2ebc0538fc1174a2ec46bb8587113e4c5c4b240a783f2023c5d78bb506562d4c3ae83b916ca0f3c3c081b7077a083c4d289a90f320e6417f9453147e062c5d88d771f46227c42f80a70686258c339867505b2403c39c825706e5029e0b185890bae14bc1e787810bd606dc4d2889f0e4a258c1e0900f1f8623ac91181d106e60dc48d691c908ee1a640538b91017a0b641fc863b0bc6130c1f891288657023c5d88d771fb22b2c9f2835b28a505f60be851316b90b264d6880b136506265ca880b172505f6280850d16c235cc5af408f82fa2a2c0be897d011e0f140bec08f03d62b340fc808f03d61744567880b02fa2b0c2898d7511fe240447b893703121e141648abd22862aba164d33f0dba409c5574189901635d447f867715a61d5c877417d811e07ac0fc8acf10164abc7e08ac90b060ee460183bd0ba6065c55e817d185a23fc47b92df155d05f6280850d0591023e0fc8339011e25247e08a870b96160c4e583b915161464546880b0bf623ec47f8901103623dc49b8a61204e4b7c36e817d27ce29e20beca7b1522477c87e811b21ba5002047c1f906724f9453c810b077229ec545808f1f82503c195934d150e2a44a0092c51502170c0dd85cb0eba0622047c1f906724f9453c810b077229ec4bb83bd041e285c2c78a8d10161d642988a810b3a2a445b887f307d6023c54281e303c214042d993db02fa2a0c58786bb243211e48d188fd0ce2232c24d91ea8b3b202c4ed8a168a631d64405818b0b1e14c433b8513128a217c8d18a910b3a1fcc7fd8a8486730ce40fc83bd059d0ce619c819303f23f042e883b9281e0cac085940d27ca4d3441189cf0796170c0dd8d770bce3ca42d085f903121b864c78b668bf34f94a078f29131e2eea0c4c1f91f820cac4e7819310460ef41dc8781031244c42788773136226b4274889b163a42722d0cb85171626744cd8b5d0f02062444d84f10ee646142d081488bcf2da45db8bbf170e2d5c2898ac0867307d42e8894927ca28c419c8a470fe628ec5218a410b1a202c28085fb11fe23dc96f8a28867307d40fc894927ca28c41dc8a330dc61e043ae8a430b1a200487e8969111e29042e8913124320ce22ead15512a5174e2cd80931641168651190568aef3ec426dc2bd03b90f165278fd915190ede6e882831d2507e60fc8bb30b4207e45da81f9076e168495293b2876f07e45d784db032607e41db84db03f21fec3be8a8917621d5c1e28b53079e2f5c2bb85d317210f162ee89ab134e0e649d783e510562bdc5d293a90cf2161c3d343b7876e09c47d283c48b5316cc82a457795122e948818bb0876f083c1db8b6489b707e454481f9175e168495284db16ca0edc0df820f0aee40645a94577996e255440d877d22761f5c1e593bf1739136e0fc8365078a0b34a2941f989b607e493e44db8b4207e45e081f9177207e42d092a50aee16a45b58a8f023a26dc4dc89291832438407884da8b5307e445381f9151d136e5d584db174515de0fc8a8f0ba2229c08e8bbd0eae1e041958b89216644c22a0cb6911a61dbc5ae42c9958a2fdc56341f985920d6c16481f9142e07ac512845583ee4f944e141f9859207d495781f927ca272a19cca39135e28da164c2c90672168495284550bce2f9c2c6877d0b9e0e644e683b7041e1ae43d4895512ba) (ReplayFast.packedGroup 6 0xac2dc85b50e3a35a409d82af01751c766bb870198e633bc1268c0088171d9c0cb837d0b321784299871d219e102c930858088171d9c4a98b09032e3f0421793ef08161c0239cc2cd06e51c763b387390f82065c30f861d06fa166429992610b0210bc38e81750a9a00ac82b8a6c8e3b065c29985990ece254c58492610b0210bc1be8fc10b32428438e87008e8f051c84e47398bc2065c3b3860f06fa16642a993f502ea252c93087258c3e18742f085330b0210bc0159057090a1c9415187b520860dca392c4850f8e32042e2878b027e02ec14683728817187c30e882308151c7630f861d0b3206ac04b91db068e5132380cafb1fb22aba371d23b105e414c69346e184963692352c0290b45122e6858db9049a38121bec5e1032e4b3a0b6cc7318a633dc658814d0c720c1c1be816c87e716642a883f323ea065c29985a1047a433c0839043005609ac05d848b0b6a29ca11ec5a107b2065c080802b257e08f4352842f21e615ec1bd83588daf4a8c63946c184f6384234cc6991b0e0a1470b4699850209fc6ca46758a66177c06f93648c4f29bc448461584fe3812300c6b92115174e2ef93f48b43043c8b2459fa29626142908c9487e30fc44fe8a01140e283217bd2eb1a6a0bda2cec5e12655142e2cc900d24224bb49fa43f1a2fa0fc45e6850b17a515162a2857d085a24622a2c8d909de170c48b454190de1fd229ec0a71eb102760538f27013a399a281cf2b06d63c0a25dd06328b511562f08ce488930cbc8cd43ff803a432a178c61305f10b5e38e930485932b945748b490cf62d12134cf9d04d1062e0478f9d0f22062c0c4910683172614087818a803b00745bc423182be20820c5c61507fd06260478c9082fb166c34641658a461a32014c11708aa064c7e38117005218044d14117822e00a40b28b6c822f045c4008d6681d709c4075411782ca07dc0148b690eae16344cb87d3133211540c985d113ce045ca2683cb0312189c5b08b67116e05f48da418996d21d5c3708b5c822f045ca0c802916d22d8ca0a8b32822f045c0b2d08108a9045e0478117005211540c985d11332279c5b1818916ba059408681dd0b6616fc2e2818b16be3f1439191608313023c335934d066645820b2cb6116d22d7492493e511fe2d2c9b88aea822f07dc0148455022e06245b689bb02ca27ea0c4c455022e4204014845513322dac4f38b69269a16cc8ec85d3166505960df8193104617fc9179381005631ac1ae41178052115429e802908aa045c8408b6b13ce2da45b1940d0cd60f2c0ae881e822f115484080290ba215045b340e18a0e491a014c0e10592059407081170fee00a208bc11701c211547e08920822f038408b87f702ca00a6384802906b905966bb80e0823b0d941b9930b014d045e0fb8165022e038404780a72616202c04780a70fee1154996811d13ea0f8c4e28b8503124f3428381cb039a41dc57388e3173e233c086849f229e2b7a0b2c92101c1045e0fb80e1011e029c98584550b42045c08ec503032619ac3138177130a255c1f58d76822f045c04789f717522e545c38455176e029c3fb81930396073487690771742238c08688cf03ba453c63c4117811e1fdc4e28d768227057c0b240e181c2045c11840e183ee12ec08e8117089203842e8858d08aa044c2fd88fd05ae1b6c82388fb103625c433a89f90bc20bc45b840e18892045c07084bb07c607dc4f088f313c911262e884bb0b1a115408e811708920f8c08985fb11fe23dc47e86db05ae411c2a281f712e625c48d3454588aa07dc4eb89f9214e3efa16bc11701c207dc4f041138a320b5c11a859f02ea044a224c1f7022e038425d89e102ce22644eb441d86e2205c00c43b38a1a14044cf937d1719047625d80e10d1a1b041d985d10b1a045c48985fb11fe115408e83e30b3217849ac81170e010ece1b283710d32205c7ac411d8d8217442c689130bf6240449b88ff210623f47e1909513c22b8c59a807b121a409c8498449166e1b7420e8b38822f03849f2835c81c315141188455023a05cc0bb84bb0a8a03842c685d103ee044c39285fb07661e0a089c9710a020b5c08989ef022e3ef208ec4bb08aa04742a280e10ba21c940fb859b0b1a064c4b889d713ca1e0c33c8759128a468c40d850105ae50f487d867513de178c0898425090214e40dd87eb23c1044e27885190a020b5c65989ef0056044c7de411d8a8a12ec22a859d02ba05ec08e83e28b3b151407084bb0b1a1744392859d07c608d416b85fb11fe23dc36b92df0e8d1b5e1b28afd24d21e3c57842d78a320b5a2cec53b03ee27e44f283a5120d151622a80e1011e12ec0c985d1104619ac313815d02f605dc0b9835b066626141f188e50dae15144d6802b27021674a0788148a8b064c31389850126208c2cd85450ce219e44c581b9005611cc23893810a4645ac84645458cd605742a246d78ba22ee457e8ba3283e2d6208ec8e50239038625d85d10b1a038448985fb11fe23dc36b40e188aa174425d808f0dc605740bd83e30d82239434680e10e4a1516a078815269a3ca42ce87230a891c961ad845481c3205c5c48f5921d24c2c0e68b9701c23812380c1f713d51b8e2e884bb0b1a1c0448985fb120224dc47f88f70dc6023c22a868d0d821c947e0878507c608c439c87230ab91ce639c852d1cd2)) (q (ReplayFast.packedGroup 6 0x1f761ff87dc83b70ffc0ed489b87fe441a448c3ff271121e61ff936a90e70ffc99b486787fe4c3a06ec3ff01b9217e1ff892a8d470ffc351482f87fe4442415c3ff208520861ff920a903f0ffc4ab481387fe3f223fec3ff217d1fee1ff889a8ff30ffc7f847ef87fe3f323f5c3ff12311f961ff8fa88fc30ffc7d3462b87fe18aa015c3ff00550ede4d0892f04ee0eda39cc7391dfe374413f8e928faf293450c802903d6289a3e3c72311451ed63da8eb904e63c4a3dac28104f63a32392c72513a91ea67a482851bed1c963928281050a36c23d3c14116151e5642691c282ff05fc0c18053285d1e3e2be856d164d0ea61d48a8e8f1b0ad44f1477397d22b4227ec77317062e7427e8bae87b73eb41ed924e8f072524a29476f94c24a6c1e4476d9e3a395429f8f088ed73b1413a8e0c8ebf381475e82751e2d1d7614e8fdc8e8f3a4413f8dce8e731ce413993e88e733aa413c8db8855b0ab47548db9050a3b02156c739055a3d7a39cc28104fe3822392ceb504fe37e238fc43d12111c766318c650b8d068628c8bce82b7269c0ad81a08cd3065c1ac46578eca081410483e9033e0d6232acbf3041d18760df8c968a9f51149168e4c89c716c48f744dd89ba2cf2084c42d021247c226ec029233d12b62a593110e3e1f3a244d23f1eb110c60538f3c881f09fc74643ff935625e401492c687e7162c90b43bb886e35921d9c1d924d90df62c68c9886532ebc35d8b9083f34eac0fc8ec104f63a4a0fcc27305023c62033c765032e019c83483e9034325dc4c081eb134d019e1f3806681630ecc035c4891721019e3c284dd0eca17c40359357032e4b945918599131a01041be85e10a6631143c68c0910de469c9fa88b903f2019c22692790162138c1ff40b186fa1d942f8806b26ae1e144c68041032e4b946048b2309ba21bc0fc92790a66166462285e127ea1134033878d234e02c41ff406b80d61bc42ac406b808214cc2cc8c45032e10c403589670a6616646228041086201ac3b285f11272006c0cb8329077626342f0878518124cfc0d093f507e6071431487e1095a12941ffc14918050fce3c2933f0bc214cc81d8c69270a103c3e7837b0fc10eee3c28599112e1fe21a2ca8b059b0b34167c029175d0b3656681eb175d09a62f0874117fe103c32a42438bc24cc20b6c9a702b700a44bb406f80de0d4a020c37d032e16647e085e10a66056c85585f10b6e16e4020816d077608e41488815274d08e638e839282db47d430f861d047e0f640b6865f059e041c8fc8345005505b630d861f084e0f6411f850b0a6616640cb90ab0b7216dc3b3860f0cde0ad416783930126090c33483f2808314cc2cc819702b642ac2db86190bc24a1c0b680410f960a8c2a7404182da14cc2cc819702b642ac94382690866187c30d8fc10bc214ec3e082392622153466f850b18e64684020863f08024214435821f04e20ed49be82ce847314cc2cc81972156333411a8c530a160ed463982a5061a30ac0e78a7682db14cc2cc819702b642ac94382690b6e195c2f087990f9a308c67b8433067e068c29d837304e20a84146829b185632946398695007218e40eb8cdf0a9a05b41a483471906335411c8aff180209242308cee84d317c46bb415b8c363f040ad82cd04d20ffa333cd7f048e3b92134c7250cce0df40cb85990a6647d41ec878b0ece1874134842f0f3e1602392c15b059d199e0ad861d0cce300c1be819706e61e2c8fa91d48ccf0b347e0815b0c360eec1ffc3ff05f50b360ad81970ece0b3429985990ef2257c2f98c02859b056c1f28c0285931bf437c8eb91dc2091c6bd415b8c3e18742cc82cd02b61e3440a415b9f821664166866906fa1784867815b0a161d9c0cb85330eba1c9434686d11aee08fc16485810cde31cc67782b525462ada164c37d0bc216641668551032e1d9c0ad90cf1f8219a439286d1047e14cc3ae8d770966154c3d8868d0a16187c30e87790aea199c217902320862b5484e813b05960d1c9b08873059231dc6d48f591e2e0dac51047258f9a2b743a38b0c8cd3050485042cd82b63f042f0850b032e166429986690eba35dc39287cd0b6e1e2c10982cd0e711d763b38c450cce254a392c5e10cd205d40ad8fc10a16065c30f861d06fa35dc39286d1047e47e439c878b07b20404883889b21b11ce634693ef00321ce41648ae31dca3af41238d7e8e73083c1cdc3a7073629ea392c2cd07691c761a38c968cd3187430d860f032e19a43d7871c8cd3056c30e861b0c1e065c2f086690f5a1c7663488148cd31f3c11ec7851029056e2f0861f0c3a186c307837d0a66056c3dc855327ea05d44a58739035608f20e1d2951519056e3468fc10bc2142c0cb87670b3214cc0ad86690cce160438e82430aa61f0493081c3028e2f92121d3ef04851c762858ce504872f9493041c38b6a4984640814117c9056e3b381970b3214cc0e1871d0b0219bc12185b90692056a38ec1c30aa61f041be85990bc2433c30f861d085e1d1c205802b23ea1ce2205c0d9090a32020e1cfc10bc2065c30f861d0b3214cc3bc837d02ea090c2ba842f00564fbc20587b30f8215347cf873914da070c31480b50a4a0522205c175032e1d9c307837d0b3217849fa87251295090e205876712a63f042f0850b032e187c30e837d0b3214cc2c0866f0486) (q (ReplayFast.packedGroup 6 0x3a642f58f328eef455c29646f3a1021b7e81787828c3b3adc73683071e5917b675b8f8f062639b22f5c3131cb517763fc90fe89eb13d42808b8c8b272ebc27a8b928b132b2c5638501159913668aa835e899f070c5648477957a293c4798ace838706cc0e14431976e1fdc7ec82ce87bf2e440148a8287b72b1435d8acc87931fdc490878512710e960ba802a85fb19ec38742c5811e0b1459e42e78a022ce2162c2c503a60bf2162c2c500520b9a17ec08f233d0b9e0478a76858b023c55d422d91461ffc015419da63a06c20ccc7771511045e2c48a0082032a245b283a5176502fe40a822d254a0f6c23b8117079217b405f851f021a1204101905116ca0e9400c8047057e0bf205fc5ed08ee205408b8bb5045a4a941e483db13de080c5ce810b017e2d941d28019008e04040cc8813033a28fc2ca87fa833b042c1d28e31199206dc26c877d0bd617741e583e5058a1f6c5a989630b262f544758b8305a2133c29190908333042c00d80d9037a2ad416287ea8203042c0ce8199033e228c4678b53037a2ad41e782c5086102fe2f6810b08ee045c5ce83db176a1df411692a5079227bc10181bf07be0404840917105ce02fc48a8a3f16a615b43798055008e164c32f9341170517b640a89ef08ee045c5da84d9045a4a941e483db1ec20eb49bf85ec89b31b7436f8771173911de23b86dd0ee2200a23bc9ef151211dc289850115022fdc542447795122a441ed881d15190f6e1168a07151d08b66bb83db1512168c1ed8d7715120f2411685e3102a11dc5b2861d0f92193426c86d08c3b0f6c40a85e3045a35dc54483c908ee2d94328861d26fe1ec44e6461d951213661d0899b003111de3c581bf192e0c943e543db9aee0f6c2f188150f2a35dc1ed8029152227bc2f188150da24dfc4d58993150a29ec280900d134613245408477083e136454643db80522a4411685e3102a023c30e83db0da24dfc4dd87b10f911876047877b0f021f2c53d83250c390f6e0148a8d0bc6254453083db124722ac35589c087b72a444f78803150a49442809096845b27fc116902f06e508b64ff810b0bc6205411683db0f161e244f3892300261ec450687c88f6317042f187b10e8a1324a05885a87b720542f1810b13fe08b43e68b2d0f960c941ed84a31423004c28743db837e0f7c8e5422d845a004c491878b037e0f7c3e583db072127fe2f188150da24dfc14987c913762c442e0884d269a27fca05885b0e8a0d7a507c5130a022a52506c64d0a1d282645181dc905f1864241882e89c7178c4a8850f054e138c9684a0780522eca500ca7b07462a3a46ac5f311aa080c01588cf00aa130a4fec02b065e0c6485c42f38c6210f417949fb9bae368c1858e0c93ef09d46a347358e6a2b124facac50e6a2e424f8cbb30052303a4f7ca8b175e045c33f492b85962684148427184e224aa19dc2710675248e138892293d709c480949e784e2322a3cac2710f29090e1388b2e841f090c107459d8b3a083a08ec2710239247e48f820e84cf099c10749e584e22dca3b0c2710ec127861388c3a938b2714107488184e222024eec271213d276e13891be93ab09c4886402584e200924e7c27119c527365d6820e938709c48ba40f381e6083a4ddd1dd041d26e613891a8845b09c411649b784e234aa4dac27114390f0613883c0936309c464f43b584e20ed2003c271000d26be1388c3c935742bc10749a397b6083a195c271065526861388ad4912709c444942d984e20b62251c2710945267e1389448866b09c419a499d84e2501a002c2710009126e138849a87ab09c41ea499b84e246724ccc27127f1265e1388a6e932b45041074993a7be083a4c8c2711a21263e1389232931b09c48c4447f88fe083a4c5d3ad041d1aa613886a8930b09c48dc497d84e24c4a4bcc27120e525ce138930c90cf219c10740dd81ba083a4b8c27120f525be13891c292d309c4931496584e233e23cfc79f041d257e1388eba92af09c4914495584e23a024a9c27115b525461388fdc929709c47eb494984e23fe24a2cfbb041d1f863f0820e8d931b2410742a98552083a14fc29f041d0886110820e85470a8c107429b8536083a14ec29d041d0a86150820e854b0a9410740e381c6083a14bc297041d0a4e149820e85170a2c10742918522083a147c28f041d0a36146820e84cb099410740db81b6083a113c271044d089613882248db309c436c40ed84e203b2137c27104dd1b3e367820e8d9b1b3410746d584e21b521ccc27107310dce138837284c7098c10740d781ae083a394c729041d1b46368820e9283010c0258d59034a398a49cc3e7202d0b3e54582cf159924be9e1802a9257050484c46279d96354479a8f3924ce3cea19dc33b0c4d24a66af8d4704f2342a491c4a3191d1e567ee9229165e1e5240fc0df103d119680884648d4f305c10e46758d4e18aa1ffc3ff0ce916761ff859c8a8b0ffc2a2491f87fe4e8248cc3ff162d19ce1ff867284cf0ffc13346c787fe1b1a476c3ff11d9245e1ff891e922b0ffc48b491387fe3022486c3ff21e5241e1ff91fa91df0ffc52f48e587fe4b0a46fc3ff21b523661ff91a691af0ffc9f548d387fe2dea079c3ff01e50c5e1ff8316919f0ffc82b48cd87fe2f82464c3ff12dd22de1ff904a914f0ffc9a448a387fe439223fc3ff08fd) (ReplayFast.packedGroup 6 0x25aa062c0c5054e0a741218319009a079435585bd0b5a4be43e783d503da045c65f41ed818a0a74026850f0c220a9c121831903ca279c04f899f25f248e429980b310b609ec3178cc5194e310c65d8c33029a32d4298803f03462a745f5403f87de00fc1fe93f7116107962df85bd17f1031629980b310b616fc2dd85370ae616b40f6825709920314162829b066e0ce44ee899105520b641c8827d013e0c7c1bb82b30982079424c89f487230b142df85bd0b7614dc29c85ad1836136c5008c1f05f20d249338c0a85b314cc059885b0a6e14e466d84c317f6216467682f9069210f463e824b16010aa64ee82c50a6e14e417d94430986136c13e809e818b07b4299853905523eac06242a98a6e14cc8d740c58b7616b429980b310b607b412b84c90b7e16f429b8539018a23544e882f9051614d212bc957053d07b629980b310b616fc2de82ff011e0cbc18c8331018a0a7c12b809f072a07b441182a9196a18bc6098ca718860b6431d8af5019205345c0807d273d0aa629982790742306c602853f16c5095e326829f0a1e004c2df85bd09460ac41c841ed8c9a143c01685bf0a6602cc42d85bd03fe09541ca81ed196a18bc6098ca718860b641f78a9714ce028c0a6807500fa05aa0f6c53304f2306c6028c27182214fc0f640c58b5a16fc29980b310b616f42dd84c90f9e2354145809f072a031412b8a6b155233144118cad06d629f212bc533197e2a94655885903db0dac53f40c58a6602cc42d8b9717562daca2e862f06d632a2059c0b312a201542998f7b0ca6080c2df8539137a1d740f6828b1052116c06282bb057231ec55a8240818b16fc06282c1156a2872062c56f0ae203120f6c5331ef616ec2d689bd053a131a059c1ed065e07b419880b3055215bc2b29239053a11c40a080ea818b19bc63d40b3816652740f6808f055216f429985ad0f9e095c4118aa515522eac5cb8aa10b7a16b404787cf018a182c0a389f8955314cc53587a10c5e2e3a552cc21197e073c62542578a66095c5434a6b94d6126466e87a1196929ae60987a1184d095e15481ed011e2354219885904ae2a842de85ad03da023c3e782a90c5e216421988d504ae1e84551860b0932119c66c8a6b155619e45564257811e18bc66e8c2700761d4431b849904ae0a2c04f48d591aa2aa43178859154a0a146134aa98a662a1a46ac5bd0b5a1f3c2998823154a23545c74aa58c5e21641428aa1980a14fc60d48d58a6603245d583ad1825208e6278c27039e331226dcc05184e0c2c60844c3989633cc1858caa89833374623830b195107b629985391f5607b4059c5ad0b7e16f42dd857324264abc26d80b283db16fc2b785730aca011c984846b028e130497d81dd03d9130602385bf12be0a2c2dd84c1040614e4045802b017615bc2b2930908d6051c101853903a2300a260c56f0aca48e414e895f08e10aa615484c10a465012260c5bb0b5a130414f84c88983080c2998539123e208c87d832f26510aa62dd856f0b5a159426084c308da11ac4b482a8904716fc2de85bb0ae616b43c192af0a46208c0ee810511a92a7e1398c06952b2a7c744827f15292a7e0b8827915292a6e54d827504f2391a54dce5104fe390a54ac1711b8e09cc6d64a7598e231cc2e34747a7821d1c13c82731b6d29ce18d931094e3391c0d28d2094df272c60149c3897e3ff44e192350f5e41ba25fc7bb097e1b62536cead1bda09fc79d47038e061bf45224a65887e10e46f94a639af6355c13d8d428c4314e40a99022891b0434310848c94bf52742374025856647b40124a1d8ae615bc29c8a1c94a715a42b68070947728ec53a46c19c46294c14086c093932724526ca4d04f60a047454a4d9e1a09cc75a4a4b9a3e09ec69446c18d82388a521cdf904f23c322fac5f51485291e3d789c294831934028850e881f103c6e582851e25103e13d82791bfd06a60d4840f04f22902522ce071eb609fc75f4a439b16361c1398d8c948309cc6d94a3d8db21a7c88b864924691ed63da8a62881f103c6e542f18d3229c2112c225044e00541784a3b947609ec1398eac94773a241408f009473137453b4a37a0ee43ac63c4a338d4248d2518c58b215120be308882e86fb20041be42398f1608e20c5c3e103150bce01a82f28753024c9bc4269874e0ea2118c6cb04d106d60da82309043056c4104675840e19d2084c08702110b5e1a682d69453082438c862a91cb17bc472432b8a720caa489c7851225234e04788d2944f16c467a418183020cf2511c2491a6528861d683a716812876038802a911b4034121895709890ef61b0836307b20ef2304ca4f159e2b241ee8aba803b3ee400e8dcc85cb0d8c172836085bf128c14b42dd8da2131212fc02914c1002e7e9888d05ba0b7c005860904bd286634b80a504c128565468a07976222964ff88a494032f745ef85c6939b06fc1b946758cbe19d2223c78b088d0e6e1cd8b33074229da003c9cd000d27ce5a9802914f1272e4f98029139527fe5d88029151927362f089b6938317fc844835e871f10dc01d863109260e3a4d5c1a7035a084a4d1c86324ad1ef616287c10f7a153a48ace931caa0c4c78e48eba0be1c64190940303bd207697090e902ce29623ffc50917051fae23288628fb732c4639830919f91ec6047835c8bd71d941ac454f8a9e)))) (q (q (ReplayFast.packedGroup 6 0x1bc1e28f19124a01bc1e282c5011e4fbc48a4377867201bc05e86af078a0edc9264293868e4d7a146cbaf00522a2a037c06f051909b60478b3a84d70f141628cfd14ea0c4c629406f80de0dcc24d829280df0dcc149837307020dfc1bb8379011e056c1e282c504d609b415782b3056a3edc19b83990f8635dc4f7806f22720f541b183fd06ba481c3fd83a5034e0f742ea890314c11b7e106926089b31da454643098dbe4aba149c3090526023c4ee808f06120a4c4af837906ee0abc1b1915507f90d7e1e2808f214613648894309861241c43d84309851a0dfc184835f255d0c261cc87b1227a0f141bc82c50a9e0e041bb808f02b6065c0d581ad2112232492f81c304da1c6c157862b0612225c338860894430f141628dd71b720c1c6d1468b878a0b146578c71060e31421ebc68b07ae31b22eace711ce61bd473742a7854e175454749f9878a41644f149ed8ad64572358c6b104750b9e1738b3c93c335ec00086f91af9180e301873893b31a8436a49d584fe136a4ddcb6907422a324d5c9d914860a1413d8dc892b3023c1ae924d07b20dca361cdb9025a34b21eec3c5058a136c69783dd060e092473743dd9a5e0c1c727824d1a2d0f3e1ee8c0287770eec3614309878a0b1426d8ee9061234ba1ddd401005227cc5da83cf16c903ee2d9941081f303e46b18f65087a3da207cc0f91ac210fc7b340f988720eea004c0f9001203ea4aad1211295253e30889e090a702b487c47b986220c4c751476f8a022bca311cd3f04fa34122d1c08f04850f161e2881687bb42241b843c589861ec440a83dd14c22a241e289ff03a61ee43b787f727ca019c31182cf1396214c33c90df0a323e142d1852a87bb0f144ff808f0fee1a940148067175e2e941ee867904bd10c627d8a84878b4abc3fb93b3078a023c3fb81eb08622b3c557867907ba188c1ae43c58fee0f12481c16707c522760148a8690a70b144298a1486bf023c80c835e8fff14343ff448d913a2b2217ac7f70a4611c2057c5ff011e056c1ba82f505f247b440f80af0919236e1b9837511912366817925e9193300c8448782837f0dec1b94187811e06fc88493f5030d231e0e18ac2916f023c91393f520d5229640a87b3a67e0d723d5ca17005228fa3b4ca8b10162a221d2c6430ae219843b488db116d05e60bc83a48b4316840a442d785ae45523b7c08f06c6023c3fb86710d1a0d7431183dd0b462a2a383cfd91429172e2e58a588e031fe43fa46fb95961434562468f8a56506c296467f806200d46cf422d8ad208b2298c1a50a61172e1628a5b1596231c56445a387ba14ec162808f14c22a34544858711324d742e5815d129e223c2fd8fd90a3247344e5860887bb14ec162808f07ba27fc2d14623902a205c033860b87c62a1a2d1d2950c1111de1628c03038611da267caf714c2097c94d44c3811e0d8a238c68f08e213060d98bb688e31a3c0d98b870cf61c1a1ffcd770b4509a6510826914ed0fc61a48224872f171c53a831318a105d626184c082a34b640d8406f80de0dcc199815b206e0d740a888d911e10546199817500de054481b835d035606b41b982a10f861ee43e0924d072e1eac4ac852d07e23dfc61789ec872f1f0492684bb0f86056c1ff890308e210941cb43ff82b6014c46f8c02872f300c899901911be170ca1d41a78e821cf4020862a82a335dc0ba87b90f660ccc0a8418380522294405867e82a324e41ae406f866601bc6268183210205440ba8cf112aa1ecc16281a70096489c4ea818707fe188c1cb8d7707b2133a1ffc7b919e20b141bb82b5055e42d425d8d7713f21dba0d3c7b90f8233c484082c5034e0edc1578c0303862abc25d89f8834f41c41ae406f86660d74199815b02ea1ee43a081db0e7a14cc0c19081035a054467889550f821ecc16280410c5609b40d390451aee300c0e18aaf0e0227e4003806f09060ffa0d3d071076d060e0ba8cf106660d7c30592ae82a305d43d9833302b606ac61f818302a205543a0873d0df60d7c136871b0c5505d681b83330e9a056c0d3817502f20dc4464839911e11bee0a9817515ae0e5a0c0c87710964a42013c9bb0da2213200bc209002e009c0c046038e8e1bec0d4458598f2180c2c244f389e61bdc87348599dfa09d46f24171952a05c23f5c7eb287d208e4d588588cdf208c337476b8ed63c72525c26f2499288e023918a940315dc60149d1868e0d2416548218e2e274441049f9841a136a4e8c0410e9d1aa63c586a88f2f1eb43cb49cd9532292c14082731a8926f62e289a092eb38146dc82491b8125b675b827f1bf915de0c9857692d706f408881dc8d671acc6014669840e09b42ee43ed87da19a246ace7d05023b7242cc42f23e120a68e582b1192d208e4118ed9048e3592411c24d1445200612682491a6d19be7558e7b0496348a334c6c3247918be536862f050a0a046d6462f94d23a6a271c04d09c5182e4e690188a6b1d5c2e588012349136e75e8e83049634b2261c9fb04fa3e5c798830b1ce113067778e5506163c721fec35d0cd20d8a1ead1ed18050f367618f1b04ea382a12fc25f15ed0e7e73f8eb9049634a21c8cb69159e0f345ab431f9cbe3b3c7148f4f1d3e328c7a642d9815a03b2154c14501d50a9e1cf83ab14f507b6030802a83cb07944ba81eb12d507964b689750052) (ReplayFast.packedGroup 6 0x7047168cbf1982091c1268ed31ea60abc15b82bb0cca3be47ad822906ca3bb44e8835700da05f41b042319dd63d0a0e1c6431451070615980070272378409f8f4b13c6493408589511e86131424989f4837f024c95741ad933e398a0c3c00707c23e740ed4175800e31c41398cca82cf04e40a08a528267001c34f86a10d3a1c740998bed1ff904ce0038a2e81f7001c75b8f5104e63c4205ac2a7201502be4a8846e811f120c61b4007811e35dc003408f800e0f243d8406fa1922af2003c007249a04ca003c0af000e01bc1e280b50f62001c1e2806f015e03ec047897d02664abc0e1816713ea0e640ae8373058a428c92f820d1b7203242e58a59008241644f786790ebd03ee1498372816b0cd41db40af86e6023c07d837513820e6405a80af011e0f14003806f076e265c2ab81330386059c16292af13ea2b2c564881d239a2b0a05ac37301f60dd40038167073204cc16287c50f8202d48f681750d3e48d432692f1037e0dfa0bac37301f60e641bd87c10f8a1e2c0478174816b0e641b980fb06f61f043e2878b011e02d40bac957030d02d60998167016a043c90140fb87320dcc3c583c5011e03ec3e2896f0f7903ee003806f078a0b140ba80af878a001c0378337076d001e2d1800702ce26d41cc8373026601bc1e282c501f608340e089151caa1f0c183925f015e3bba07dc3c5035a04cc09c8145000e059c1cc83730f1603ec0478c7118e63b046968e191c9a3adc0d293c91d62013c4dc85e122a6473426141c1878a06b400382c5041a09dc7388313060e3e5c79888eb24bd001e0d6816713620e641b9878b00de023c0ad83c528ee012c00389b712a620ac2d585b5194a33dc4ed827714e906b60b383c5058a023c51a81ad05561b7c63941ad835a0dcc1cc808f146a1ef43e087c5259a059c4da8133058a02bc0dfc1c3091a1cc45038a58835b0e641b9878b011e28d43e287c10f7a06fc0c3869f259a132c16283c504b2059c4da813301f63e040a280050bda02bc2378439118d061e1e282c504d606b42e3416787320dcc3c583c5058a023c2f181c102ce28d425787c1030e1ef40df826b20de06b61cb8cfa830f07040b384bd07321f040478a350266036406f85e306e61e2c1e282c528ee22dc0c387db20dd059e09981c101b2037c1cc85e306e61e2c07d815b078a0b14847872302720a6c95787dd035a08c40e181b12426284c56585990b3623b41af848d04da2b0c5698167150a296427d85348537228c65e4231878a0704099808f07320dcc3c5908f135e04e40a2872301be178c07d815b058a1f7460c81c3159606b4345861d036223b42cc859b091a09b45618167086106b61b981330382023c1cc878b078a423c4d7813918321c8c06c85e301f6056c0ae9477035a09b4118873d02f2153461b85b50b86208c486426d8266070c5658373078a123423b90a315a6419c50a41c183820e641e2806f04da0edc36b83730f1604cc07d815b0536188402984b30b410a6e0e0815d07320f14037826d076e1f041b98133058a1ec485183bd22e227bc2e981c3091a236450a8899159507061368399078a01bc1db87c106fe1b5c2f183730f1603ec047815b058a1ef41bd83970902129c25584850bda015c27e87b106c60704448426d8732178c1e2808f0f2904ce5378133280a0a6a099c26d01f601bc1e286c302660edc150839904da0f1416287c111b64992150c0fb00de0f1409689f6826703ec13683c50d8601bc1518c0305420dc43cc8133024604c40968c2f1a8e360468a80a30d2a0c84a49891a864303ec15183c51b0218e40378d470d2a1cdc35f848f1066474c29684591b061bd46bf4133854603ec1e286c300de342c6e88e09024e04cc6cc8dfd064250fc436882d0e6e123c08d85288643342c12382b91b810a8660182938bfe1ec2136c26d06e60a82136c7832102300a12cc0fb078a0b146968d1d062636120f6c043015207b207dc0fb054203ec0d7c141280903ee1498259078a023c1908047289e4c048068e0d06c606bc19c855501f609b219cc25905260f146d1808f064240346fa944f1c1a14fc16289fb07ea184ca0181af1f621554246432184b20a4c51083c51b460b146dc83131c1a1c64a018321185230ac04784c31f620d741a4925f202a25d2149c08f27dd096612c8377180509661bb808f04b201145a7425986f20a4c1bb88eb017a0ce4047815b078a0b1485c878303260d742ff8a6f06e2048c09887c30c3a324c8f1838100c20ae41ac83510e2a1d9c0ef82590c56170c0158a1b01221dda1acc3e506b10e061e2886105890de61bb808f02b601243c188df06b90a4e1e2837905460e0407d833906ee0b1404793ef06ba153c1498c0287030ce41bb83c5058a023c9f7835d06c6153c1a383ce86ff01bc1e2876a86f350141bbd24d06ee0de419c80bd00de056c1e286d704ea0edc09d8c710c8225641bf82cb0d36220432f887f19a229221bfc64127ae3ecc959835388d20d4a1bbc3790146047c19c80bd00de0f141bb82750ebe04ec0a38e191d6e0dfc1e686fd198e1344496884b098200221bfc3c50276386408f808f05763a0c32d805d12b23abc0ec80f510924014358437786f20ddc19c83c50546051c7608f9102763e2c3198e4106fe3e5415d8ee7049218144d1437f95f221021bcc3770672)) (q (ReplayFast.packedGroup 6 0xcc716803900da35646f0802f0242016400480a510824e444418887099a134441a8fe510963d2c1e18d9b01ea123c293843303ce0202019c01d006600e40428c57000e002400e94051ab20ae4769805b019e378430d82b3057a3be479d869701460974441900504760cfc1a08f23063247949834085800e00cc6ac8f530496021201cc009280a0a72019c01d006600de0d7829c8067001c6f0801d00660024a02828b1df2028c7a589bf110e3f9400393bb1cc600dc09892928067001c6f08007003a0024a02828b1df2028c003801d001250141458ef900c2011c04b845b1e8610cc4df944f2776220c7ae80d51cc500760038ea3003a00cc01c80d31ab201840a182b313c5050e0038cbf198248847a982490285034e00382470109033e003865d010900e60038ea3019e356400e82b91da64a3c438886500660acc4f189990071033e0038033003a3a8c00493bb280a398c01e82b905663b4c77c8465262a218c8688f528067001c00e8ea30dba00247a580331ab2018406993bb019e50147318f531f4200f4319865921a221b447a8681086610dc04b80491e85034e0038ea3019e3d4c1248084819f001c75193bb1cc600f40049405197e330418a8f430c7e0acc4f1804322be125c219904d1eba1ee48bf905c810b0ae47694033800e01b47a5801d1d460ae476982470066033c77c4033848e00cc232808510c6068c10b82ff06c5033e0038f4b00120a3c6f0812f13ad02169478877106e1a5c02d808500fe13fc28b80d28073001c3ea821b1ea63ffc7a1401d800e00747168ea3197e330401c8d5900da0a3c77c8841110640140678f4b02be050e0a18ed282bf001c93f80f784924c547a940cf800e00e46ac801d00da0a3c77c8e2d108222244568cc71ea6010c0048cbf1982033c95992d708ae0d4a067c0070dba002465f8cc105960e149cc868d1b4e2c62036c009280900e6003801d1c5a3a8c0049405000e0a3c77c80a51082220c4438fdb10961f547a9803904363d0c7ff8f4b008b13441c14039800e0a3c77c884111063f6c3ea8f530066091c76986650072087c31e904d1eb900e600382471da619941dc8ef9197e330417f835d06aa0d3c1a48eed0452114c7a5401d800e38b47518de113c6007401c8d59000e016409080a105620abc79d80cf1da500e698a800713c63a8c7a98181000e278c15780071d463d4c6f0803900123b4c93f887110ca5014868401d800e081c7168de10dba3d2c09284d100da35640228f531f420e3c7a18049001200745054045800e01b46ac80091c5a37847a5812503ca13441038039014207ec36e82af1da6017407b8849108e3f84007883d062a3d0c2628493140a100c066801d02be0114731406d800e38b47a584d11bc2049405086dd02fa3d4c03680071c5a37847a5812500123d0c262893d09263ee4502406d800e3d2c322806d048e06b2036c0071c5a01b40d6d01d1da505f631986590dfa093421f88d08013001c004817d1ab100fe02c81d927fe22ba006c007014d0026003800d007e278c08f81c11c5a37840508009028e3d2c0d68ed300da0ad47ad41ad800e003401f82af13c5002600380091ea6003401f89e31d46060612482af1da50026003800d1bc200fc751803913c6070471680a1023e493415a82b1055e3d6c79d8ed30cba01740be8d59028e3d2c0ec806d09a200241068849108e28e4802883d04760d04791831b1cc60724066848f092608c20bec007038238b4006803f13c60abc769805d05623cec15a8f5b1d463784050811f019f091c0c0928e807f001c01f8e63133e4932036c05d28cd00fe003803f001a37840e48a60807f4934003803f1ab2051c7a5800d1bc20704716896912a23d4c7a19499039206b201fc007038238b40068de101420164017803f1ea6191c0368ef905160abc15a89511322143c7698f5b1e86004c02881fd0cba0fbc73189eb06323d74791863b029a1c4c81f88270d2222549b9826e80db001c01f8f530c8e00346f0802f038238b402c80a1023e4c7473180cf0a7605f47ae853f1e8640347bd8319091e3c8c0a6895103fe01b20bec3310975033e9268007007e3d4c323931d1cc607fc0068de1005e07047168059014225444c889eb1e860bfc18c8f5d07de3c8c0a6881910aa22c49cb807d20b900fe00381c11c5a092c76982af1df200fc926406d819e20fc41d800f1fa6146a01fc00712a227ac4cf8f431eba398c29f803f029a3c8c018c31907e1003600381c11c5a047c0a081451ab23d2c02c800d24723d4c036803104963b4c18c82af056e0aec77c8eed14aa3d6a018c00702823564006806d02fa00c41978e6282fb001c0a28f4b0282356400692391ea610fc0e08e2d00b2047c041883120221d742378b05115e3e8415d8ed280db090c14e400d800e05046ac8ea3006605147a581c11c5a047c036800d1da605f477c82b505623d6c79d84d124fe076443b884b001105f600381411ab200cc036800d1da607047168059028a3d2c08f80a502fa3cec15f94671eb505f6052803300b20ecc0ec85fd01ea21247ed9005106a0874119807f05fe0cfc818400d800e070471681411ab201640a28f4b023e081415782b705763be479d8f5b014a0764268822901ea3bb442489d1106a003403f84ed12821b1c559406d800e05147a581411ab2) (q (ReplayFast.packedGroup 6 0x130e0038ff688ff001c23f44c1800e226a180c007060112de0038fa0895f001c9b044a7800e2ac224dc0071f69110e0038442892f001c7ce448d800e4c82244c00725b511de00386c088e3001c3ce4467800e1e7a232c0071a99114e0038c768863001c91e442f800e2cb2201c00724190ff6003919487e3001c6dd43e5800e39e21f0c00718b10f760038c5e87ab001c60a43cf800e377a1e6c00719750f260038ed0878b001c6f243c3800e1f2a1e0c00718b90ef60038dda8773001c71343b7800e3cd21d9c0071e8d0e960038d528733001c7794397800e3d021cac0071d990e4e00387ce8723001c3e4438f800e1f321c6c0071c510e0e0038f448703001c6ad437f800e378a1bdc0071c5d0de60038ed486ef001c74a4375800e391a1b9c0071d510dc60038ea486bf001c7434359800e36aa1abc0071d390d560038e9a86a7001c4f14339800e348219bc0071b390cd60038e5c8657001c6e94321800e3c8218dc00719110c5e0038e66860f001c68c42f5800e3522172c00707250b3e0038d50858b001c7a442ab800e355a153c0071ead0a8e0038d5c8543001c753429b800e3b3a149c0071bb909de0038d0084e7001c74f426f800e3552136c0071cc109ae0038e1a84cf001c698425d800e38aa12cc0071c2508c60038d8c845b001c1ca4229800e0e3210fc0071c3d08760038ec68437001c77b4217800e3bf2106c0071a7907ee0038d0c83f3001c6f341ad800e3d420bec0071eb105d60038f6282571ae400440a7929e279a04fc0ad04e1021678882791bf9005e0be86cb02620214095809f0f6e1ebc0a18175096e12f406f80d9014e06b445c846f0126022400b802a835b0214098817d0d96027c3db87af02ea029c09584b702861fdc0d681f908e207920fcc1f9119e0f0427e40a7840214e405389c283f326b44d989a70366144c56141ad896e06b427e86e90ee106b61a281ad03cb001c7a48f0b04e63aca0d6c9ff0cee062e5c18029150105d60038175028602140d4809f0fee04ac0c58815281e11c20c5c17d013e1ebc365813106c20ba440a92af0cae21e20bac12b02fa027c3db88b9026205d400b8361062e4aba0bac007013e20540958bf7010a148c63b8143035204c41d48093281e15ec214846f0812062c0ba82bf02e20d6c1c881ad0cf21dbc57b41ad859e4f845aa4175812605d20a1c17d20fa05f40a1905882e700a45ce4143813e04ac0be81310402021430f86630cc21a340b98143035a11a40498581255e07060cf8360835b0214098817d0256027c30f868d02e619840bac5230292205415e85e482e7148c45486cb0402037c06c8141027205cc50e89c282e71edc06f815b0f5e029c25e88b902ce4e0c19e881505ca41f41b093e70389029e1008153014d059e100889102e6029e195833c813f04ac0be8085013e26b44d980a7000e059c39c880b134d059e25b84bd028211bc4d3880b01f606cc2898987005225ea053d323013f001c095817d0d8a04c410080850bc6029c3c587cb114e06b439c809f096e12bc25e817501be050483780fb105610bc0e088a902ce11b427e41c181f611bc27e41ad9aee234c09840a7825605f436581310402021400380a7033226ec08e8739013e12dc25e80df01b2050409c80fb036606b454581c1091222a452788a30b2a19cc1168684838319c42378a510b2a283c1e088ce835b00a41d093d8823b202c26c811d16cd05f604285e302fa06b40e088150de2300c9e9857b23250706003848113c6050409c8145186e22f44e686c10e9627240b68bc30f6a1fa421f8a3b124e076456141ad800e05f43fb89e3026202142f188150f0a1f3c0d68c030282051495789c909fa166c8f481c1119e0ccc87d41c1936606cc2c441af90de033a0d6c815280a503c0c0d3e506c105f600380850bc64ba46bb81f8826304c46bb815e82db12046a5415f82be05b20bac0df248615bc476416d800e04ac51c8131010a07e439c8145027212bc07d89ef014e0e9c54485130a022a0445e8a84813f05d404f415f826220520a1c007013e075413c8a9e826304c41ae40a7800e029c00c81410e7104c609583e706c6503400387650f0a02140958363267e1bb449c935b208217c40ad813113c627e43f2853719ae001c0d482f5029104c600383e70eca1e148dd808502560d8c0cb85eb079217c40ad8067244e4e3c8e681670d1a11c4467832b0f6904aea02808481ef001c3c287290e7e1d0c1338540810b001c36889e301c64dfc3c18c03010a039e0b68c0281ab4dfc3c140d3991a0b2437140cf8ff21792042c00716e215dc40a8b1080db1d8c8dd40398b2a0af48f040379bea09e478440339e2e09e4702401d800e36ec13e8ec6801300740048a6e803b001c0198e2d003a0b047ad4033800e00cc0918de080670024a02800700663b4c00e8f5b007235640368f4b025600da036c007053a3a8c00e8f5b056a3be400482c11c5a01b46e292b51e8603dca46406d800e119c22d8f53291e3d0a01cc007003a3d6c0938037858238b2019c007003a0aec7ad401d803a00247cd401d800e002401c80331c5a007401b8de1024601b402e8ed3056e272c0738f3a80db001c01c8009006638b400e80371bc2048ca02828b1df22104443884b0142391407a4039800e0074036803905163be201cc007003a) (ReplayFast.packedGroup 6 0x380c18c831114ed0b8634a83cf05c215241b48d93057a37aa20fc7a10662380a20dc43d03150ba61748785267e21bc43986cb07250ff614f84c487f710940c543f392264dd21ebc9f1151d0eae00b8816874705041a9439f89a61a042078437087e188c6b5419ba63a005411583190336481c1b0439d88863e3a166cc9b20d9044e3a2839081c3149c34580e105022002070c68b0a4e0e7c14286e119fd03761d689f0816714cc059885a80cf0f7c1d1818a8083019c02084ce80cf019c2678113255e166c601809323d2260452782cd0182006437d83ab13e20eb40708ac902f643ec06e85e681c34abc5278acb073a2852033c4cf149e2b2c9578a1500ce3f044f8880701c1019e0c5809d1596141c52780c100ce0b321d5cacb255e3f045648a4f099e2854060839d86b62af42c18c2d11fe23dc96f82cc8227293c56585d1073a2852033cac9185a23fc84188fd1196293c2e8898312fe062c93790e91f8a072424e849f099e11ec23e86b50cf628c4211842102261c9c50a4041949e02749578c030082205c1a286fb068a1fdc5278acb0ba24abc50a88150cf2339c304806715790e769578acb0fee0d6c55e83450df6449a070ca1515964abc04e818b01c223fc47b9143157a0d6c8cf872d26d10a665488029176902765c883df0e69010651c809d073a01045b283ab053242245da83cb183203c48708b9d142a3fbc5d743ab8082063e565806f81821c1a020ca39013a0e741d381cb0756056c01481eb157e1e2c03782cd018214340c78ac90bc22c8c1e1859d0e46010450a89d31579063e8148a1480df03040c5858b0f16123c1f990e911fe2b2447b820f226a1c8c146806f142902761d5809d005207ac0c78ad307ae062c50a800d07e623fc47b87572186133a0c7c00d0e12063c1ebc0930031063e247818b0b160fcc47f88f7031e019c89a8abd0e46432450a418f831e2b2204ec00d07fe02749d942d38126062a04eca3927ca05cc14c866b16a62d940ae82d301390eae51c89f107560fec06082cd07fe006435281eb01262b4c568818b0b160f5a1fdc0c1059a28e41fd801901261ffc0a381ac87f702d41d582990ee50ecea02828a875f16bc2e0838e851b019c02088150b39097ea1e818a83b712048ac818a82e727fc12f89f30eb2062c2c8828d0cee03043f98173083e133c86085a5129a1eac461940f03b6272a12fc9ff03160a3406093e70dba1fcc27e825f0fe605cc9f289cb204e230484943a3a8620fec44e417382e62a121b9c07b099d0c3e0148a7a85870e8c004418b9706062c5bb41db8cf6145c16141c7823e50120c7c433091e0fec24683b2830f126421e83ce83070e9424c827682c7205c00c414f950a1414545413d827a0c3c1868e74827b3b141b983111c9904761948199001103ce86e8360818303044908d770f0a1fdc21780c703b624846bb87f7018215040068a15023a0662063c203040e005a060ca150ed2030440582cc81831da44d380c7124235dc00687f7018250dc5b2839d167a1d0c48340c19aee030449087f7027a03cc60140c7818e03046018769059a202c4908d770fee03cc09ec1870f4a11941fe8a2c81e700340cc924c818f24846bb87850fee295c1e140c18182060c26c40c1924235dc3c2800d0fee269c26c818f01820ebc27d85e1167a18f41d380f30dd61f82060cbaf17622e0c33b859117221ffc49087f7174a50c406086af07221c8c64388e31f86230c4a384410abe1dd2060c13d28622e943fb8921091a063c5c884d90bb62ebc5d88b830cee1ffc4d38d77001a106c2b0855f084610840b181cf038e031c06480c1232e11ec0a780f31ef9053e5d88b830b22150c4738baf0cee26a44d289a70fee1bac3e3839110ea1f847bc8711127e1cbc81f82d1029d058e5c18b91039628da09ecba50fee24840c784d9175e2e443ff8b831aee1e1436e86f70fda15ec2539173146e1c8c0ae81630b1228fc09e9154894f13640e6800c8837181c0e78584831f2e4426c85db175e2ec45c186770b221ffc5ce8479083e063c5d2943109e5063e5c18b9d083e17a429284d9175e2ec433b859117221ffc4d389211aee1e1400687f70a660ebc2f08b3d0c7a106c1ce83a719c22d9407990a3094e1b745a98acb229a1d640c78562842b08548114007800e2552269c00709a51a760038db48c07001c301469b800e39922fac0070be91a4600387468a7b001c29e468b800e1f8a342c00715351a0600389aa87db001c1f6431f800e0c7a339c0071861197e0038a708caf001c95b4655800e2162013c007004d18fe00388288c7b001c97441a9800e06a231cc007148918be0038a6285e3001c1784627800e1ce2310c0070c5d111e00384468c3f001c3814475800e11d230ec007139118160038a3c8bff001c51345fd800e28ea2f6c0070ca917ae00390868bab001c31345d3800e24a21b7c00706dd172e00389948b6b001c39442ad800e0ab22d5c0070f19168e00387a8895b001c25645a1800e1c92107c007041d0bde00382f68473001c11c459d800e167204ec0070139006600380188b13001c88b4171800e05c20eac00703a90fde00383f68aab001c91544d5800e13522a7c0071405150600389c48a6b001c846452d800e4582293c007203d146e0038e8e89f7001c64244d1800e2972266c0071339))))) (q (q (q (ReplayFast.packedGroup 6 0x93431986d9246e1a4417682b907e222bc48888710c0621943db93930ca9085e0d484750db210cc3428275043e085c3db8018843f09d4126939310d620dc95e821f060704fca0242e187aa0c6c13a83dc82870b540a1830305c2006416a814905660eaa181c64b05c2102428742f38252048414942ed8a9e29ba174c5bd0b6e171452342e185aa192c91b83b5246a30e47bd869f0d22114c8ac82e10dfa41640d442e18b26114a16ac64b097a0d0c26585970db20ed44b982350ffa006494389ce80d713d403542d18f562892163c7fd04b7178c1c942358f760062119c6410a4648d20f6c5e30d520e4a0e0c6f507020de49338382837f1e141c94185843610f41cc4179877a0bcc1e74173866211220a1c4d514dd04d63208a3281cf064c0a540a9815209b206cc67d142902a61cb853f054d02260fd826b048e0962025c0d901121e0c60180e7032602a434688150b3606c40258b7081bf0fac40a40a98326010c054814b011605ca054c043015207b49bd915f23c2115c23487e7122d0366267808914de1ccc06c800901be010c3c1813503ee07a456580e70326050c045814b007207b20a1c08914de1e0c09a81e903ee05cc565413581b20024267808914de1ccc06f87f70286293c544851902e6064c4bb804300e602f4045814b01e202a490a8135109e24046168a8702f208d20a1c0891c89037e5379405053a1a2c15c82bb01be1bd41c0812706f5037e155812704b9022626780d9017a0d140448141142a19e40a280a7096e0aec345408981be022406c87f72646411450a868d036620540b1878502ce0e4c77186430ff21794020937f0a46138c158814282cf06cc2f18040826f166c95740df811206fc3464089a6461a3406f8043026e024c04481c10295037e34680df0ada166c40a813912ce0d8206fc0df0326070206fc0df0be603648d9904d02724c0c65e85350839037e2b985bf260503660c282a5046612fc0a280d902c20d0c26584bd2402165c97985750f5e273a06cc18501b2096c95740d9854a25c415284bf01b2058c83e9323102a1ebc17488a481b308cc06f80d9028a1aac25e82a5102e0d7434687b70f5e031c0b3425b854a08cc355902f05da0eac4b842438cf228520b9c173102908cea0282a48443099c1ca843d0791058623784d30315052e2ca892e81f32a142808a88814f052ca02895102c205140a086ab027211bc0c584d3046603e421c8f751c6e09ec78380a7056a0ac48178f771ece1be411040f982962544a02816102820514237818b09a6090c100813925f21aac0628f831f0a38e413d87a11e16029c158902f01f2076456883db0bc614d42234233829650140b08141028a04e4355862f1a26029c15a82b113c240bc6b2822183b22b320b0c14b12a250141e78df302c2372c1108d09284e52743d3814712be19446ff85a31c0612443d08e031be60f3c0ae832f1b4105760ae81cb0a7e2a8c2ab8b8e8443052c1e7822113ba263c6d08e030622507453b4221863208846ff814b12a237cc6ea832f066236842988e02844305846e5814b12a237cc3268957148236844ec8ec90f32123c19883191c0624746ea416182c2220c424814b280a25441688d93079e0954207949d1a1201644ab80a5023e03d40ec8deb057e38042178a1882c3052ca02895105a2364c1e78255081e52746848059148219fc6d08957014a07fc6f983ef001e0534211414ba49a0a2c14e8dcb05aa364c052829f1bfe0b1c8068df30c6e0fbc34a81ff079e29bc1108dbf04b601742a48883200a3f841708d09029600d400a8051001e36840b08311060610047018dd500f6493c19f823285c30a741108dbf04b60b1c1e784951c060c449f78da085ab0b1c806829d053e37fc1458dcb05a208846df82e105aa0c8c68442d5860a0a74163900d05a20b04700828b1b960a7c6ff8695044236fc6f983ef0c6e0b8444490010e221974441900504b6052c02d801504760bec16a8dd4860b0a74163900d05a20b04700828b1b960a7c6ff8695044236fc6f983ef0c6e0b8444490010e2219744419005057a08a41918d090296016c00a823b067e0be2168c13f027637dc2378d0914ca062a163c29d058e36fc9268220858f0bfc12dc29d14720a2c6e5829f1bfe0f3c21082e08443501414e83cf0766372c14f8dff056e37ac1b4825b110a1f441638dd505a210dc1d882210f321e8459984c31c050b466ea83cf05fe0b4470183111b420d2498e861316610b4617f88f9069245ea163cdff1b960f3c6f5836905a20b1c1148b33060a0c0c70192d91b410b1e1e7836b05fe096c44287d1083d096e12d928b1c020b1c6c94437a80a0a741e783b31b960a7c6ff88f91c061e8415b8deb06d20ec44508fd304b60aec7004421884210be1b58423863237520a5d405053a40346f9803507de08ac30983b31b9607fc14f8dff0d2a0f3c537842306ca0da41b58deb1baa0af415b82fb1b2636fc0a580a51311108e8068df3006a0f3c9768e030f4208ac31686131b9645b444188851fc21f441d88311060a36846ea8b3106920cfc6df805b1fea01ec200853b22450c8e4418fe1280a0a741d98dcb053e37fc023806125f6025c2198323084212548068e031be641740d58da0884322143e883cf05fe107e20f83b086470f3c1b2836b1baa0c8c47c8da1283a) (ReplayFast.packedGroup 6 0x241a9805d025e41847f088dd087212447928114801f014c006800900220d4c01d8d25003a020408f813f006a0bc40c58059086a10ec050828307820f8424c863707de0abc15882b507ca0d5405881fd03b21a4c32e80f51092211c8028fe1001e35b441e823b120a063416d875b019a06d4428408186a629bc090805d85660bc201ac4330ea222ec41c811f027e148c1788059014202044e381f506510076029800d0076349400e8433280a047c09f802f85e201641ac835300120abc15a83f10162091c10c928e803b1a34029800d0a4e00ec0048011087a0d4c157817e80230ef41418356801b0074029802f077a501400681611322290419b86e706320f144b881630656123c3cc891c801b13c4105801d0d5e00bc144888b126600ec00883f100b6014c1de8035023e04fc118806d079e05e421e824b010620c4006901124fe1c2a017c01d00760044017805d12e2014c01d8011003a00bc02e868d13220804a02864d018a080c3c785f9003200c440a83e706c101760298161280a047c09f83b904ba1c7c135402f807600bc00e805302420284537818302c201740c591eb0a46006440a83b512f201fe3268203133e143c48c943d06c10176537805300ba00ec02c801d0022061411081ff00fe0e5c1f7899f0dce255c2aa826d01520c640ea816b029a0c8203fc059087a092c9358877106e01fc0d28a410669060e01d812114de03c400e814900db05944b8405d81e2007432686af0416095461c8287111624cc2678345029200fe27885230316003417e401d802200ec0298009003a01740b0817f0442016c01f843d030e50141e7811f027e097405082b10baa076407a899f13d6212413688b5054d00fe01d801100a60174004801d02c205fc11083bd072e01b408f813f0772028401f82b1076d05fe0bf83bd072a0e5c036811f121105fe0c594050a4605fc24c809c82ff0f3c93383f080db29bc09082b30771017600e82b10c8e080c00c8031a0c6205482281ae803b0024008803b00a6007402d8031006a01743239405023e0064036868120c210e445d88390102068c40b8815201215641b0406d801a5014323800904060d1435d868d20c6205450a90450a4606bc7ec83eb158901760048011003a00ec036824b099d00c61de827d07310046157805d001200c4008850f0c8e01b4064c4cf04860d12036c21b04fa0f3a018c2af280a0174064813f00da183c12290dd0ca20aec15b84310012014c0188229068a058c35d855902fe213412d417f87a22b12036c2af280a0174064813f0012080c01d82270a1e014428d81a500620cc415b834504521aec0b1853503c205fc1f682450f0a01b20bfc23f06b60b1c3eb40c980a6032202ec03100b9054e21c91e700890176029805d01931d4c0b0405d855e0adc114864d0a1e0054009801112ae080415c80c50416032436c83b5246a08d4122805d1ff90326a0284cf068a13c4357822f0a46062c006867b0e1e24d443d824e80bb43740e2403b84ee017434d8475041a028c01d826714820c1c15d83810d2e0adc018820d05ea0dbc1308885104a0b8c37382a28077501402e820d0d3611d413b817f05ea060c01d8a41060d00ee151871300a60e9431d864d07de00ec0a6830b02a614fc24780c902de48dc42e83810d2e40020c1c05d08ea1b9c34d417f80ba11d434d831912ad054e02983a50546047c051803b204a22ec42181c9019904c6078854e80bb5014159814902a6017435082330d19017613b8153056607ec05082ab280a0abc08f82b104ce0b3c02e865b03b203d44249005026208ec345834112ae0c6417a415380a609dc004818302a60aac15782b503820d120a9c28306720abc1338053074a00ec32394050a1e0ac4159811f00a20b3c0fd830700ba02840e481d928720332098c2b324d607ea096c129025e08c2029c0530097012c00c4115856a02c2029c951068a014c00485ab01621be437a85a10a4e116434640b186fe0a0c1b8405392a2192c08a923503a604b416a834500a610340c586e5142a19dc0d4405380a60d143258115246a04b42998163046a0b540e9895105c23ff491b897322f2165c00c87b7117e054c2cf813102fe02c4229844d281250a41ae41318b2e14cc7e092af037a06e448b942906c104560b181d3025a192c208850f002d014e16a8a6f00a61b6425984d4819f203c00c4053825a14cc3258235026217c43c2821705820af43f887f50f6e15ac2bf88bf00a6056c0678c031ffa04540dd88d6826308d40e9812d05aa04c47e087828263192c0ad8997026235dc1da86270ffa1edc32b421794de0b542a741d3825a0b54325820705661a8461c84b3080a062c0e98a6f042e0ac415a80cf13dd074e3258c3909660acc16a8148825b0b54325812d10b6104c25981d3055e133c346868a842f145c13782f30a2e0e320eac07d099d074e0c58453002e11d421f89e50d1206a20a1c21d04ea0fc2096c2d50c9610cc0a184b3246e116436c83b512e648d461c916b236e3dec11a87fd0d3e075423a8013002a00b417085c7042e0d640e9812d14dd074e1ac835f014611d4348811f027e17d432f8059010220c47e98845143203d41b281d30389085e36c8c3908ea06a42198633049a085c19b821f023e04fc00c85f50f6e016432a83130d4d087e61c81a908ea)) (q (ReplayFast.packedGroup 6 0xdc1a2408f85660522006c03f016203d400682b5011e030c293861f0689030e27881390199023e27880b1081600340f6803f006a03ac32884c5011e030c4c6836d064a18fa006c0f509e202c400b895109c61e9c00640f5807e1a32066c74b09f902c605884f1006a1b2c174878b0b8200fc0c5834509fa144c0668199293a0062075c85b0e8a265a066c017056a4b9a058c0cd01d6002401f84f1068a02c427e941b090215942b985710ade05a427440eb807e13c40a084fd0bde085445540cd8b8600fc27880cd002e0ad497384fc819b1aac2e184f112a23102058c5ef0402033201fc03f280a0d142788035099e285433c80b1002e03d415a82af0a6e418c3c380eb17ca11bc4f68c8d0dfe0b2425e84ab1342003c1c58b1281d70ac40a0809301d502c64a880b1293a1e9a058c4f1111a08044a880c519a20d14004846f0f1e17e418480b081eb5014267803f018e0d142788035002e0ad415780f50fca102c19681ed028241341648c8c81eb00fc00b940509e200d430c842701ea214c525810701260c22083c4f108da166c18440f589e200fca028345099e285433c801701ea109c15982b1055e334406384050812492c00480b1019a1e2c0c488cd23e2041c1b040f5884e0ac415782b5059a0ea40a080eb8a4e009601292ae819b03e41d382e6816306642808b6107422a12054d235000a2dd2050c5e51029022621280351f7213a491b86f10b82192432b408385660ad47dc403f807e5012035c5050a220682033c605075d00fe1a2806b09e2019c45e8fb90b860afc0f0803e80cf0d14035810d007d00d62d785e3006a50141a2806b006e242c01fc03f142900de0c591850a122e4201ac5e30b6616bc01a80bd00ce00dc04483530106051c09f8009039a0ac434c862103c20764527408993d600dc04494050c8e0e4410180c1142a205401883eb02cd02260339405027e0d1403380370722021400485b30b62022418c839b044a08e415a88a4811316cc2f185e1006a00dc033808500120a142e48f7b099e267c060863f023a422c0c591eb03ba4abc09b81b0810b051ca02403780ce00d405e85e30b5e1eec0428037011219344cd40898182189c0a38082810b1eec01a80bd018217842f18f7b08ca30e43134037806a002413f87bb017a03042f185b3006e189c6968eb10d420acc0028e191d7a048421e8a6f031647ac0ee8044806f00d400487bb017a03042f18037010a0ed462b40379d9200da042c64d006a002413c87bf0f76019c05e80c10bc2178c2d98c390ba63c5c21e818b23d61334a028a410a1e04fc2f3876d26da07743904067806a02f406085e300ce1eec0d6896d1d920212033c035017a17842f187990d0216847bd806712be509c4b482ff099e1d0c1a282b5096e0a147b88f831f1219ec33c832f0e7639aa033c5e10bc600d405e85a11ef6002411182851ee2019c237841b1f05019e060803500120a147c580bd0b421a041038647056200c201ac5e10bc616cc01a80eb01420f7c05880a902824c0c04483450ada15f435d846d00ce3dc2054c035014202c406085e10bc61eec2658f730152019c07d923914bd02c62f182a8815302a43b082950d4235e475b82af000a3c1426740a9835a3e2c2448281052a3ada050c0350bc60114075408981d6050400481451ef6013c16c8a4c806b501406085e10bc617242d78345006a2a1c5418a89185a1aec47e8901119624dc2508c790e1611e40c586dd22b62a1201ac089068a17842f185af014202740e583e3146e00d40c58199015223a45ce40a98bc6027406085c908f2445446589330e16433436e8bb5121e4eca050c5e3006a0ca2044c009028e0a4a01ac5e3005200d2041c52905660ad496a40819be2341c6fb846f083501b60608fd880bb0df450a405b84d2002202cc11f1805014e2cd818a80970b7c5088296808b030450a81b3008100fe1a280c103661bea01dc677142900d60f58040805f16342c38aa6803b2b441d68a4e80230d6c51c400f80122754245400d88de0e7c0c54009809600ec006800f0022007412c812114de052400e800d005e0d7c0ff800f0076004412c812114de028402c805306ae0fbc004803503521c7c318843d07ca062c15d82b70a461a440b886d912f2006434b865903b21edc07a82a11092211c7f08d6d1fe641743898a1906ea0ddc1b28a72806b0024007803b0022003400e8259024201b4537402f801e00ec008800d003a09640908a6f001200bc1a286af04aa0a1c44589330d420abc267868b007e0012017c0090d42003c01d8011001a007412c80a100a60d5c692816104e6224c21c8493056a00641b887b7008a0a84424863b230100762678009003a1a84008800f0076014c0068d25048e0844a0282af056a1a2c044839506f20014050848f02ca054c14d401d801e0024006803b099e093412383f71152050a008c303001a0024159805302c219044b88687002e2792007c00f04620ae401d800d06b20fc4123805b001e08c402983bd1a4a0b041bf865d046e21dc41b9405023e04fc04184390525003e098800f001a0d6402983bd001200ec0088433087a0f3c7d983f1048e133a008ca6f001a0d64004803b0316148c267824d12e20f3a007d0d714dd002601d8053001a349400483530022003c2d08439003a0acc096802e803b) (q (ReplayFast.packedGroup 6 0x7c010c45521ed007e00781ab000a0124010800f0aa6406c3098a3906020bec17c83470f1611fa007c363003e003c02480050062105c87b820f0f16012420b86110132026c52583a280630804007804908be114401885ad0bc23a1433986170e860d84019833d2482217ca1485808063012400f8031203619cc3a1823d072500ce1a6834a8063007c1df8785102a044a00fc049000a1b345a393ed1d0a0d8c1b085970402001492680051286025400f8866801f01243298e851ef605cc1fa400d8cd2200a003d3cb0f5500160068005000e00c40198035001e03aa01acf0b1f0609ec16240338066003c01b81450a5500ce018800f0316001c002800d0d020214004803b081d00c60078007000a00343388025016248e400b82a8801f50140038005001a003c01886810c3a05040574031801e001c0a28005028e0024064840e801f001c002800d001e00940a2846300620604957403186a6191c2878051002a080c4778044804b1a0491c861c801f003400b852324721a02003c005000e005c36580c5293a003c1008025280a00c44a8850f0f1e4f6c01985f9255d00ce08590f5017d00c60128007280a148c00280170d96288c28740258d1a0d140c5800f05fe00140038017293a002424784cf1482254433d80a704f207340608f071a86394c78b81d50c1a1edc78a400f800a001c12b8016800f00d400380c512e60ed432687fd001e52740028037001a009402a8031031621d4292803e8063001c012834500aa1934062803512e60ed43fe800f293a00244bc8005018200c41e1897123d601fc40a4031899e1edc8268243006500965068006801f013451a82011371001e006802501fa0014074800f0f5e0ed401a8007015204cc2df85b91372013c4b8846e804b00141a283b5099e285482c86790351003e002800d0182189c07e80fa800f0d14267818b10ea19ec06181a8800b001400382b3056200d460185f323da07844de8573223100160078031099e0d1400386a105620abc103800d142a19e402080050d1a41642138025008e12f440f813708d9011e012800f011d009600682af099e00c40078345142a19e4020868d000e0ac404980248083010404f86e2801f03041588007028e051401884cf0d420abc15a8037008e30e400285250c96003c3d788150ab21fd45158360808f0ac40038147028a00c435082af056a081c3658523008e1ebc3808814808f0304267868d001d00c600382b5006a1934025878b0cd21b9c32b40078062031415982b1056a001c26683310721001e40a80350f0a15643fa8393129215ac2bf857b0ca2001c0f187df0a1e19a405b942c80630ac41578207001a00d402385a1280a051c26780e101820ab401888150c8606fa023c035015a1aa41c78393280a02b413882b1055e081c0068145099e1b8c3218030807f002401f808104f2350201bc037008d00fe06682c4806f50142678037001a05040a2804d007e0abc041868d0dc500fe01b804d280a05142678345007e003430e83b5011221d40c5867b0185011ea0284cf068a00fc02b8067076a022443a9405068a133c02b80670d5e0034060803f0112062c33d870f1276223c08780370f3206a40538fdf008e01443268009246a48dc0198279090e1edc7838d431ca6427478a843b03aa073c0ae921b143d022608785210111019e00686810a42062c33d80b080af00dc009803f006a1aa402b8ec913d60e4a02bc03f006e004ca02810f056a4cbc3468345099e062c33d86a9006a015c2939319114a0f0a02bd405021e0ad49978037007e00343468345099e043c15a932f031619ec00985271872128c3258057028e010602082c480af015c0bb9345255d00de033803f006e02f4a0240cd9bee09e478540bd831600341a284cf0cf602f41da8875018628340d440c381fa1aac0f240bd801a02c405e81450c3a1a3405340b1801a1a04042868d081e0022033c037007e0034a02810f0a42318404480ed0d0100de01f85ef001a00d410382b505620acc2a280370b76170400389b900ce0e4c06685a1018600d44dc80b10725033619289848163062c1a2868d099e23e433d852680cf0ac410382b3056a15140588067019a03ae0c5803b80760d12066c0c309d9019e15982b5016213b410382b10a8a019c061c5211805019e01f82b5055e0ac415980370b82019c4a580071d9204d405884ed0d5e1fdc1038545001a062c0618147068a1c3c26789f5255e24ec3378109111e0b5c260927b0fea0bbc1e940c385660ad405884ed006e170c2e085bb0d1d02c601f8c390c9618b401b813526323b2401a85ef0b8216ec4dc82b1000e252c15982b5055e00342bd842d09be10943fa84c1031627bc0aa89e901620b1433d831e8163003401d80419d6609fc6fb403785660ac415782b5040e00fc2f78035006e13bc154856f085a10940c580411d9230e432080b10f0a1ebc4f78a151aee19dc75e861502f902c605885c6808300fc01b82a9040e0acc15a82b10a8a030c178862103b20102061c2b5056613bc212842b0ad200fc01b80351fbe277c19d80850012062c01a80c1068a133c287867b0ca2029c24d8285023a2c3c84540b1905624aa01fc03f0a3e501201fc481006a00dc00b940512a2248a01bc2b5056613aa006c03f0316003453785170a2a2eba006c00d007e) (ReplayFast.packedGroup 6 0x18ac041881515c20084908855110be0c9a021c5e301d616ec05984c8803f022c3d68015000a12a4021801f15c1010e07180db02b616fc2dc8159249e247ca14818c802b022c06085e301d600542e18159078e0e240af80d125d90056003808d0116178c0758005008616f43c587890f0a050c25692eb078e055c53b8015028a0584060834501d21de404081c30ca2285433b853d1cde0c3475e401580861e2c04583c7002a4bac3c4815b0c9e03840d38362808703f402184a5003e022c327918c808703f4046808b0e32178c0ad80430a661d042a892870a96041c48640438116001405d80430a9502ee0038a77068a022c50a91e3237a2b8433b81c3017631241e6830d18cd0236045871902b615942b3808d0f5a03543a780dd02b204dc315810782b6205460e83f325d503de0038a8481bb022c50a808d0e46030427883c7249e0d1440a867726a2157436e8d3881ab022c04687ad0aca0304328815f017605641c483c681770014a0d80e902b9023638c80c10bc603ac002810905ee02342328651028a0a3c0af408d81fa03ac002874f0292151c06a8144811703ac043c03b102a0e42042c64f0e9d015e570815e808704b402b83d9064d00a6047802880830a3c14e8016807f052c08983d6806b00e40c9896b0d8e00ac0e882b7011602140384029811600aa003c04109ba001c1eb8043142a1cac04380c100da00d401486f302963f2c4ad835b11ee4ddc5a94035806a001c1eb8087159607dc0b2803f02b901060218a150b0e001c1eb80c12762464433688f3029601b43bd86f300824dd4569404b8a7216ec2df80bb005500d650a80350096043c08580f1000e0f5c02185d7018201b45658ac7249223ec47e909b1f861b6c2d39252809700d4021800707ae03040fb81e915961bcc08d814b02022e743bf84ff142a1cac2fb895d12b6231447b8d1b099d00d6021800707ae021c01a804b031e00d60fb8035010d012e0c986f303c6052c1e583eb176a440c50a400780860374060804b011a2ed407b8b91020e01bc56586f3029605ec86e800716a6227c4b18fc3190e1c8c296417b811a01bc565810701ee2e44021811b021613e45ce4107811a063c043808d01ee2e440258bb50086175c29786f3029606dc3c08193018215dc1a285c309ae2e7408d83fb09de0afc0f140f7811a00140ae81e91596021c0258577102a041a046c0050119012e002804b011b07dc0ae404b942a01b41a280870086269c0258acb09ba064c1f587f30d8e023407b8b9d02ee2e4427c825e8097010c060804a81e716bc2e08392810f0374043404381ba010c043d2b905a1011e0ca8182808703cc5d28599134e03040238fc102f60d6c1eb8a1500da2b2c0c986f312d606c4080808703560a641dd88110fb2068c3918043205a4a020d5c1930355011e4d38a1500da2b2c0c9804703570fac9b18b7081e707dc01ac0f307ae03040ae84cf068a00d4004818702c9068e2f38317039207e2079c00502b903760fa81f303ce2b2c0d1810b01e500d600280dc806300d401840cd810603320d4c4b301c906961d68a8881af010c0cb885f012a035a0d0c22902950666002828f056a05a42ac8815004d0316062800f0199063642f8182823f120408f418b80ca025a0c0c0eb072102ee13280ba82972d94946830f157d03ee07d8008811b064c0c04087810e02340c9810b0295062607f814a830f173c30041858c9e03820c1c0850b0106061f5810b03c505fe1fd84ec82f3046c85d4171811202dc2a8411f87f613a204bc11f012d05ae08f88b281d3047c0744095823e02520b4c11f0a51059e08f8e56815f02bc537416585a629ba0b0d37f14dd05769268a6e827f04fc5374139827229ba0a3c14714dd05060a08a6e821f043c537410b821629ba082c10514dd04360868a6e81ff03fc53740d781ae29ba043c08714dd02360468a6e8207040c537413b827629ba07bc00501ed055613e93d082a7235414d41499042458a00ec005003905162f1869c82871c5c3cb41378c4a20ba013c005004d04d600282dc826700142e5413181d63202096c0051289047600287e0822f001436a405b800a016a08ac00504d1044e002898a821300144c94107800a17b207ec0eb0bd503ee002811681eb001436c40ed800a16d2075c0050da1025e219809681d310cc29540e188661062066c47303150316235818a818710340c540bf8a3a062a05ec459031502e622d818a816f10140c540b18812062a057c523031502b622e818a815311440c5409f889e062a04dc44d03150266203818a812711840c5409188be062a045c08b0315023e048818a8113165c0c540858852062a041c4270315020606388e480ff10ac3774067a8120d8a02bc2630459014626d8667049a2022026c5c10b8602e4172404ba12a1cc47e189471f7e133a023c02907fd011614c9274808327cc55e403f875a002201dc0050bc61b440df40379bde2dfc71a4035806a340c0928d0e806b04a40978d8e806338cc6f481211ac500862f887630b01007e9438628801f0124007801f0ca63dec7428fc10a15007e0078049003e193c80d80051f82056c146835c803f003c024801f1f8210545a380930a6a280200fc00f003e2d1c0d58552803f003c29a801f0042024c8e8835301260ac415986b280430084007401f801e)))) (q (q (ReplayFast.packedGroup 6 0x2c4061802f013a00341a986af0e1e24ec49a888f11ee486496f80a701762d4c9ae8010801b021c3228003018205741a2807d099e006c02480010d0e198403d809f015a013c13182b30562052c2f28031014200341dd886919d600ca043c34502ba006c00184cf00921b8c03ec5170a2214640588b90801f03ac00740778be60162034c6650199015604e80f712620112016c04f250202ac9b7401b899e23c400d80bd0172000c016815d01820144034807101be0152038c2bf00db46ac0f740698566046c0b484b3096a0d4a02ac01b017a02e4001802d02ba0304028809b05963eb4103826500aa05a4058802b114601c202ac7f3102900b60ae801b040a0ae415d82b711e2026c0f086c70b8602c42778168804738fc0918e04803701b4011808d00aa28541a286770b22030427883f900d2021c00d83d700e644dc3d1802c80d316441fc8723003225841eb88ff226d008e50a83450cee030427883f9009201b4259841100361c8c4b088ff011a30b4305401b942a0d1433b80c1010e0f5c40b806902c5004e0118013003607bc073805880db05ac0ae40699f5e4bf202bc20705620acc409805880ab192c0d4403ba4e6020200cc64f030a03943a280148007403402a86530406000c0728019142a00d40368080803307bc0018f7b0ca601540728089040202cc0b983610b66066c10192af033e077c01d81dd06a201a4015400380064abc145801902c201541018057114606f407f8ab480af0a7c00c816100aa080c01d8057028e04ec35e8a0880af00640b0829f00ae0cc429a80ed03ba04fc58640578032058414f80570662080403b80b31f9d01de1a280c1102e01dc0b1405780aa080c2bf803b00ae04144fe4057840601542bf803b0ad6194c50486bd00fa02ba01dc01b031100660f78003853a015402b801901c2059405c800300760a7c58684c70d7a0e4c24280d48077513c00c402d888a156c2254019866202dc0708003040600b40ca81930322247c01d80190302040404081f1015e041a01dc03b102d00b63298055005a067205bc0e1016e015400183f9099e0d140608daf01da058c50a83d7020219e42e780dd0c1503863298055005a01f206ec0dd21a9015e2f1865300aa177c07084b90962000c084834502960f5c3bf84cf018236bc50a88170cf20e7402b851902021c1405d405781820f5c40b839d099e0d1450a867902ca058c97e868700ae03e2084c3450bc60f5c32980550bbe038426780c1097216cc10080b3040604240b28daf06321e6c50a881702c600ac33c92fd032a17e2084c65300aa177c07085e3097212c42d9800301ab0d141eb80c1040636bc18c879b102e00a400c839d0a320402001c28b00060c642ff400381aa31ac0018201016642943298055005a080c0158195033a00a403ec07d01c103560f7815c80fb36bc98e88e08007000c03e80af021101f606a878b0f22203c1a2807d0ca6080c3f78003010602dc3c985c10d46139c59280c107ae0a7c1ce810b8a3214145ce40d58f161e4440780c1068a0cc42678a150cf205f414f807680fb000c3c58791096602f405c83450182033c407833100ef133c1eb8a150cf24bf2001c10b0ca63ebc3c587911aee133c1a2867b0632203c267848f05fe35fc797807b00ee01f40b08e05000620fc42b80d5263a39ba085c65300aa03842d8810b02ce513c83f410b828e04260b08107853e2c3201bc0650129003606080370031001e003800c805f001c01740f9800e03e2081c007029d03f6003880281bb001c9ee40d5800e4d9a068c00702dd000e00380028177001c55340a7800e287a046c0071511022e0038a78810b001c50b4081800e293a01bc03706ce38946eb81211a9d01d60d080750a05019e1048207092e052c268806700eb0da41b38eee80cf082410384970296140c2684057820605b2020c345002a01041eb81150255010630780e30c3600540ad8041101e21bc38487b280830054307822b00820d12021c67b0a2e3e1a020c007099e0f5c53b9167142a11c4402872d0cf23e4c0ba8cfb0cc61984033813c802b03ac00a802102620ebc09a900d002e0ad458688a480430014020401f9c7a38e437a8e3a802b007c002828b002a133c045872309e20d1450a80210fee1eb47df894d126e409c36e88a4804303f43c3808b003e03ac00280210a9a010a00ac08b002a13c4003834514ee133c39180c1095e205450a835d1f7e253449b8b1f204d010e147884c805b014c2cc80e0803f03ac043801f002e13c42f180eb000a123c993900d0992009c24087f701d2001c1a284cf0cf61c8c1058a151f5e4da4053894d00060d7443e8937107e0cfc129824f0e1a401403a865d0475007e00b85e3003e022405b817125b250ba00fc01f005a00ee01d8814805b001c1a280c1002e13c40028799091e1c8c021802d00aa133c25d8a151f7e19e44a680a7126e409c387869302aa075c7834043a5da005a00fc01701d603f48d88390802b178c07580c10116005400f8109095a05c402b808b003e1c64010c0eb075e00143a78465051e286a00fc015003e014c0f780ae803f008400f80c102be022c00a80bf015e0014131819925d5008604580150e3202dc042401f802a022c2f180eb003e008426480b715c1008600f80430116194400a87190bc6056c2528483090a) (q (ReplayFast.packedGroup 6 0x462678723289e0f5c50a801502ca03642ae894d10fa01cc0a38251045e205c00280250021013e391804d87ae133c50a8005006600542ae802d003242b4007404b80ea13440d04049855e0adc03a400980120d12000c0010189011e00080f4808713dc1a240418af20d1201fc001263500ee96f8344807300043a4403799720d1201acd75068900ce33c834480631ae41a2402d8d6e0d12015c0010da500962848344804314341a240198a220d1200ac8050689004e3868344801f1c3c1a2400d8f021df401f400580020272001c5fb0b1a2852000c0310002001440b40018056006400180190056004c00080c1001e1a0c00690bd098a1b3c016810b01fa3e32007c0c1002a004c00083450576133c0218011001e042a001c013000500661a28013000200ac07184cf00b20014060801503de056c5b88035101a010a007c013001e076a00ac033068a3ebc0298a15002a056c000800507ae03043388013011a205c28c85cf234600c46758ce9185e1d540e380470072247a00ac0011f5e023c01a40058026001400a85e301d6008400184c7026a0d4c079864f0e7e006433a800c80330d1407580130bc6008426380f3026a000450a80250a2e006433b804906e635c2012c0eb0026178c01084c701e6031c00a8483114e020c09a80b1075e12142dd8001102a1d8c02c81ef00a6245a009c025002600ac0718001006e025c03080e9023201c402c4037802600ac01980e3006a0002012c01300560084060803301c60004012803582b600d402c4025899e0d140748037004a203201bcfaf20f100ce0f78000805f0d9401d4029a68a052a013c3650775008e60e814a803742040a540138056004c00d86cf109a008c01380ed102d009e00980230052205a011c02b0036009c1eb83450046004c36780c1099e00bc32386510486007a017c2b306a5008e015801b00261b3c2d48023000100a63a18014804707bc9e58058803f4bf40be40138056006c0008013018e03ac00a8133004e16a48a382010e7e04dc40a81af07d60162009c0c10002004c02c88170059004e00982bd018200044078067004603a402c81ef003e044401c86c7032600a2011c013005e0002009c4cf068a03040008033101e004c05f848100fe19ec6e18022802700cc00080e900b22cac2ca81ef02b6004c0c980350053014c01481b1019e05dc05a4033800200c41f5806c80630164000402f82360162016c90707d6019a015c1c7000100963f98058803f1bcc02c40098d720b0a000c001068a02bc0a3815d0012001406083d7099e061c0d2401d902e014200bc0c1068a285440b867902f9000e00183fc800f01bc0404001942a0004060815d068a001426783d7102e19e40be8f87034a144c00380f9001f0b0408f400182ba00043209045022d001e046851303b603e2000c15d000e259400082bf0272050415a800901f611dc2fe8b2b03b20072000c00712ca133c00283d7027205043a583450d7203e400080251d6a091c1578152800f00141eb84c512a219141a283530d720c5415982b50c7203ec3a58006801b003c15e800d02ba01640ad86c6801f0574007805880233adc76f82491f0d003e0ae800d001e004400d801701820d140f184cf03de0fac0ad8035102a010a00bc06303260252008c5f30c8a024c9258dc302ce14cc0c993c4801f003c0ae801b0006005c0088001003e049c70e8e151c7a38ec71082470fd5007e006805702b900461a2815d0036004200bc00f068a057400d8003054a0a4400f85170a22141428c817f160e2f3c00b802b005a04bc6c382471b1100b606088171a2900ae06081250252205c685401f801e0a44152802d02ba006c001800101de032c0158031048e007c70a402d801e057400d8003005a0a94148802f00021b8c07780cb005600c61c380a501463642017c011068900b600783450036000c06984ce805738740908dbc803f3ebc0498a92801f0ae400d834502ba003c008c51702fe040a007c2af056e0814006834502ba006c00782a500222ca4032818b00a6024c054802b0296119c114882b05ca16f400f92b101ae017a00fc3850425004600782a5055e0adc1a2801b0022052c01586450cca370c00d8345056e0abc00782a50022052c015801f0d0d00ae25b8f6b06d23c3478586f51e1d007e11f806900a60d82008c01b0002003c15282af056e081400682290022007c04c802101b64aac1eb85dd1aee00ac12082eb008100ae15b82af0452003c152801b1452205c1ce401f8572006c0078001002205fc15782b70806119c1528205001a0574026801f203614cc04480690fde1ab4016401f8572006c00782a5068a05743228a93003d00461b9815c801f0abc006815d0036000c1a9800f03160042007c2b90036000c15783530c960814006815d001e1b240088065012202a40258077006e0194102802b048a18ac0cb93528057019410282130322004c015400f8036000c1578353001e004600884ce801f000c15783530c960ae400d817f040a0d140ae800f00ca4bfc9778245123201541eb401185720d14017815c801b0d140ae801b0006013c024800d05720abc1a980310002004426740318a2e02c40bf806a805f0004008c8a9142a19e471c81211bed0036024804f068a057400d8003010e19c406084cf00fa000403c807b142a) (ReplayFast.packedGroup 4 0x17bc004815b26aa05e42d985bf0b8a1de42c0811d28520e3a00ac005001e023400880f70b9a030401a88fb1036227c0458015000a003c060808d0b9a00d447d881b25ba285200ad3870101004600285cd08f200da007c00f0036001a007c085001b18d400280c1011a00842c7921b11f6206c006800f008603da007c0c1270e00a444f89f280171e64004c005001219c406083d7001e0014016800a801300240088a1507ae03042678033102e007a008c011008e0572008c0c90d5e03041eb800500160064002400f80420232005c5d9001e24ec447800301190026391800b0ce20f5c50a80150aba251c36d8643007e1a1c026815d001200c400280230bb243c4022400b80220f5c2678a15002a002c00b801d0e9a0d742cc8197102e0544028401d87ae285400a83310039005e00b834f06ba0c741eb8a15002a133c0198817009205f200bc025102e005a012c3d7142a00541ae831d102e0abc0254017899e285401983d7002a002c008835b0692016c025828b002d002e267836306c20bfc1998331063a002a00bc17d00920142005c33f00150046027801106c20cfc1b1831d06660bfca2784cf00170f5c50a80150066205c00b8e6f1d7a3cbc01e814d004a3e440238649007200ac29d86a101a23c5c42a836b001500961eb802d0009))) (q (ReplayFast.packedGroup 2 0x7bc0068053000a00842e680c1142a002c62d83d71202000449b86710025003600285cd006a240449b80411429000e002808d00421734060909b11f6000a004c0050fa6003c04685cd00420024017805c80130014007808d004217343e98009004e0172004c00d010a064c007808d002203dc00a83fb00a6) (q (ReplayFast.packedGroup 1 0x2402283e927ce067c0f180030dba03c48e780f709ca0002005c005011a00842e680c1011628542c68c5b11fe23dc01d84ce8003043406086dd09c2) (ReplayFast.packedGroup 0 0x1c002808d0016)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35844 : (runProg 6 (evenMask 217) (s35844,get4 s35844 0) p35844).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H2_R1_H1_R1_H1_R1.H2 := by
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
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z102 := (m.upC 2 0 [0, 10, 18] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z157 := (m.upC 3 0 [1, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z165 := (m.lowC 3 0 [2, 1, 11, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z176 := (m.upC 3 1 [2, 11, 35] (by decide))
  have Z178 := (m.upC 3 1 [1, 7, 11] (by decide))
  have Z180 := (m.upC 3 1 [1, 7, 35] (by decide))
  have Z182 := (m.upC 3 1 [1, 11, 35] (by decide))
  have Z185 := (m.upC 3 1 [7, 11, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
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
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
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
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z345 := (m.upC 6 1 [2, 22, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z376 := (m.lowC 7 0 [6, 5, 3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z386 := (m.upC 7 1 [6, 3, 39] (by decide))
  have Z389 := (m.upC 7 1 [6, 23, 39] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z392 := (m.upC 7 1 [5, 3, 39] (by decide))
  have Z395 := (m.upC 7 1 [5, 23, 39] (by decide))
  have Z398 := (m.upC 7 1 [3, 23, 39] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z429 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z466 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z469 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z477 := (m.upC 9 0 [13, 1, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z488 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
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
  have Z522 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z528 := (m.upC 10 0 [8, 26, 42] (by decide))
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
  have Z565 := (m.sepC 11 (by decide))
  have Z576 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z625 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z637 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z726 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z729 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z781 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z784 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z786 := (m.upC 15 0 [14, 7, 47] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z790 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z792 := (m.upC 15 0 [13, 7, 47] (by decide))
  have Z795 := (m.upC 15 0 [11, 7, 47] (by decide))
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
  have Z895 := (m.upC 17 0 [19, 21, 1] (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z945 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z979 := (m.upC 18 1 [22, 26, 2] (by decide))
  have Z980 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z981 := (m.upC 18 1 [22, 2, 50] (by decide))
  have Z982 := (m.upC 18 1 [26, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z993 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z999 := (m.upC 19 0 [18, 3, 51] (by decide))
  have Z1005 := (m.upC 19 0 [17, 3, 51] (by decide))
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1015 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1051 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1070 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1071 := (m.upC 20 1 [21, 22, 4] (by decide))
  have Z1072 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1135 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1138 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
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
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1230 := (m.upC 23 1 [22, 21, 7] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1258 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1266 := (m.upC 24 0 [26, 28, 8] (by decide))
  have Z1267 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1270 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1284 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1292 := (m.upC 24 1 [26, 28, 8] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1296 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1302 := (m.lowC 24 1 [25, 26, 28, 16, 56] (by decide))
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
  have Z1333 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1338 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1340 := (m.upC 25 1 [24, 29, 57] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1344 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1345 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1346 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1348 := (m.upC 25 1 [27, 17, 57] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1351 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1494 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1497 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1499 := (m.upC 28 1 [29, 24, 60] (by decide))
  have Z1500 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1501 := (m.upC 28 1 [29, 20, 60] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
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
  have Z1524 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1525 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1526 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1527 := (m.upC 29 0 [28, 21, 13] (by decide))
  have Z1528 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1529 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1540 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1541 := (m.lowC 29 0 [28, 31, 25, 21, 61] (by decide))
  have Z1544 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1545 := (m.lowC 29 0 [31, 25, 21, 13, 61] (by decide))
  have Z1550 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1552 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1554 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1563 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1566 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1567 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1570 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1598 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1792 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1793 := (m.upC 34 0 [35, 42, 2] (by decide))
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1830 := (m.upC 34 1 [42, 50, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1841 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1852 := (m.upC 35 0 [33, 43, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1860 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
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
  have Z1898 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1899 := (m.upC 36 0 [37, 44, 4] (by decide))
  have Z1913 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1936 := (m.upC 36 1 [44, 52, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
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
  have Z1970 := (m.upC 37 1 [36, 39, 33] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1980 := (m.upC 37 1 [39, 33, 45] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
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
  have Z2000 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2015 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2023 := (m.upC 38 1 [39, 36, 34] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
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
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2096 := (m.lowC 39 1 [38, 37, 35, 47, 55] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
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
  have Z2174 := (m.upC 41 0 [45, 57, 9] (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2176 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2195 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2197 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2199 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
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
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2245 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2248 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2250 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2252 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2298 := (m.upC 44 0 [45, 40] (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
  have Z2307 := (m.upC 44 0 [40, 60] (by decide))
  have Z2309 := (m.upC 44 0 [36, 60] (by decide))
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
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2454 := (m.upC 47 0 [43, 63, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2633 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2639 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2645 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2646 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2648 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2649 := (m.lowC 51 0 [50, 49, 55, 59, 35] (by decide))
  have Z2651 := (m.lowC 51 0 [50, 49, 55, 35, 19] (by decide))
  have Z2652 := (m.lowC 51 0 [50, 49, 59, 35, 19] (by decide))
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
  have Z2737 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2743 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2756 := (m.lowC 53 0 [52, 55, 49, 61, 21] (by decide))
  have Z2757 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2759 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2769 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2770 := (m.upC 53 1 [52, 37, 21] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2778 := (m.upC 53 1 [49, 61, 21] (by decide))
  have Z2779 := (m.upC 53 1 [49, 37, 21] (by decide))
  have Z2780 := (m.upC 53 1 [61, 37, 21] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2930 := (m.upC 56 1 [58, 60, 48] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2947 := (m.upC 57 0 [56, 59, 61] (by decide))
  have Z2949 := (m.upC 57 0 [56, 59, 41] (by decide))
  have Z2957 := (m.upC 57 0 [59, 61, 49] (by decide))
  have Z2958 := (m.upC 57 0 [59, 61, 41] (by decide))
  have Z2959 := (m.upC 57 0 [59, 61, 25] (by decide))
  have Z2960 := (m.upC 57 0 [59, 49, 41] (by decide))
  have Z2962 := (m.upC 57 0 [59, 41, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2968 := (m.lowC 57 0 [56, 59, 61, 49, 25] (by decide))
  have Z2970 := (m.lowC 57 0 [56, 59, 49, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2972 := (m.lowC 57 0 [59, 61, 49, 41, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3005 := (m.upC 58 0 [59, 62, 42] (by decide))
  have Z3009 := (m.upC 58 0 [59, 42, 26] (by decide))
  have Z3015 := (m.upC 58 0 [56, 42, 26] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3045 := (m.upC 58 1 [50, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3053 := (m.upC 59 0 [58, 57, 63] (by decide))
  have Z3063 := (m.upC 59 0 [57, 63, 51] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3077 := (m.lowC 59 0 [58, 63, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
  have Z3121 := (m.upC 60 0 [62, 44, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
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
  have Z3169 := (m.upC 61 0 [63, 57, 53] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3173 := (m.upC 61 0 [63, 53, 29] (by decide))
  have Z3176 := (m.upC 61 0 [57, 53, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3185 := (m.upC 61 1 [60, 63, 57] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3191 := (m.upC 61 1 [60, 57, 29] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3220 := (m.upC 62 0 [63, 54, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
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
  have Z3264 := (m.sepC 63 (by decide))
  have Z3265 := (m.upC 63 0 [62, 61, 59] (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3269 := (m.upC 63 0 [62, 59, 55] (by decide))
  have Z3270 := (m.upC 63 0 [62, 59, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3275 := (m.upC 63 0 [61, 59, 55] (by decide))
  have Z3276 := (m.upC 63 0 [61, 59, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3281 := (m.upC 63 0 [59, 55, 47] (by decide))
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
  have Z3324 := (m.conC 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3395 := (m.bitC 7 3 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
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
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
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
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3671 := (m.bitC 37 0 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3680 := (m.bitC 38 0 (by decide))
  have Z3682 := (m.bitC 38 1 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3684 := (m.bitC 38 3 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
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
  have Z3847 := (m.bitC 57 3 (by decide))
  have Z3848 := (m.bitC 57 4 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3979 := (m.poolC true [7, 13] [32] 0 0 (by decide))
  have Z3983 := (m.poolC true [7, 14] [32] 0 0 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4031 := (m.poolC true [7, 47] [32] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4154 := (m.poolC true [13, 35] [16] 1 0 (by decide))
  have Z4157 := (m.poolC true [13, 37] [16] 0 0 (by decide))
  have Z4213 := (m.poolC true [14, 31] [16] 0 0 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4215 := (m.poolC true [14, 31] [32] 0 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4218 := (m.poolC true [14, 35] [16] 1 0 (by decide))
  have Z4262 := (m.poolC true [19, 25] [16] 1 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4575 := (m.poolC true [31, 55] [32] 0 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4773 := (m.poolC true [7, 14, 28] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4791 := (m.poolC true [7, 19, 37] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4797 := (m.poolC true [7, 19, 61] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4854 := (m.poolC true [7, 28, 47] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4869 := (m.poolC true [7, 35, 38] [] 0 0 (by decide))
  have Z4871 := (m.poolC true [7, 35, 47] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4876 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z4878 := (m.poolC true [7, 37, 47] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4885 := (m.poolC true [7, 38, 55] [] 0 0 (by decide))
  have Z4894 := (m.poolC true [7, 47, 55] [] 0 0 (by decide))
  have Z4898 := (m.poolC true [7, 55, 59] [] 0 0 (by decide))
  have Z4899 := (m.poolC true [7, 55, 61] [] 0 0 (by decide))
  have Z4900 := (m.poolC true [7, 55, 62] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4926 := (m.poolC true [11, 14, 28] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4929 := (m.poolC true [11, 14, 37] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4944 := (m.poolC true [11, 19, 37] [] 0 0 (by decide))
  have Z4948 := (m.poolC true [11, 19, 55] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5007 := (m.poolC true [11, 28, 47] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5025 := (m.poolC true [11, 35, 55] [] 0 0 (by decide))
  have Z5031 := (m.poolC true [11, 37, 47] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5069 := (m.poolC true [13, 14, 55] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5158 := (m.poolC true [13, 35, 38] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5181 := (m.poolC true [13, 41, 61] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5204 := (m.poolC true [14, 19, 55] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5263 := (m.poolC true [14, 28, 47] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5281 := (m.poolC true [14, 35, 55] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5305 := (m.poolC true [14, 47, 61] [] 0 0 (by decide))
  have Z5307 := (m.poolC true [14, 55, 59] [] 0 0 (by decide))
  have Z5309 := (m.poolC true [14, 55, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5324 := (m.poolC true [19, 21, 59] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5348 := (m.poolC true [19, 25, 55] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5368 := (m.poolC true [19, 28, 47] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5385 := (m.poolC true [19, 35, 47] [] 0 0 (by decide))
  have Z5386 := (m.poolC true [19, 35, 55] [] 0 0 (by decide))
  have Z5398 := (m.poolC true [19, 38, 47] [] 0 0 (by decide))
  have Z5408 := (m.poolC true [19, 47, 55] [] 0 0 (by decide))
  have Z5411 := (m.poolC true [19, 47, 62] [] 0 0 (by decide))
  have Z5412 := (m.poolC true [19, 55, 59] [] 0 0 (by decide))
  have Z5413 := (m.poolC true [19, 55, 61] [] 0 0 (by decide))
  have Z5414 := (m.poolC true [19, 55, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5441 := (m.poolC true [21, 25, 61] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5470 := (m.poolC true [21, 31, 59] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5477 := (m.poolC true [21, 35, 55] [] 0 0 (by decide))
  have Z5478 := (m.poolC true [21, 35, 59] [] 0 0 (by decide))
  have Z5503 := (m.poolC true [21, 55, 59] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5621 := (m.poolC true [25, 35, 55] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5647 := (m.poolC true [25, 55, 59] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5718 := (m.poolC true [28, 35, 38] [] 0 0 (by decide))
  have Z5720 := (m.poolC true [28, 35, 47] [] 0 0 (by decide))
  have Z5721 := (m.poolC true [28, 35, 55] [] 0 0 (by decide))
  have Z5733 := (m.poolC true [28, 38, 47] [] 0 0 (by decide))
  have Z5734 := (m.poolC true [28, 38, 55] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5743 := (m.poolC true [28, 47, 55] [] 0 0 (by decide))
  have Z5753 := (m.poolC true [31, 35, 37] [] 0 0 (by decide))
  have Z5754 := (m.poolC true [31, 35, 38] [] 0 0 (by decide))
  have Z5755 := (m.poolC true [31, 35, 41] [] 0 0 (by decide))
  have Z5756 := (m.poolC true [31, 35, 47] [] 0 0 (by decide))
  have Z5757 := (m.poolC true [31, 35, 55] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5759 := (m.poolC true [31, 35, 61] [] 0 0 (by decide))
  have Z5760 := (m.poolC true [31, 35, 62] [] 0 0 (by decide))
  have Z5761 := (m.poolC true [31, 37, 38] [] 0 0 (by decide))
  have Z5762 := (m.poolC true [31, 37, 41] [] 0 0 (by decide))
  have Z5763 := (m.poolC true [31, 37, 47] [] 0 0 (by decide))
  have Z5764 := (m.poolC true [31, 37, 55] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5767 := (m.poolC true [31, 37, 62] [] 0 0 (by decide))
  have Z5768 := (m.poolC true [31, 38, 41] [] 0 0 (by decide))
  have Z5769 := (m.poolC true [31, 38, 47] [] 0 0 (by decide))
  have Z5770 := (m.poolC true [31, 38, 55] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5772 := (m.poolC true [31, 38, 61] [] 0 0 (by decide))
  have Z5774 := (m.poolC true [31, 41, 47] [] 0 0 (by decide))
  have Z5775 := (m.poolC true [31, 41, 55] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5777 := (m.poolC true [31, 41, 61] [] 0 0 (by decide))
  have Z5778 := (m.poolC true [31, 41, 62] [] 0 0 (by decide))
  have Z5779 := (m.poolC true [31, 47, 55] [] 0 0 (by decide))
  have Z5780 := (m.poolC true [31, 47, 59] [] 0 0 (by decide))
  have Z5781 := (m.poolC true [31, 47, 61] [] 0 0 (by decide))
  have Z5782 := (m.poolC true [31, 47, 62] [] 0 0 (by decide))
  have Z5783 := (m.poolC true [31, 55, 59] [] 0 0 (by decide))
  have Z5784 := (m.poolC true [31, 55, 61] [] 0 0 (by decide))
  have Z5785 := (m.poolC true [31, 55, 62] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5788 := (m.poolC true [31, 61, 62] [] 0 0 (by decide))
  have Z5789 := (m.poolC true [35, 37, 38] [] 0 0 (by decide))
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5802 := (m.poolC true [35, 41, 47] [] 0 0 (by decide))
  have Z5807 := (m.poolC true [35, 47, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5828 := (m.poolC true [37, 47, 55] [] 0 0 (by decide))
  have Z5838 := (m.poolC true [38, 41, 47] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5849 := (m.poolC true [38, 55, 62] [] 0 0 (by decide))
  have Z5856 := (m.poolC true [41, 47, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5956 := (m.poolC false [3, 5] [46] 0 1 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5976 := (m.poolC false [3, 18] [46] 0 1 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z5996 := (m.poolC false [3, 29] [46] 0 1 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6005 := (m.poolC false [3, 39] [40] 0 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6007 := (m.poolC false [3, 39] [46] 0 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6014 := (m.poolC false [3, 53] [40] 1 0 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6032 := (m.poolC false [5, 6] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6048 := (m.poolC false [5, 18] [46] 0 1 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6070 := (m.poolC false [5, 30] [40] 1 0 (by decide))
  have Z6072 := (m.poolC false [5, 30] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6086 := (m.poolC false [5, 53] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6092 := (m.poolC false [5, 54] [46] 0 1 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6098 := (m.poolC false [5, 63] [40] 1 0 (by decide))
  have Z6100 := (m.poolC false [5, 63] [46] 0 1 (by decide))
  have Z6112 := (m.poolC false [6, 17] [46] 0 1 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6120 := (m.poolC false [6, 20] [46] 0 1 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 53] [46] 0 1 (by decide))
  have Z6160 := (m.poolC false [6, 54] [46] 0 1 (by decide))
  have Z6168 := (m.poolC false [6, 63] [46] 0 1 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6204 := (m.poolC false [9, 30] [46] 0 1 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6296 := (m.poolC false [17, 18] [46] 0 1 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6313 := (m.poolC false [17, 29] [40] 0 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6315 := (m.poolC false [17, 29] [46] 0 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6320 := (m.poolC false [17, 30] [46] 0 1 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6328 := (m.poolC false [17, 39] [46] 0 1 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6336 := (m.poolC false [17, 53] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6340 := (m.poolC false [17, 54] [46] 0 1 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6384 := (m.poolC false [18, 51] [46] 0 1 (by decide))
  have Z6386 := (m.poolC false [18, 53] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6420 := (m.poolC false [20, 30] [46] 0 1 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6428 := (m.poolC false [20, 39] [46] 0 1 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6436 := (m.poolC false [20, 53] [46] 0 1 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6440 := (m.poolC false [20, 54] [46] 0 1 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6444 := (m.poolC false [20, 57] [46] 0 1 (by decide))
  have Z6446 := (m.poolC false [20, 63] [40] 1 0 (by decide))
  have Z6448 := (m.poolC false [20, 63] [46] 0 1 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6506 := (m.poolC false [24, 33] [40] 1 0 (by decide))
  have Z6518 := (m.poolC false [24, 53] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6572 := (m.poolC false [29, 30] [46] 0 1 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6584 := (m.poolC false [29, 51] [46] 0 1 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6588 := (m.poolC false [29, 53] [46] 0 1 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6616 := (m.poolC false [30, 53] [46] 0 1 (by decide))
  have Z6620 := (m.poolC false [30, 54] [46] 0 1 (by decide))
  have Z6624 := (m.poolC false [30, 57] [46] 0 1 (by decide))
  have Z6628 := (m.poolC false [30, 63] [46] 0 1 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6646 := (m.poolC false [33, 57] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6658 := (m.poolC false [39, 53] [40] 1 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6674 := (m.poolC false [51, 53] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6692 := (m.poolC false [53, 54] [46] 0 1 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6696 := (m.poolC false [53, 57] [46] 0 1 (by decide))
  have Z6700 := (m.poolC false [53, 63] [46] 0 1 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6716 := (m.poolC false [3, 5, 17] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6723 := (m.poolC false [3, 5, 30] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6740 := (m.poolC false [3, 6, 30] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6743 := (m.poolC false [3, 6, 51] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6750 := (m.poolC false [3, 9, 18] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6763 := (m.poolC false [3, 9, 63] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6786 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6830 := (m.poolC false [3, 24, 29] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 29, 30] [] 0 0 (by decide))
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
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6865 := (m.poolC false [3, 33, 53] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6868 := (m.poolC false [3, 33, 63] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 18] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 30] [] 0 0 (by decide))
  have Z6895 := (m.poolC false [5, 6, 39] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6898 := (m.poolC false [5, 6, 54] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6932 := (m.poolC false [5, 17, 18] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z6987 := (m.poolC false [5, 24, 51] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7010 := (m.poolC false [5, 30, 39] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7029 := (m.poolC false [5, 51, 57] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7052 := (m.poolC false [6, 9, 63] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7081 := (m.poolC false [6, 17, 63] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7089 := (m.poolC false [6, 18, 39] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7127 := (m.poolC false [6, 24, 63] [] 0 0 (by decide))
  have Z7138 := (m.poolC false [6, 29, 33] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7151 := (m.poolC false [6, 30, 63] [] 0 0 (by decide))
  have Z7153 := (m.poolC false [6, 33, 51] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7166 := (m.poolC false [6, 51, 63] [] 0 0 (by decide))
  have Z7169 := (m.poolC false [6, 53, 63] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7195 := (m.poolC false [9, 17, 33] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7210 := (m.poolC false [9, 18, 51] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7222 := (m.poolC false [9, 20, 51] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7258 := (m.poolC false [9, 29, 33] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7279 := (m.poolC false [9, 39, 53] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7286 := (m.poolC false [9, 51, 63] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7407 := (m.poolC false [17, 18, 53] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7453 := (m.poolC false [17, 29, 30] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7457 := (m.poolC false [17, 29, 53] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7473 := (m.poolC false [17, 33, 63] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [18, 53, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7620 := (m.poolC false [20, 39, 54] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7726 := (m.poolC false [24, 51, 63] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 53, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7778 := (m.poolC false [29, 33, 53] [] 0 0 (by decide))
  have Z7779 := (m.poolC false [29, 33, 54] [] 0 0 (by decide))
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
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7819 := (m.poolC false [33, 39, 53] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7826 := (m.poolC false [33, 51, 63] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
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
  intro h16 h32 h78 h84 h87 h88 h92 h96 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := posOk (f:=f) (i:=87) ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mpr h87)
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u23 := (R u87 Z1148 87)
  have u24 := (R u88 Z1201 88)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s35844 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3270,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R Z4871 u112 112),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1755,Z6028,Z1755,Z1755⟩,⟨(R u49 Z2492 49),Z7028,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z163,Z3519,Z163,Z163⟩,⟨Z1113,(R (R (R Z5148 u32 32) u78 78) u96 96),Z1113,Z1113⟩,⟨(R u109 Z1918 109),Z6398,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨Z2651,Z7408,Z2651,Z2651⟩⟩,⟨⟨(R u87 Z329 87),Z3761,(R u87 Z329 87),(R u87 Z329 87)⟩,⟨Z1312,(R Z5384 u84 84),Z1312,Z1312⟩,⟨Z2057,Z6722,Z2057,Z2057⟩,⟨Z2851,Z7608,Z2851,Z2851⟩⟩,⟨⟨(R Z507 u78 78),(R (R Z4214 u32 32) u96 96),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1501,(R (R Z5755 u32 32) u96 96),Z1501,Z1501⟩,⟨(R u107 Z2241 107),Z6880,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u45 Z3121 45),Z7832,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩⟩,⟨⟨⟨(R u65 Z28 65),Z3321,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R (R Z4917 u78 78) u120 120),Z926,Z926⟩,⟨(R u43 Z1792 43),Z6086,(R u43 Z1792 43),(R u43 Z1792 43)⟩,⟨(R u113 Z2515 113),Z7101,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3598,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨(R u88 Z1135 88),(R (R Z5168 u78 78) u120 120),(R u88 Z1135 88),(R u88 Z1135 88)⟩,⟨Z1967,Z6444,Z1967,Z1967⟩,⟨(R u113 Z2714 113),Z7456,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨Z354,Z3816,Z354,Z354⟩,⟨Z1340,(R (R Z5466 u32 32) u96 96),Z1340,Z1340⟩,⟨Z2082,Z6784,Z2082,Z2082⟩,⟨Z2942,Z7700,Z2942,Z2942⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4564 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1527,(R (R (R Z5771 u32 32) u96 96) u124 124),Z1527,Z1527⟩,⟨(R u45 Z2300 45),Z6912,(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3176⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3378,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R u87 Z981 87),(R (R (R Z5017 u32 32) u96 96) u120 120),(R u87 Z981 87),(R u87 Z981 87)⟩,⟨Z1858,Z6182,Z1858,Z1858⟩,⟨(R u113 Z2549 113),Z7169,(R u113 Z2549 113),(R u113 Z2549 113)⟩⟩,⟨⟨Z256,Z3654,Z256,Z256⟩,⟨(R u88 (R u87 Z1184 87) 88),(R Z5263 u112 112),(R u88 (R u87 Z1184 87) 88),(R u88 (R u87 Z1184 87) 88)⟩,⟨Z1990,Z6588,Z1990,Z1990⟩,⟨Z2757,Z7485,Z2757,Z2757⟩⟩,⟨⟨(R u88 Z391 88),Z3848,(R u88 Z391 88),(R u88 Z391 88)⟩,⟨Z1371,(R (R Z5615 u32 32) u96 96),Z1371,Z1371⟩,⟨Z2176,Z6812,Z2176,Z2176⟩,⟨Z2989,Z7777,Z2989,Z2989⟩⟩,⟨⟨(R u109 Z663 109),Z4740,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨(R Z1567 u96 96),(R (R Z5788 u32 32) u96 96),(R Z1567 u96 96),(R Z1567 u96 96)⟩,⟨(R u109 Z2325 109),Z6958,(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3202⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3460,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R Z1068 u23 23),(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),(R Z1068 u23 23),(R Z1068 u23 23)⟩,⟨Z1879,Z6320,Z1879,Z1879⟩,⟨(R u113 Z2603 113),Z7260,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨Z289,Z3710,Z289,Z289⟩,⟨Z1278,(R (R Z5324 u84 84) u124 124),Z1278,Z1278⟩,⟨Z2032,Z6653,Z2032,Z2032⟩,⟨(R Z2809 u23 23),Z7557,(R Z2809 u23 23),(R Z2809 u23 23)⟩⟩,⟨⟨Z469,Z3881,Z469,Z469⟩,⟨(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R (R Z5710 u32 32) u96 96),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1464 u84 84) 92) u96 96) u124 124)⟩,⟨(R u43 Z2223 43),Z6856,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u107 Z3041 107),Z7795,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R Z774 u80 80),(R (R Z4828 u32 32) u96 96),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨(R u87 Z1613 87),Z5962,(R u87 Z1613 87),(R u87 Z1613 87)⟩,⟨(R u109 Z2361 109),Z7005,(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3239⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),Z3278,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4879 u120 120),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1770,Z6044,Z1770,Z1770⟩,⟨(R u49 Z2499 49),Z7033,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨Z174,Z3525,Z174,Z174⟩,⟨(R Z1121 u24 24),(R (R (R (R Z5152 u32 32) u78 78) u96 96) u112 112),(R Z1121 u24 24),(R Z1121 u24 24)⟩,⟨(R u109 Z1931 109),Z6416,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R Z2677 u84 84) u120 120),Z7415,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z333,Z3767,Z333,Z333⟩,⟨Z1316,(R (R (R Z5408 u84 84) u112 112) u120 120),Z1316,Z1316⟩,⟨Z2061,Z6726,Z2061,Z2061⟩,⟨Z2861,Z7617,Z2861,Z2861⟩⟩,⟨⟨(R Z511 u78 78),(R Z4262 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1509,(R (R Z5759 u32 32) u96 96),Z1509,Z1509⟩,⟨(R u43 Z2246 43),Z6887,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨(R u109 Z3139 109),Z7838,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3326,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z932 u84 84),(R (R (R Z4942 u32 32) u84 84) u96 96),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R u107 Z1819 107),Z6098,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨(R u113 Z2519 113),Z7139,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3608,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1140,(R Z5181 u78 78),Z1140,Z1140⟩,⟨Z1973,Z6506,Z1973,Z1973⟩,⟨(R u113 Z2725 113),Z7460,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z360,Z3821,Z360,Z360⟩,⟨(R u92 Z1344 92),(R (R Z5471 u32 32) u96 96),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R (R Z2099 u112 112) u120 120),Z6789,(R (R Z2099 u112 112) u120 120),(R (R Z2099 u112 112) u120 120)⟩,⟨Z2957,Z7708,Z2957,Z2957⟩⟩,⟨⟨(R u92 Z599 92),(R (R (R Z4571 u32 32) u96 96) u112 112),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1537,(R (R (R Z5776 u32 32) u96 96) u124 124),Z1537,Z1537⟩,⟨(R u45 Z2312 45),Z6935,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3182⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3385,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z993,Z5023,Z993,Z993⟩,⟨Z1862,Z6214,Z1862,Z1862⟩,⟨(R u113 Z2553 113),Z7195,(R u113 Z2553 113),(R u113 Z2553 113)⟩⟩,⟨⟨Z267,Z3671,Z267,Z267⟩,⟨(R u87 Z1194 87),(R (R Z5271 u32 32) u96 96),(R u87 Z1194 87),(R u87 Z1194 87)⟩,⟨Z1994,Z6597,Z1994,Z1994⟩,⟨Z2770,Z7517,Z2770,Z2770⟩⟩,⟨⟨(R Z401 u80 80),Z3860,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u92 Z1388 92),(R (R Z5647 u120 120) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2197,Z6830,Z2197,Z2197⟩,⟨(R Z2993 u124 124),Z7782,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨(R u16 Z682 16),(R Z4753 u78 78),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨(R (R Z1571 u78 78) u96 96),(R Z5798 u120 120),(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨Z2329,Z6965,Z2329,Z2329⟩,Z3206⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3493,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1076,(R (R (R Z5084 u78 78) u84 84) u120 120),Z1076,Z1076⟩,⟨Z1883,Z6332,Z1883,Z1883⟩,⟨(R u113 Z2614 113),Z7278,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨Z296,Z3716,Z296,Z296⟩,⟨Z1284,(R (R Z5349 u84 84) u124 124),Z1284,Z1284⟩,⟨Z2044,Z6670,Z2044,Z2044⟩,⟨(R u87 Z2828 87),Z7566,(R u87 Z2828 87),(R u87 Z2828 87)⟩⟩,⟨⟨Z480,Z3885,Z480,Z480⟩,⟨Z1468,(R (R (R Z5714 u32 32) u96 96) u124 124),Z1468,Z1468⟩,⟨(R u107 Z2228 107),Z6863,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R Z3047 u124 124),Z7803,(R Z3047 u124 124),(R Z3047 u124 124)⟩⟩,⟨⟨(R u16 Z779 16),(R Z4854 u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1617,Z5978,Z1617,Z1617⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7010,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3246⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),(R (R (R Z3313 u96 96) u112 112) u124 124),(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z896,(R Z4899 u120 120),Z896,Z896⟩,⟨Z1775,Z6058,Z1775,Z1775⟩,⟨(R u113 Z2507 113),Z7069,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨Z182,Z3557,Z182,Z182⟩,⟨(R u88 Z1125 88),(R (R (R Z5156 u32 32) u78 78) u96 96),(R u88 Z1125 88),(R u88 Z1125 88)⟩,⟨Z1955,Z6426,Z1955,Z1955⟩,⟨Z2681,Z7420,Z2681,Z2681⟩⟩,⟨⟨(R u87 Z340 87),Z3793,(R u87 Z340 87),(R u87 Z340 87)⟩,⟨Z1326,(R (R Z5414 u84 84) u120 120),Z1326,Z1326⟩,⟨Z2065,Z6742,Z2065,Z2065⟩,⟨Z2893,Z7622,Z2893,Z2893⟩⟩,⟨⟨(R u107 Z542 107),(R (R Z4432 u32 32) u96 96),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨Z1515,(R (R (R Z5763 u32 32) u96 96) u112 112),Z1515,Z1515⟩,⟨(R u43 Z2250 43),Z6895,(R u43 Z2250 43),(R u43 Z2250 43)⟩,⟨(R u109 Z3147 109),Z7845,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3351,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z945,(R (R Z4992 u32 32) u96 96),Z945,Z945⟩,⟨Z1833,Z6120,Z1833,Z1833⟩,⟨(R u49 Z2525 49),Z7144,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨(R u65 Z231 65),Z3632,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u88 (R u87 Z1176 87) 88),(R Z5199 u84 84),(R u88 (R u87 Z1176 87) 88),(R u88 (R u87 Z1176 87) 88)⟩,⟨Z1980,Z6532,Z1980,Z1980⟩,⟨Z2737,Z7473,Z2737,Z2737⟩⟩,⟨⟨(R u16 Z368 16),Z3826,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨(R u92 Z1348 92),(R (R Z5503 u120 120) u124 124),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z6797,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,⟨Z2962,Z7729,Z2962,Z2962⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R Z4576 u32 32) u96 96) u120 120),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R Z1541 u32 32),(R (R (R (R Z5780 u32 32) u96 96) u112 112) u124 124),(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R u109 Z2316 109),Z6940,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3189⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3403,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R (R Z1014 u24 24) u28 28),(R Z5064 u78 78),(R (R Z1014 u24 24) u28 28),(R (R Z1014 u24 24) u28 28)⟩,⟨Z1867,Z6230,Z1867,Z1867⟩,⟨(R u113 Z2557 113),Z7218,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z271,Z3680,Z271,Z271⟩,⟨Z1254,(R (R Z5275 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2006,Z6620,Z2006,Z2006⟩,⟨Z2780,Z7534,Z2780,Z2780⟩⟩,⟨⟨(R u65 Z434 65),Z3866,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R u92 Z1393 92),(R (R Z5666 u32 32) u96 96),(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨Z2203,Z6848,Z2203,Z2203⟩,⟨Z2997,Z7786,Z2997,Z2997⟩⟩,⟨⟨Z696,(R Z4766 u78 78),Z696,Z696⟩,⟨Z1588,(R Z5819 u120 120),Z1588,Z1588⟩,⟨(R u45 Z2333 45),Z6970,(R u45 Z2333 45),(R u45 Z2333 45)⟩,Z3210⟩⟩,⟨⟨⟨Z139,Z3500,Z139,Z139⟩,⟨Z1095,(R Z5094 u78 78),Z1095,Z1095⟩,⟨Z1887,Z6346,Z1887,Z1887⟩,⟨Z2628,Z7289,Z2628,Z2628⟩⟩,⟨⟨Z300,Z3722,Z300,Z300⟩,⟨Z1293,(R (R (R Z5374 u32 32) u84 84) u96 96),Z1293,Z1293⟩,⟨Z2049,Z6692,Z2049,Z2049⟩,⟨(R u87 Z2833 87),Z7597,(R u87 Z2833 87),(R u87 Z2833 87)⟩⟩,⟨⟨Z485,(R (R Z4010 u32 32) u96 96),Z485,Z485⟩,⟨Z1489,(R Z5720 u112 112),Z1489,Z1489⟩,⟨(R u107 Z2233 107),Z6869,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R Z3074 u28 28),Z7819,(R Z3074 u28 28),(R Z3074 u28 28)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4862 u32 32) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨(R u49 (R u1 Z1697 1) 49),Z6005,(R u49 (R u1 Z1697 1) 49),(R u49 (R u1 Z1697 1) 49)⟩,⟨(R u109 (R u107 Z2420 107) 109),Z7016,(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,Z3261⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3317,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z905,(R Z4913 u78 78),Z905,Z905⟩,⟨Z1781,Z6072,Z1781,Z1781⟩,⟨(R u113 Z2511 113),Z7081,(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R Z191 u84 84),Z3572,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1130,(R (R Z5161 u78 78) u120 120),Z1130,Z1130⟩,⟨Z1962,Z6436,Z1962,Z1962⟩,⟨(R u49 Z2700 49),Z7443,(R u49 Z2700 49),(R u49 Z2700 49)⟩⟩,⟨⟨(R u87 Z345 87),Z3800,(R u87 Z345 87),(R u87 Z345 87)⟩,⟨(R u92 Z1335 92),(R (R Z5444 u32 32) u96 96),(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨Z2069,Z6755,Z2069,Z2069⟩,⟨(R u113 Z2928 113),Z7629,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4516 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1519,(R (R Z5767 u32 32) u96 96),Z1519,Z1519⟩,⟨(R u107 Z2272 107),Z6900,(R u107 Z2272 107),(R u107 Z2272 107)⟩,Z3158⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3359,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z960,(R (R Z5013 u32 32) u96 96),Z960,Z960⟩,⟨Z1850,Z6160,Z1850,Z1850⟩,⟨(R u49 Z2529 49),Z7158,(R u49 Z2529 49),(R u49 Z2529 49)⟩⟩,⟨⟨(R u65 Z239 65),Z3639,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u88 (R u87 Z1180 87) 88),(R (R Z5212 u32 32) u96 96),(R u88 (R u87 Z1180 87) 88),(R u88 (R u87 Z1180 87) 88)⟩,⟨Z1986,Z6580,Z1986,Z1986⟩,⟨Z2749,Z7479,Z2749,Z2749⟩⟩,⟨⟨(R u88 Z382 88),Z3830,(R u88 Z382 88),(R u88 Z382 88)⟩,⟨Z1352,(R (R Z5610 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6803,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2971,Z7771,Z2971,Z2971⟩⟩,⟨⟨(R u45 Z637 45),(R (R Z4584 u32 32) u96 96),(R u45 Z637 45),(R u45 Z637 45)⟩,⟨Z1552,(R (R (R Z5784 u32 32) u96 96) u120 120),Z1552,Z1552⟩,⟨(R u109 Z2321 109),Z6945,(R u109 Z2321 109),(R u109 Z2321 109)⟩,Z3197⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3417,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R Z1063 u23 23),(R (R Z5070 u78 78) u124 124),(R Z1063 u23 23),(R Z1063 u23 23)⟩,⟨Z1875,Z6313,Z1875,Z1875⟩,⟨(R u49 Z2576 49),Z7246,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z277,Z3686,Z277,Z277⟩,⟨Z1267,(R Z5305 u112 112),Z1267,Z1267⟩,⟨Z2018,Z6634,Z2018,Z2018⟩,⟨(R Z2784 u120 120),Z7541,(R Z2784 u120 120),(R Z2784 u120 120)⟩⟩,⟨⟨(R u65 Z449 65),Z3875,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨Z1412,(R (R Z5670 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u43 Z2210 43),Z6852,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u43 Z3009 43),Z7790,(R u43 Z3009 43),(R u43 Z3009 43)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4791 u84 84),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨(R u87 Z1609 87),(R Z5849 u120 120),(R u87 Z1609 87),(R u87 Z1609 87)⟩,⟨(R u45 Z2337 45),Z7001,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3234⟩⟩,⟨⟨⟨Z158,Z3506,Z158,Z158⟩,⟨Z1103,(R (R (R Z5128 u32 32) u78 78) u96 96),Z1103,Z1103⟩,⟨(R u45 Z1892 45),Z6378,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨Z2646,Z7402,Z2646,Z2646⟩⟩,⟨⟨(R Z324 u23 23),Z3756,(R Z324 u23 23),(R Z324 u23 23)⟩,⟨Z1304,(R (R (R (R Z5378 u32 32) u84 84) u96 96) u120 120),Z1304,Z1304⟩,⟨Z2053,Z6708,Z2053,Z2053⟩,⟨Z2843,Z7601,Z2843,Z2843⟩⟩,⟨⟨Z500,(R (R (R Z4152 u32 32) u78 78) u96 96),Z500,Z500⟩,⟨Z1497,Z5741,Z1497,Z1497⟩,⟨(R u107 Z2237 107),Z6873,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R Z3078 u28 28),Z7825,(R Z3078 u28 28),(R Z3078 u28 28)⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4866 u32 32) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨Z1731,Z6012,Z1731,Z1731⟩,⟨(R u16 Z2455 16),Z7023,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3265⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3272,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u113 (R u65 Z866 65) 113),(R Z4872 u120 120),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1756,Z6032,Z1756,Z1756⟩,⟨(R u49 Z2493 49),Z7029,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z164,Z3521,Z164,Z164⟩,⟨Z1114,(R (R (R Z5149 u32 32) u78 78) u96 96),Z1114,Z1114⟩,⟨(R u109 Z1924 109),Z6400,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨Z2652,Z7410,Z2652,Z2652⟩⟩,⟨⟨Z330,Z3762,Z330,Z330⟩,⟨Z1313,(R (R Z5385 u84 84) u112 112),Z1313,Z1313⟩,⟨Z2058,Z6723,Z2058,Z2058⟩,⟨Z2852,Z7611,Z2852,Z2852⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4215 u32 32) u96 96),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1504,(R (R (R Z5756 u32 32) u96 96) u112 112),Z1504,Z1504⟩,⟨(R u43 Z2243 43),Z6882,(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u45 Z3124 45),Z7833,(R u45 Z3124 45),(R u45 Z3124 45)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3322,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z929,Z4926,Z929,Z929⟩,⟨(R u43 Z1793 43),Z6090,(R u43 Z1793 43),(R u43 Z1793 43)⟩,⟨(R u113 Z2516 113),Z7103,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3601,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u88 Z1136 88),(R Z5170 u78 78),(R u88 Z1136 88),(R u88 Z1136 88)⟩,⟨Z1969,Z6446,Z1969,Z1969⟩,⟨(R u113 Z2718 113),Z7457,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3817,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1341,(R (R (R Z5468 u32 32) u96 96) u112 112),Z1341,Z1341⟩,⟨Z2088,Z6785,Z2088,Z2088⟩,⟨Z2946,Z7701,Z2946,Z2946⟩⟩,⟨⟨Z565,(R (R Z4566 u32 32) u96 96),Z565,Z565⟩,⟨Z1528,(R (R Z5772 u32 32) u96 96),Z1528,Z1528⟩,⟨(R u45 Z2306 45),Z6916,(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3179⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3380,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨Z982,(R (R (R Z5018 u32 32) u96 96) u124 124),Z982,Z982⟩,⟨Z1859,Z6198,Z1859,Z1859⟩,⟨(R u113 Z2550 113),Z7189,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z261,Z3656,Z261,Z261⟩,⟨(R u87 Z1187 87),(R (R Z5268 u32 32) u96 96),(R u87 Z1187 87),(R u87 Z1187 87)⟩,⟨Z1991,Z6592,Z1991,Z1991⟩,⟨Z2759,Z7487,Z2759,Z2759⟩⟩,⟨⟨Z392,Z3854,Z392,Z392⟩,⟨(R Z1383 u28 28),(R Z5621 u120 120),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2177,Z6813,Z2177,Z2177⟩,⟨Z2990,Z7778,Z2990,Z2990⟩⟩,⟨⟨(R u109 Z664 109),(R (R Z4741 u32 32) u96 96),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨(R (R Z1568 u78 78) u96 96),Z5789,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u109 Z2326 109),Z6960,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3203⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3488,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u87 Z1070 87),(R (R Z5079 u78 78) u84 84),(R u87 Z1070 87),(R u87 Z1070 87)⟩,⟨Z1880,Z6326,Z1880,Z1880⟩,⟨(R u113 Z2604 113),Z7261,(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨Z292,Z3712,Z292,Z292⟩,⟨Z1279,(R (R (R Z5342 u32 32) u84 84) u96 96),Z1279,Z1279⟩,⟨Z2038,Z6654,Z2038,Z2038⟩,⟨(R Z2810 u23 23),Z7558,(R Z2810 u23 23),(R Z2810 u23 23)⟩⟩,⟨⟨Z472,Z3882,Z472,Z472⟩,⟨(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R (R Z5711 u32 32) u96 96),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1465 u84 84) 92) u96 96) u124 124)⟩,⟨(R u43 Z2225 43),Z6857,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u107 Z3042 107),Z7796,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R Z775 u80 80),Z4831,(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1614,Z5970,Z1614,Z1614⟩,⟨(R u109 Z2363 109),Z7006,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3241⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3281,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨Z883,(R Z4885 u120 120),Z883,Z883⟩,⟨Z1771,Z6046,Z1771,Z1771⟩,⟨(R u49 Z2500 49),Z7035,(R u49 Z2500 49),(R u49 Z2500 49)⟩⟩,⟨⟨Z176,Z3528,Z176,Z176⟩,⟨(R u88 Z1122 88),(R (R (R (R Z5153 u32 32) u78 78) u96 96) u120 120),(R u88 Z1122 88),(R u88 Z1122 88)⟩,⟨(R u109 Z1936 109),Z6418,(R u109 Z1936 109),(R u109 Z1936 109)⟩,⟨(R (R Z2678 u84 84) u124 124),Z7417,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨(R u87 Z334 87),Z3769,(R u87 Z334 87),(R u87 Z334 87)⟩,⟨Z1317,(R (R Z5411 u84 84) u112 112),Z1317,Z1317⟩,⟨Z2062,Z6730,Z2062,Z2062⟩,⟨(R Z2864 u24 24),Z7618,(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨(R u43 Z522 43),(R (R (R Z4274 u32 32) u84 84) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨Z1510,(R (R Z5760 u32 32) u96 96),Z1510,Z1510⟩,⟨(R u43 Z2247 43),Z6888,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨(R u109 Z3141 109),Z7839,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3327,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z933 u84 84),(R Z4944 u84 84),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u107 Z1827 107),Z6100,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u113 Z2521 113),Z7140,(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3609,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1141,(R (R Z5188 u78 78) u120 120),Z1141,Z1141⟩,⟨Z1975,Z6518,Z1975,Z1975⟩,⟨(R u113 Z2726 113),Z7463,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z362 16),Z3823,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u92 Z1345 92),(R (R Z5472 u32 32) u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R (R Z2100 u112 112) u120 120),Z6790,(R (R Z2100 u112 112) u120 120),(R (R Z2100 u112 112) u120 120)⟩,⟨Z2958,Z7711,Z2958,Z2958⟩⟩,⟨⟨(R u92 Z605 92),(R (R (R Z4572 u32 32) u96 96) u112 112),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1538,(R (R Z5777 u32 32) u96 96),Z1538,Z1538⟩,⟨(R u109 Z2313 109),Z6937,(R u109 Z2313 109),(R u109 Z2313 109)⟩,Z3184⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3388,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z999,(R Z5025 u120 120),Z999,Z999⟩,⟨Z1863,Z6218,Z1863,Z1863⟩,⟨(R u113 Z2554 113),Z7200,(R u113 Z2554 113),(R u113 Z2554 113)⟩⟩,⟨⟨Z268,Z3672,Z268,Z268⟩,⟨(R u87 Z1200 87),(R (R (R Z5272 u32 32) u96 96) u112 112),(R u87 Z1200 87),(R u87 Z1200 87)⟩,⟨Z1995,Z6598,Z1995,Z1995⟩,⟨Z2777,Z7531,Z2777,Z2777⟩⟩,⟨⟨Z406,Z3861,Z406,Z406⟩,⟨(R u92 Z1389 92),(R (R Z5653 u32 32) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2199,Z6833,Z2199,Z2199⟩,⟨(R Z2994 u124 124),Z7783,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨(R u16 Z683 16),(R (R (R Z4758 u32 32) u78 78) u96 96),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1572,(R Z5802 u112 112),Z1572,Z1572⟩,⟨(R u45 Z2330 45),Z6966,(R u45 Z2330 45),(R u45 Z2330 45)⟩,Z3207⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3495,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u87 Z1082 87),(R (R Z5086 u78 78) u84 84),(R u87 Z1082 87),(R u87 Z1082 87)⟩,⟨Z1884,Z6336,Z1884,Z1884⟩,⟨(R u113 Z2616 113),Z7279,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3718,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1286,(R (R (R Z5363 u32 32) u84 84) u96 96),Z1286,Z1286⟩,⟨Z2046,Z6672,Z2046,Z2046⟩,⟨Z2830,Z7579,Z2830,Z2830⟩⟩,⟨⟨Z481,(R Z3979 u78 78),Z481,Z481⟩,⟨Z1471,(R (R Z5715 u32 32) u96 96),Z1471,Z1471⟩,⟨(R u107 Z2229 107),Z6865,(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨Z3053,Z7804,Z3053,Z3053⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4859 u32 32) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨(R u87 Z1618 87),Z5994,(R u87 Z1618 87),(R u87 Z1618 87)⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7011,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3250⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),(R (R (R Z3314 u96 96) u112 112) u120 120),(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z898,(R Z4900 u120 120),Z898,Z898⟩,⟨Z1778,Z6066,Z1778,Z1778⟩,⟨(R u113 Z2508 113),Z7073,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z185,Z3559,Z185,Z185⟩,⟨Z1126,(R Z5157 u78 78),Z1126,Z1126⟩,⟨Z1956,Z6428,Z1956,Z1956⟩,⟨(R u49 Z2682 49),Z7422,(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z341,Z3794,Z341,Z341⟩,⟨Z1327,(R (R Z5415 u84 84) u124 124),Z1327,Z1327⟩,⟨Z2066,Z6743,Z2066,Z2066⟩,⟨(R u49 Z2902 49),Z7623,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R u107 Z545 107),(R (R Z4474 u32 32) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1516,(R (R (R Z5764 u32 32) u96 96) u120 120),Z1516,Z1516⟩,⟨(R u43 Z2251 43),Z6896,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨(R u109 Z3150 109),Z7848,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3352,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨(R Z957 u23 23),(R (R Z5002 u32 32) u96 96),(R Z957 u23 23),(R Z957 u23 23)⟩,⟨Z1837,Z6134,Z1837,Z1837⟩,⟨(R u49 Z2526 49),Z7146,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨(R u65 Z232 65),Z3633,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u88 (R u87 Z1177 87) 88),(R Z5201 u84 84),(R u88 (R u87 Z1177 87) 88),(R u88 (R u87 Z1177 87) 88)⟩,⟨Z1981,Z6572,Z1981,Z1981⟩,⟨Z2743,Z7474,Z2743,Z2743⟩⟩,⟨⟨(R u16 Z371 16),Z3827,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1349 92),(R (R Z5598 u32 32) u96 96),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z6798,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨Z2965,Z7732,Z2965,Z2965⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4578 u32 32) u96 96) u124 124),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1544,(R (R (R Z5781 u32 32) u96 96) u112 112),Z1544,Z1544⟩,⟨(R u109 Z2317 109),Z6941,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3191⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3410,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R (R Z1015 u24 24) u28 28),(R Z5066 u78 78),(R (R Z1015 u24 24) u28 28),(R (R Z1015 u24 24) u28 28)⟩,⟨Z1869,Z6232,Z1869,Z1869⟩,⟨(R u113 Z2558 113),Z7222,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z272,Z3682,Z272,Z272⟩,⟨Z1255,(R (R Z5276 u32 32) u96 96),Z1255,Z1255⟩,⟨Z2012,Z6624,Z2012,Z2012⟩,⟨(R Z2781 u120 120),Z7535,(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨(R u65 Z437 65),Z3868,(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1394 92),(R (R (R Z5667 u32 32) u96 96) u112 112),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨Z2204,Z6849,Z2204,Z2204⟩,⟨(R Z2998 u124 124),Z7787,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z724,Z4773,Z724,Z724⟩,⟨Z1591,(R (R Z5828 u112 112) u120 120),Z1591,Z1591⟩,⟨(R u45 Z2334 45),Z6983,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3211⟩⟩,⟨⟨⟨Z141,Z3501,Z141,Z141⟩,⟨Z1100,(R Z5096 u78 78),Z1100,Z1100⟩,⟨Z1888,Z6348,Z1888,Z1888⟩,⟨Z2633,Z7291,Z2633,Z2633⟩⟩,⟨⟨Z309,Z3735,Z309,Z309⟩,⟨Z1296,(R (R (R Z5375 u32 32) u84 84) u96 96),Z1296,Z1296⟩,⟨Z2050,Z6694,Z2050,Z2050⟩,⟨(R Z2834 u120 120),Z7598,(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z488,(R (R Z4012 u32 32) u96 96),Z488,Z488⟩,⟨Z1490,(R Z5721 u120 120),Z1490,Z1490⟩,⟨(R u107 Z2234 107),Z6870,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R Z3075 u28 28),Z7822,(R Z3075 u28 28),(R Z3075 u28 28)⟩⟩,⟨⟨(R u16 Z788 16),(R (R (R Z4863 u32 32) u96 96) u112 112),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6006,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7017,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,Z3262⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3318,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z906,(R Z4914 u78 78),Z906,Z906⟩,⟨Z1782,Z6074,Z1782,Z1782⟩,⟨(R u113 Z2512 113),Z7086,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3574,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨(R u88 Z1132 88),(R (R Z5162 u78 78) u124 124),(R u88 Z1132 88),(R u88 Z1132 88)⟩,⟨Z1964,Z6438,Z1964,Z1964⟩,⟨(R u113 Z2708 113),Z7453,(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨(R u87 Z346 87),Z3810,(R u87 Z346 87),(R u87 Z346 87)⟩,⟨(R u92 Z1336 92),(R (R Z5454 u32 32) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨Z2072,Z6758,Z2072,Z2072⟩,⟨(R u113 Z2930 113),Z7631,(R u113 Z2930 113),(R u113 Z2930 113)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4554 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1524,(R (R Z5768 u32 32) u96 96),Z1524,Z1524⟩,⟨(R u107 Z2277 107),Z6902,(R u107 Z2277 107),(R u107 Z2277 107)⟩,Z3169⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3372,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨(R Z962 u23 23),(R (R Z5014 u32 32) u96 96),(R Z962 u23 23),(R Z962 u23 23)⟩,⟨Z1852,Z6168,Z1852,Z1852⟩,⟨(R u49 Z2530 49),Z7159,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z244,Z3641,Z244,Z244⟩,⟨(R u88 (R u87 Z1181 87) 88),(R (R Z5237 u32 32) u96 96),(R u88 (R u87 Z1181 87) 88),(R u88 (R u87 Z1181 87) 88)⟩,⟨Z1987,Z6582,Z1987,Z1987⟩,⟨Z2750,Z7480,Z2750,Z2750⟩⟩,⟨⟨(R u88 Z385 88),Z3831,(R u88 Z385 88),(R u88 Z385 88)⟩,⟨Z1353,(R (R Z5611 u32 32) u96 96),Z1353,Z1353⟩,⟨Z2155,Z6805,Z2155,Z2155⟩,⟨Z2972,Z7772,Z2972,Z2972⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4588 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1554,(R (R (R Z5785 u32 32) u96 96) u120 120),Z1554,Z1554⟩,⟨(R u109 Z2322 109),Z6950,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3198⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3418,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1064 u23 23),(R Z5072 u78 78),(R Z1064 u23 23),(R Z1064 u23 23)⟩,⟨Z1876,Z6314,Z1876,Z1876⟩,⟨(R u49 Z2579 49),Z7247,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z283,Z3690,Z283,Z283⟩,⟨Z1270,(R (R Z5307 u120 120) u124 124),Z1270,Z1270⟩,⟨Z2020,Z6638,Z2020,Z2020⟩,⟨(R Z2786 u120 120),Z7552,(R Z2786 u120 120),(R Z2786 u120 120)⟩⟩,⟨⟨Z455,Z3876,Z455,Z455⟩,⟨(R u92 Z1442 92),(R (R Z5671 u32 32) u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u43 Z2212 43),Z6853,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u43 Z3015 43),Z7791,(R u43 Z3015 43),(R u43 Z3015 43)⟩⟩,⟨⟨Z750,(R (R Z4795 u84 84) u120 120),Z750,Z750⟩,⟨Z1610,(R Z5856 u112 112),Z1610,Z1610⟩,⟨(R u45 Z2338 45),Z7002,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3235⟩⟩,⟨⟨⟨Z160,Z3510,Z160,Z160⟩,⟨Z1104,(R (R (R Z5138 u32 32) u78 78) u96 96),Z1104,Z1104⟩,⟨(R u45 Z1898 45),Z6384,(R u45 Z1898 45),(R u45 Z1898 45)⟩,⟨Z2647,Z7403,Z2647,Z2647⟩⟩,⟨⟨(R Z325 u23 23),Z3758,(R Z325 u23 23),(R Z325 u23 23)⟩,⟨Z1305,(R (R (R (R Z5379 u32 32) u84 84) u96 96) u124 124),Z1305,Z1305⟩,⟨Z2054,Z6710,Z2054,Z2054⟩,⟨Z2845,Z7602,Z2845,Z2845⟩⟩,⟨⟨Z501,(R Z4154 u78 78),Z501,Z501⟩,⟨Z1498,(R (R Z5743 u112 112) u120 120),Z1498,Z1498⟩,⟨(R u107 Z2238 107),Z6874,(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨Z3105,Z7826,Z3105,Z3105⟩⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R (R Z4867 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1742,Z6014,Z1742,Z1742⟩,⟨Z2456,Z7024,Z2456,Z2456⟩,Z3266⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z5 1),Z3275,(R u1 Z5 1),(R u1 Z5 1)⟩,⟨(R u113 (R u65 Z872 65) 113),Z4876,(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1768,Z6034,Z1768,Z1768⟩,⟨(R u49 Z2495 49),Z7030,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨Z165,Z3522,Z165,Z165⟩,⟨Z1115,(R (R (R Z5150 u32 32) u78 78) u96 96),Z1115,Z1115⟩,⟨(R u109 Z1925 109),Z6406,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R Z2675 u120 120) u124 124),Z7412,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨Z331,Z3763,Z331,Z331⟩,⟨Z1314,(R (R Z5386 u84 84) u120 120),Z1314,Z1314⟩,⟨Z2059,Z6724,Z2059,Z2059⟩,⟨Z2854,Z7612,Z2854,Z2854⟩⟩,⟨⟨Z509,(R (R Z4216 u32 32) u96 96),Z509,Z509⟩,⟨Z1506,(R (R (R Z5757 u32 32) u96 96) u120 120),Z1506,Z1506⟩,⟨(R u43 Z2244 43),Z6883,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3134 109),Z7835,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3324,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z930 u84 84),(R (R Z4927 u32 32) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨(R u107 Z1815 107),Z6092,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2517 113),Z7127,(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3602,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u88 Z1137 88),(R (R Z5174 u78 78) u120 120),(R u88 Z1137 88),(R u88 Z1137 88)⟩,⟨Z1970,Z6448,Z1970,Z1970⟩,⟨(R u113 Z2719 113),Z7458,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨Z357,Z3818,Z357,Z357⟩,⟨Z1342,(R (R (R Z5469 u32 32) u96 96) u120 120),Z1342,Z1342⟩,⟨(R (R Z2096 u112 112) u120 120),Z6786,(R (R Z2096 u112 112) u120 120),(R (R Z2096 u112 112) u120 120)⟩,⟨Z2947,Z7703,Z2947,Z2947⟩⟩,⟨⟨(R u16 Z576 16),(R (R (R Z4569 u32 32) u96 96) u112 112),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1529,(R (R (R Z5774 u32 32) u96 96) u112 112),Z1529,Z1529⟩,⟨(R u45 Z2307 45),Z6932,(R u45 Z2307 45),(R u45 Z2307 45)⟩,Z3180⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3382,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z986 u84 84),(R (R Z5019 u32 32) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨Z1860,Z6204,Z1860,Z1860⟩,⟨(R u113 Z2551 113),Z7191,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z262,Z3658,Z262,Z262⟩,⟨(R u87 Z1189 87),(R (R Z5269 u32 32) u96 96),(R u87 Z1189 87),(R u87 Z1189 87)⟩,⟨Z1992,Z6594,Z1992,Z1992⟩,⟨Z2768,Z7488,Z2768,Z2768⟩⟩,⟨⟨(R u88 Z395 88),Z3858,(R u88 Z395 88),(R u88 Z395 88)⟩,⟨(R Z1385 u28 28),(R Z5622 u124 124),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨Z2178,Z6814,Z2178,Z2178⟩,⟨Z2991,Z7779,Z2991,Z2991⟩⟩,⟨⟨(R Z665 u78 78),Z4743,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨(R (R Z1569 u78 78) u96 96),(R Z5791 u112 112),(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u109 Z2327 109),Z6962,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3204⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3489,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u87 Z1071 87),(R (R Z5080 u78 78) u84 84),(R u87 Z1071 87),(R u87 Z1071 87)⟩,⟨Z1881,Z6328,Z1881,Z1881⟩,⟨(R u113 Z2605 113),Z7263,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3713,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1281,(R Z5343 u84 84),Z1281,Z1281⟩,⟨Z2041,Z6658,Z2041,Z2041⟩,⟨(R Z2813 u23 23),Z7560,(R Z2813 u23 23),(R Z2813 u23 23)⟩⟩,⟨⟨Z477,Z3883,Z477,Z477⟩,⟨Z1466,(R (R (R Z5712 u32 32) u96 96) u112 112),Z1466,Z1466⟩,⟨(R u107 Z2226 107),Z6858,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u107 Z3044 107),Z7797,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨Z776,(R (R Z4839 u32 32) u96 96),Z776,Z776⟩,⟨(R u87 Z1615 87),Z5972,(R u87 Z1615 87),(R u87 Z1615 87)⟩,⟨(R (R Z2381 u78 78) u112 112),Z7007,(R (R Z2381 u78 78) u112 112),(R (R Z2381 u78 78) u112 112)⟩,Z3242⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3311 u112 112) u120 120) u124 124),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z894,(R (R Z4894 u112 112) u120 120),Z894,Z894⟩,⟨Z1772,Z6048,Z1772,Z1772⟩,⟨(R u49 Z2505 49),Z7036,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨Z178,Z3553,Z178,Z178⟩,⟨(R u88 Z1123 88),(R (R (R (R Z5154 u32 32) u78 78) u96 96) u124 124),(R u88 Z1123 88),(R u88 Z1123 88)⟩,⟨Z1939,Z6420,Z1939,Z1939⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),Z7418,(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z335,Z3773,Z335,Z335⟩,⟨Z1324,(R (R (R Z5412 u84 84) u120 120) u124 124),Z1324,Z1324⟩,⟨Z2063,Z6739,Z2063,Z2063⟩,⟨(R Z2865 u24 24),Z7619,(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨(R u43 Z528 43),(R (R (R Z4276 u32 32) u84 84) u96 96),(R u43 Z528 43),(R u43 Z528 43)⟩,⟨Z1513,(R (R Z5761 u32 32) u96 96),Z1513,Z1513⟩,⟨(R u43 Z2248 43),Z6892,(R u43 Z2248 43),(R u43 Z2248 43)⟩,⟨(R u109 Z3143 109),Z7841,(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩⟩,⟨⟨⟨Z35,Z3328,Z35,Z35⟩,⟨Z934,(R (R Z4948 u84 84) u120 120),Z934,Z934⟩,⟨(R u107 Z1828 107),Z6112,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2522,Z7141,Z2522,Z2522⟩⟩,⟨⟨(R u65 Z226 65),Z3613,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1146,(R (R Z5190 u78 78) u124 124),Z1146,Z1146⟩,⟨Z1976,Z6526,Z1976,Z1976⟩,⟨Z2731,Z7464,Z2731,Z2731⟩⟩,⟨⟨(R u16 Z364 16),Z3824,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1346 92),(R Z5477 u120 120),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R (R Z2101 u112 112) u120 120),Z6792,(R (R Z2101 u112 112) u120 120),(R (R Z2101 u112 112) u120 120)⟩,⟨Z2959,Z7722,Z2959,Z2959⟩⟩,⟨⟨(R u92 Z607 92),(R (R (R Z4574 u32 32) u96 96) u120 120),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1539,(R (R Z5778 u32 32) u96 96),Z1539,Z1539⟩,⟨(R u109 Z2314 109),Z6938,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3185⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3390,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z1005,(R Z5031 u112 112),Z1005,Z1005⟩,⟨Z1864,Z6222,Z1864,Z1864⟩,⟨(R u113 Z2555 113),Z7201,(R u113 Z2555 113),(R u113 Z2555 113)⟩⟩,⟨⟨Z269,Z3674,Z269,Z269⟩,⟨(R u88 (R u87 Z1230 87) 88),(R (R (R Z5273 u32 32) u96 96) u120 120),(R u88 (R u87 Z1230 87) 88),(R u88 (R u87 Z1230 87) 88)⟩,⟨Z1996,Z6600,Z1996,Z1996⟩,⟨Z2778,Z7532,Z2778,Z2778⟩⟩,⟨⟨(R u1 Z414 1),Z3862,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R u92 Z1390 92),(R (R Z5663 u32 32) u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨Z2201,Z6834,Z2201,Z2201⟩,⟨(R Z2995 u124 124),Z7784,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨(R u16 Z685 16),(R Z4760 u78 78),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1584,(R (R Z5807 u112 112) u120 120),Z1584,Z1584⟩,⟨(R u45 Z2331 45),Z6967,(R u45 Z2331 45),(R u45 Z2331 45)⟩,Z3208⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3496,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u87 Z1083 87),(R Z5089 u78 78),(R u87 Z1083 87),(R u87 Z1083 87)⟩,⟨Z1885,Z6338,Z1885,Z1885⟩,⟨(R u113 Z2617 113),Z7282,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3719,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1290,(R (R Z5368 u84 84) u112 112),Z1290,Z1290⟩,⟨Z2047,Z6674,Z2047,Z2047⟩,⟨(R u87 Z2831 87),Z7584,(R u87 Z2831 87),(R u87 Z2831 87)⟩⟩,⟨⟨Z483,Z3983,Z483,Z483⟩,⟨Z1475,(R (R Z5716 u32 32) u96 96),Z1475,Z1475⟩,⟨(R u107 Z2230 107),Z6867,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨Z3063,Z7805,Z3063,Z3063⟩⟩,⟨⟨(R u16 Z782 16),(R (R Z4860 u32 32) u96 96),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨(R Z1621 u96 96),Z5996,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7012,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3258⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),(R (R (R (R Z3315 u96 96) u112 112) u120 120) u124 124),(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z899,(R Z4906 u78 78),Z899,Z899⟩,⟨Z1779,Z6068,Z1779,Z1779⟩,⟨(R u113 Z2509 113),Z7076,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R Z188 u84 84),Z3560,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1127,(R Z5158 u78 78),Z1127,Z1127⟩,⟨Z1959,Z6430,Z1959,Z1959⟩,⟨(R u49 Z2688 49),Z7435,(R u49 Z2688 49),(R u49 Z2688 49)⟩⟩,⟨⟨(R u87 Z343 87),Z3795,(R u87 Z343 87),(R u87 Z343 87)⟩,⟨(R Z1333 u28 28),(R (R Z5433 u32 32) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨Z2067,Z6747,Z2067,Z2067⟩,⟨(R u113 Z2921 113),Z7625,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R u107 Z547 107),(R (R Z4476 u32 32) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1517,(R (R (R Z5765 u32 32) u96 96) u124 124),Z1517,Z1517⟩,⟨(R u43 Z2252 43),Z6897,(R u43 Z2252 43),(R u43 Z2252 43)⟩,⟨(R u109 Z3151 109),Z7850,(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3353,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R Z958 u23 23),(R Z5007 u112 112),(R Z958 u23 23),(R Z958 u23 23)⟩,⟨Z1841,Z6136,Z1841,Z1841⟩,⟨(R u49 Z2527 49),Z7151,(R u49 Z2527 49),(R u49 Z2527 49)⟩⟩,⟨⟨(R u65 Z233 65),Z3635,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u88 (R u87 Z1178 87) 88),(R (R Z5204 u84 84) u120 120),(R u88 (R u87 Z1178 87) 88),(R u88 (R u87 Z1178 87) 88)⟩,⟨Z1982,Z6574,Z1982,Z1982⟩,⟨Z2746,Z7475,Z2746,Z2746⟩⟩,⟨⟨(R Z376 u24 24),Z3828,(R Z376 u24 24),(R Z376 u24 24)⟩,⟨Z1350,(R (R Z5608 u32 32) u96 96),Z1350,Z1350⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6800,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨Z2968,Z7769,Z2968,Z2968⟩⟩,⟨⟨(R u45 Z625 45),(R (R (R Z4580 u32 32) u96 96) u124 124),(R u45 Z625 45),(R u45 Z625 45)⟩,⟨(R Z1545 u32 32),(R (R (R Z5782 u32 32) u96 96) u112 112),(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R u109 Z2319 109),Z6942,(R u109 Z2319 109),(R u109 Z2319 109)⟩,Z3193⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3412,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1042,(R Z5067 u78 78),Z1042,Z1042⟩,⟨Z1870,Z6296,Z1870,Z1870⟩,⟨Z2574,Z7226,Z2574,Z2574⟩⟩,⟨⟨Z273,Z3683,Z273,Z273⟩,⟨Z1258,(R Z5281 u120 120),Z1258,Z1258⟩,⟨Z2015,Z6628,Z2015,Z2015⟩,⟨(R Z2782 u120 120),Z7536,(R Z2782 u120 120),(R Z2782 u120 120)⟩⟩,⟨⟨(R u65 Z440 65),Z3873,(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1395 92),(R (R (R Z5668 u32 32) u96 96) u120 120),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨Z2205,Z6850,Z2205,Z2205⟩,⟨Z2999,Z7788,Z2999,Z2999⟩⟩,⟨⟨(R u16 Z726 16),(R (R Z4774 u32 32) u96 96),(R u16 Z726 16),(R u16 Z726 16)⟩,⟨(R (R Z1593 u23 23) u32 32),(R Z5838 u112 112),(R (R Z1593 u23 23) u32 32),(R (R Z1593 u23 23) u32 32)⟩,⟨(R u45 Z2335 45),Z6987,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3220⟩⟩,⟨⟨⟨Z151,Z3503,Z151,Z151⟩,⟨Z1101,(R (R Z5098 u78 78) u120 120),Z1101,Z1101⟩,⟨Z1889,Z6350,Z1889,Z1889⟩,⟨Z2639,Z7292,Z2639,Z2639⟩⟩,⟨⟨(R Z321 u23 23),Z3737,(R Z321 u23 23),(R Z321 u23 23)⟩,⟨Z1301,(R (R (R Z5376 u32 32) u84 84) u96 96),Z1301,Z1301⟩,⟨Z2051,Z6696,Z2051,Z2051⟩,⟨Z2841,Z7599,Z2841,Z2841⟩⟩,⟨⟨Z489,(R Z4031 u112 112),Z489,Z489⟩,⟨Z1493,(R Z5733 u112 112),Z1493,Z1493⟩,⟨(R u107 Z2235 107),Z6871,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R Z3076 u28 28),Z7823,(R Z3076 u28 28),(R Z3076 u28 28)⟩⟩,⟨⟨(R u16 Z790 16),(R (R (R Z4864 u32 32) u96 96) u120 120),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6007,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u16 Z2451 16),Z7021,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3263⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3319,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z907,(R Z4915 u78 78),Z907,Z907⟩,⟨Z1784,Z6078,Z1784,Z1784⟩,⟨(R u113 Z2513 113),Z7089,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3589,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨(R u88 Z1133 88),(R Z5165 u78 78),(R u88 Z1133 88),(R u88 Z1133 88)⟩,⟨Z1965,Z6440,Z1965,Z1965⟩,⟨(R u113 Z2712 113),Z7454,(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z348,Z3811,Z348,Z348⟩,⟨(R u92 Z1337 92),(R (R Z5464 u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨Z2076,Z6763,Z2076,Z2076⟩,⟨(R u113 Z2934 113),Z7632,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4556 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1525,(R (R (R Z5769 u32 32) u96 96) u112 112),Z1525,Z1525⟩,⟨(R u45 Z2298 45),Z6908,(R u45 Z2298 45),(R u45 Z2298 45)⟩,Z3171⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3373,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R u87 Z979 87),(R (R Z5015 u32 32) u96 96),(R u87 Z979 87),(R u87 Z979 87)⟩,⟨Z1853,Z6174,Z1853,Z1853⟩,⟨(R u49 Z2531 49),Z7160,(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z247,Z3652,Z247,Z247⟩,⟨(R u88 (R u87 Z1182 87) 88),(R (R Z5248 u32 32) u96 96),(R u88 (R u87 Z1182 87) 88),(R u88 (R u87 Z1182 87) 88)⟩,⟨Z1988,Z6584,Z1988,Z1988⟩,⟨Z2754,Z7482,Z2754,Z2754⟩⟩,⟨⟨Z386,Z3842,Z386,Z386⟩,⟨Z1358,(R (R (R Z5612 u32 32) u96 96) u112 112),Z1358,Z1358⟩,⟨Z2174,Z6809,Z2174,Z2174⟩,⟨Z2978,Z7775,Z2978,Z2978⟩⟩,⟨⟨(R u109 Z659 109),(R Z4674 u112 112),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1563,(R (R (R Z5786 u32 32) u96 96) u124 124),Z1563,Z1563⟩,⟨(R u109 Z2323 109),Z6953,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3199⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3420,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1065 u23 23),(R (R Z5075 u78 78) u84 84),(R Z1065 u23 23),(R Z1065 u23 23)⟩,⟨Z1877,Z6315,Z1877,Z1877⟩,⟨(R u49 Z2588 49),Z7258,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z285,Z3691,Z285,Z285⟩,⟨Z1275,(R Z5309 u120 120),Z1275,Z1275⟩,⟨Z2021,Z6646,Z2021,Z2021⟩,⟨Z2787,Z7553,Z2787,Z2787⟩⟩,⟨⟨Z459,Z3878,Z459,Z459⟩,⟨(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R Z5708 u32 32) u96 96),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124),(R (R (R u92 (R Z1461 u84 84) 92) u96 96) u124 124)⟩,⟨(R u43 Z2213 43),Z6854,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u43 Z3018 43),Z7792,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R Z772 u80 80),(R Z4797 u84 84),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1611,Z5954,Z1611,Z1611⟩,⟨(R u45 Z2339 45),Z7003,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3236⟩⟩,⟨⟨⟨Z161,Z3512,Z161,Z161⟩,⟨Z1105,(R Z5140 u78 78),Z1105,Z1105⟩,⟨(R u45 Z1899 45),Z6386,(R u45 Z1899 45),(R u45 Z1899 45)⟩,⟨Z2648,Z7405,Z2648,Z2648⟩⟩,⟨⟨(R Z326 u23 23),Z3759,(R Z326 u23 23),(R Z326 u23 23)⟩,⟨Z1306,(R (R (R Z5380 u32 32) u84 84) u96 96),Z1306,Z1306⟩,⟨Z2055,Z6712,Z2055,Z2055⟩,⟨Z2846,Z7603,Z2846,Z2846⟩⟩,⟨⟨Z505,(R Z4157 u78 78),Z505,Z505⟩,⟨Z1499,(R (R Z5753 u32 32) u96 96),Z1499,Z1499⟩,⟨(R u107 Z2239 107),Z6875,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u45 Z3108 45),Z7827,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨(R u49 (R u1 Z846 1) 49),Z4868,(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1743,Z6018,Z1743,Z1743⟩,⟨(R u49 Z2490 49),Z7026,(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3267⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z7 1),Z3276,(R u1 Z7 1),(R u1 Z7 1)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4878 u112 112),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1769,Z6042,Z1769,Z1769⟩,⟨(R u49 Z2496 49),Z7031,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z172,Z3524,Z172,Z172⟩,⟨(R Z1117 u24 24),(R (R (R Z5151 u32 32) u78 78) u96 96),(R Z1117 u24 24),(R Z1117 u24 24)⟩,⟨(R u109 Z1930 109),Z6414,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7414,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z332 87),Z3765,(R u87 Z332 87),(R u87 Z332 87)⟩,⟨Z1315,(R (R Z5398 u84 84) u112 112),Z1315,Z1315⟩,⟨Z2060,Z6725,Z2060,Z2060⟩,⟨Z2857,Z7613,Z2857,Z2857⟩⟩,⟨⟨(R Z510 u78 78),Z4218,(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1507,(R (R (R Z5758 u32 32) u96 96) u124 124),Z1507,Z1507⟩,⟨(R u43 Z2245 43),Z6886,(R u43 Z2245 43),(R u43 Z2245 43)⟩,⟨(R u109 Z3137 109),Z7836,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3325,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z931 u84 84),Z4929,(R Z931 u84 84),(R Z931 u84 84)⟩,⟨(R u107 Z1818 107),Z6094,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2518 113),Z7138,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u1 Z213 1),Z3603,(R u1 Z213 1),(R u1 Z213 1)⟩,⟨Z1138,(R (R Z5178 u78 78) u112 112),Z1138,Z1138⟩,⟨Z1972,Z6498,Z1972,Z1972⟩,⟨(R u113 Z2720 113),Z7459,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3820,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1343,(R (R (R Z5470 u32 32) u96 96) u124 124),Z1343,Z1343⟩,⟨(R Z2098 u120 120),Z6787,(R Z2098 u120 120),(R Z2098 u120 120)⟩,⟨Z2949,Z7704,Z2949,Z2949⟩⟩,⟨⟨(R u92 Z594 92),(R (R (R Z4570 u32 32) u96 96) u112 112),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1536,(R (R (R Z5775 u32 32) u96 96) u120 120),Z1536,Z1536⟩,⟨(R u45 Z2309 45),Z6933,(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3181⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3384,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨Z992,(R (R Z5020 u32 32) u96 96),Z992,Z992⟩,⟨Z1861,Z6206,Z1861,Z1861⟩,⟨(R u113 Z2552 113),Z7193,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z265,Z3665,Z265,Z265⟩,⟨(R u87 Z1193 87),(R (R Z5270 u32 32) u96 96),(R u87 Z1193 87),(R u87 Z1193 87)⟩,⟨Z1993,Z6596,Z1993,Z1993⟩,⟨Z2769,Z7492,Z2769,Z2769⟩⟩,⟨⟨(R u88 Z398 88),Z3859,(R u88 Z398 88),(R u88 Z398 88)⟩,⟨(R u92 Z1387 92),Z5626,(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2195,Z6817,Z2195,Z2195⟩,⟨Z2992,Z7781,Z2992,Z2992⟩⟩,⟨⟨Z679,(R (R Z4752 u78 78) u84 84),Z679,Z679⟩,⟨(R Z1570 u78 78),(R Z5792 u120 120),(R Z1570 u78 78),(R Z1570 u78 78)⟩,⟨(R u109 Z2328 109),Z6963,(R u109 Z2328 109),(R u109 Z2328 109)⟩,Z3205⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3491,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u87 Z1072 87),(R (R Z5082 u78 78) u84 84),(R u87 Z1072 87),(R u87 Z1072 87)⟩,⟨Z1882,Z6330,Z1882,Z1882⟩,⟨(R u113 Z2613 113),Z7264,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3715,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1283,(R (R Z5348 u84 84) u120 120),Z1283,Z1283⟩,⟨Z2043,Z6662,Z2043,Z2043⟩,⟨Z2827,Z7563,Z2827,Z2827⟩⟩,⟨⟨Z478,Z3884,Z478,Z478⟩,⟨Z1467,(R (R (R Z5713 u32 32) u96 96) u120 120),Z1467,Z1467⟩,⟨(R u107 Z2227 107),Z6862,(R u107 Z2227 107),(R u107 Z2227 107)⟩,⟨(R u107 Z3045 107),Z7798,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u16 Z778 16),(R (R Z4849 u32 32) u96 96),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨(R u87 Z1616 87),Z5976,(R u87 Z1616 87),(R u87 Z1616 87)⟩,⟨(R u45 (R u43 Z2383 43) 45),Z7008,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,Z3244⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(R (R (R Z3312 u96 96) u120 120) u124 124),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z895,(R (R Z4898 u120 120) u124 124),Z895,Z895⟩,⟨Z1774,Z6050,Z1774,Z1774⟩,⟨(R u113 Z2506 113),Z7052,(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨Z180,Z3555,Z180,Z180⟩,⟨(R u88 Z1124 88),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u88 Z1124 88),(R u88 Z1124 88)⟩,⟨Z1943,Z6422,Z1943,Z1943⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),Z7419,(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u87 Z336 87),Z3774,(R u87 Z336 87),(R u87 Z336 87)⟩,⟨Z1325,(R (R Z5413 u84 84) u120 120),Z1325,Z1325⟩,⟨Z2064,Z6740,Z2064,Z2064⟩,⟨(R Z2866 u24 24),Z7620,(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4430 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨Z1514,(R (R Z5762 u32 32) u96 96),Z1514,Z1514⟩,⟨(R u43 Z2249 43),Z6893,(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨(R u109 Z3145 109),Z7842,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3337,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z936,(R (R Z4956 u32 32) u96 96),Z936,Z936⟩,⟨(R u107 Z1830 107),Z6118,(R u107 Z1830 107),(R u107 Z1830 107)⟩,⟨(R u49 Z2523 49),Z7142,(R u49 Z2523 49),(R u49 Z2523 49)⟩⟩,⟨⟨(R u65 Z227 65),Z3620,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u88 (R u87 Z1175 87) 88),(R (R (R Z5198 u32 32) u84 84) u96 96),(R u88 (R u87 Z1175 87) 88),(R u88 (R u87 Z1175 87) 88)⟩,⟨Z1979,Z6530,Z1979,Z1979⟩,⟨Z2734,Z7467,Z2734,Z2734⟩⟩,⟨⟨Z366,Z3825,Z366,Z366⟩,⟨(R u92 Z1347 92),(R Z5478 u124 124),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6795,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨Z2960,Z7726,Z2960,Z2960⟩⟩,⟨⟨(R u92 Z611 92),(R (R (R Z4575 u32 32) u96 96) u120 120),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R Z1540 u32 32),(R (R (R (R Z5779 u32 32) u96 96) u112 112) u120 120),(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨(R u109 Z2315 109),Z6939,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3186⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3395,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R (R Z1011 u24 24) u28 28),(R (R (R Z5063 u32 32) u78 78) u96 96),(R (R Z1011 u24 24) u28 28),(R (R Z1011 u24 24) u28 28)⟩,⟨Z1866,Z6226,Z1866,Z1866⟩,⟨(R u113 Z2556 113),Z7210,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z270,Z3675,Z270,Z270⟩,⟨(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120),(R (R (R Z5274 u32 32) u96 96) u124 124),(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120),(R (R (R u88 (R Z1253 u84 84) 88) u96 96) u120 120)⟩,⟨Z2000,Z6616,Z2000,Z2000⟩,⟨Z2779,Z7533,Z2779,Z2779⟩⟩,⟨⟨Z429,Z3863,Z429,Z429⟩,⟨(R u92 Z1391 92),(R (R Z5665 u32 32) u96 96),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨Z2202,Z6838,Z2202,Z2202⟩,⟨(R Z2996 u124 124),Z7785,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z688,(R (R Z4764 u78 78) u120 120),Z688,Z688⟩,⟨Z1585,(R Z5818 u112 112),Z1585,Z1585⟩,⟨(R u45 Z2332 45),Z6968,(R u45 Z2332 45),(R u45 Z2332 45)⟩,Z3209⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3498,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1093,(R (R (R Z5092 u32 32) u78 78) u96 96),Z1093,Z1093⟩,⟨Z1886,Z6340,Z1886,Z1886⟩,⟨Z2626,Z7286,Z2626,Z2626⟩⟩,⟨⟨(R Z299 u78 78),Z3721,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1292,(R (R (R Z5373 u32 32) u84 84) u96 96),Z1292,Z1292⟩,⟨Z2048,Z6688,Z2048,Z2048⟩,⟨(R u87 Z2832 87),Z7587,(R u87 Z2832 87),(R u87 Z2832 87)⟩⟩,⟨⟨Z484,(R Z3986 u84 84),Z484,Z484⟩,⟨Z1477,Z5718,Z1477,Z1477⟩,⟨(R u107 Z2232 107),Z6868,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3073,Z7818,Z3073,Z3073⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4861 u32 32) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6002,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7015,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,Z3260⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R (R (R Z3316 u96 96) u112 112) u120 120) u124 124),(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z904,(R (R (R Z4911 u32 32) u78 78) u96 96),Z904,Z904⟩,⟨Z1780,Z6070,Z1780,Z1780⟩,⟨(R u113 Z2510 113),Z7078,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R Z190 u84 84),Z3570,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1128,(R Z5159 u78 78),Z1128,Z1128⟩,⟨Z1961,Z6434,Z1961,Z1961⟩,⟨(R u49 Z2694 49),Z7442,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨Z344,Z3799,Z344,Z344⟩,⟨(R u92 Z1334 92),Z5441,(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨Z2068,Z6750,Z2068,Z2068⟩,⟨(R u113 Z2924 113),Z7626,(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4514 u32 32) u96 96),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨Z1518,(R (R Z5766 u32 32) u96 96),Z1518,Z1518⟩,⟨(R u107 Z2270 107),Z6898,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨Z3153,Z7851,Z3153,Z3153⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3357,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨(R Z959 u23 23),(R (R Z5012 u32 32) u96 96),(R Z959 u23 23),(R Z959 u23 23)⟩,⟨Z1849,Z6156,Z1849,Z1849⟩,⟨(R u49 Z2528 49),Z7153,(R u49 Z2528 49),(R u49 Z2528 49)⟩⟩,⟨⟨(R u65 Z237 65),Z3637,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u88 (R u87 Z1179 87) 88),(R (R Z5205 u84 84) u124 124),(R u88 (R u87 Z1179 87) 88),(R u88 (R u87 Z1179 87) 88)⟩,⟨Z1985,Z6578,Z1985,Z1985⟩,⟨Z2748,Z7478,Z2748,Z2748⟩⟩,⟨⟨Z380,Z3829,Z380,Z380⟩,⟨Z1351,(R (R Z5609 u32 32) u96 96),Z1351,Z1351⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6802,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2970,Z7770,Z2970,Z2970⟩⟩,⟨⟨(R u45 Z628 45),(R (R Z4582 u32 32) u96 96),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1550,(R (R (R (R Z5783 u32 32) u96 96) u120 120) u124 124),Z1550,Z1550⟩,⟨(R u109 Z2320 109),Z6943,(R u109 Z2320 109),(R u109 Z2320 109)⟩,Z3195⟩⟩,⟨⟨⟨Z87,Z3415,Z87,Z87⟩,⟨Z1051,(R (R Z5069 u78 78) u120 120),Z1051,Z1051⟩,⟨Z1873,Z6298,Z1873,Z1873⟩,⟨Z2575,Z7239,Z2575,Z2575⟩⟩,⟨⟨Z276,Z3684,Z276,Z276⟩,⟨Z1266,(R Z5282 u124 124),Z1266,Z1266⟩,⟨Z2017,Z6630,Z2017,Z2017⟩,⟨(R Z2783 u120 120),Z7538,(R Z2783 u120 120),(R Z2783 u120 120)⟩⟩,⟨⟨(R u65 Z446 65),Z3874,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨Z1401,(R (R (R Z5669 u32 32) u96 96) u124 124),Z1401,Z1401⟩,⟨Z2206,Z6851,Z2206,Z2206⟩,⟨(R u43 Z3005 43),Z7789,(R u43 Z3005 43),(R u43 Z3005 43)⟩⟩,⟨⟨(R u16 Z729 16),(R (R (R Z4789 u32 32) u84 84) u96 96),(R u16 Z729 16),(R u16 Z729 16)⟩,⟨(R Z1598 u23 23),(R (R Z5843 u112 112) u120 120),(R Z1598 u23 23),(R Z1598 u23 23)⟩,⟨(R u45 Z2336 45),Z6991,(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3232⟩⟩,⟨⟨⟨Z157,Z3505,Z157,Z157⟩,⟨Z1102,(R (R (R Z5117 u32 32) u78 78) u96 96),Z1102,Z1102⟩,⟨Z1890,Z6368,Z1890,Z1890⟩,⟨Z2645,Z7398,Z2645,Z2645⟩⟩,⟨⟨(R Z323 u23 23),Z3739,(R Z323 u23 23),(R Z323 u23 23)⟩,⟨Z1302,(R (R (R (R Z5377 u32 32) u84 84) u96 96) u112 112),Z1302,Z1302⟩,⟨Z2052,Z6700,Z2052,Z2052⟩,⟨Z2842,Z7600,Z2842,Z2842⟩⟩,⟨⟨Z499,(R (R (R Z4150 u32 32) u78 78) u96 96),Z499,Z499⟩,⟨Z1494,(R Z5734 u120 120),Z1494,Z1494⟩,⟨(R u107 Z2236 107),Z6872,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R Z3077 u28 28),Z7824,(R Z3077 u28 28),(R Z3077 u28 28)⟩⟩,⟨⟨(R u16 Z792 16),(R (R (R Z4865 u32 32) u96 96) u124 124),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6008,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u16 Z2454 16),Z7022,(R u16 Z2454 16),(R u16 Z2454 16)⟩,Z3264⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3320,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z908,(R (R Z4916 u78 78) u112 112),Z908,Z908⟩,⟨(R u43 Z1789 43),Z6082,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2514 113),Z7098,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨Z194,Z3591,Z194,Z194⟩,⟨(R u88 Z1134 88),(R Z5166 u78 78),(R u88 Z1134 88),(R u88 Z1134 88)⟩,⟨Z1966,Z6442,Z1966,Z1966⟩,⟨(R u113 Z2713 113),Z7455,(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z353,Z3813,Z353,Z353⟩,⟨Z1338,(R (R Z5465 u32 32) u96 96),Z1338,Z1338⟩,⟨Z2079,Z6780,Z2079,Z2079⟩,⟨(R u113 Z2937 113),Z7699,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4562 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1526,(R (R (R Z5770 u32 32) u96 96) u120 120),Z1526,Z1526⟩,⟨(R u45 Z2299 45),Z6910,(R u45 Z2299 45),(R u45 Z2299 45)⟩,Z3173⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3375,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R u87 Z980 87),(R (R (R Z5016 u32 32) u96 96) u112 112),(R u87 Z980 87),(R u87 Z980 87)⟩,⟨Z1856,Z6178,Z1856,Z1856⟩,⟨(R u49 Z2532 49),Z7166,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z249,Z3653,Z249,Z249⟩,⟨(R u88 (R u87 Z1183 87) 88),(R (R Z5258 u32 32) u96 96),(R u88 (R u87 Z1183 87) 88),(R u88 (R u87 Z1183 87) 88)⟩,⟨Z1989,Z6586,Z1989,Z1989⟩,⟨Z2756,Z7483,Z2756,Z2756⟩⟩,⟨⟨(R u88 Z389 88),Z3847,(R u88 Z389 88),(R u88 Z389 88)⟩,⟨Z1360,(R (R (R Z5614 u32 32) u96 96) u124 124),Z1360,Z1360⟩,⟨Z2175,Z6811,Z2175,Z2175⟩,⟨Z2979,Z7776,Z2979,Z2979⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4694 u112 112) u120 120),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨(R (R Z1566 u78 78) u96 96),(R (R (R Z5787 u32 32) u96 96) u124 124),(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u109 Z2324 109),Z6954,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3201⟩⟩,⟨⟨⟨(R u1 Z102 1),Z3452,(R u1 Z102 1),(R u1 Z102 1)⟩,⟨Z1067,(R (R Z5077 u78 78) u84 84),Z1067,Z1067⟩,⟨Z1878,Z6316,Z1878,Z1878⟩,⟨(R u113 Z2602 113),Z7259,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z286,Z3708,Z286,Z286⟩,⟨Z1276,(R (R (R Z5317 u32 32) u84 84) u96 96),Z1276,Z1276⟩,⟨Z2023,Z6652,Z2023,Z2023⟩,⟨Z2795,Z7556,Z2795,Z2795⟩⟩,⟨⟨Z466,Z3880,Z466,Z466⟩,⟨(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R Z5709 u32 32) u96 96),(R (R (R u92 Z1462 92) u96 96) u124 124),(R (R (R u92 Z1462 92) u96 96) u124 124)⟩,⟨(R u43 Z2222 43),Z6855,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u107 Z3037 107),Z7793,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R Z773 u80 80),(R (R Z4803 u32 32) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨(R u87 Z1612 87),Z5956,(R u87 Z1612 87),(R u87 Z1612 87)⟩,⟨(R u109 Z2360 109),Z7004,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3238⟩⟩,⟨⟨⟨Z162,Z3517,Z162,Z162⟩,⟨Z1112,(R Z5142 u78 78),Z1112,Z1112⟩,⟨Z1913,Z6390,Z1913,Z1913⟩,⟨Z2649,Z7407,Z2649,Z2649⟩⟩,⟨⟨Z328,Z3760,Z328,Z328⟩,⟨Z1307,(R (R (R Z5381 u32 32) u84 84) u96 96),Z1307,Z1307⟩,⟨Z2056,Z6716,Z2056,Z2056⟩,⟨Z2848,Z7604,Z2848,Z2848⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4213 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1500,(R (R Z5754 u32 32) u96 96),Z1500,Z1500⟩,⟨(R u107 Z2240 107),Z6877,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u45 Z3115 45),Z7829,(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R u49 (R u1 Z849 1) 49),Z4869,(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1754,Z6026,Z1754,Z1754⟩,⟨(R u49 Z2491 49),Z7027,(R u49 Z2491 49),(R u49 Z2491 49)⟩,Z3269⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35844 ok35844)
