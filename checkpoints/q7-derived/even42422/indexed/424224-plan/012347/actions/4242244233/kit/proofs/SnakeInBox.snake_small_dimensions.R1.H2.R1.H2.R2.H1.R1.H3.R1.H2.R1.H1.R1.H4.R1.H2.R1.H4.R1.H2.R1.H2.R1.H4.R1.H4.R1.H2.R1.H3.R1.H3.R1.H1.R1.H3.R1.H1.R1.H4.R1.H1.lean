import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1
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
private def s29784 : Store4 := (node (node (node (node (node (node (lf 3589) (lf 222127) (lf 3589) (lf 3589)) (node (lf 28604965) (lf 14594320924700) (lf 28604965) (lf 28604965)) (node (lf 6020685853350202382) (lf 17622159654948) (lf 6020685853350202382) (lf 6020685853350202382)) (node (lf 17486886587598) (lf 15962004813838) (lf 17486886587598) (lf 17486886587598))) (node (node (lf 27017941637) (lf 211867) (lf 27017941637) (lf 27017941637)) (node (lf 93751) (lf 17343110479918) (lf 93751) (lf 93751)) (node (lf 114375) (lf 16248993536104) (lf 114375) (lf 114375)) (node (lf 32943483573) (lf 17614231334948) (lf 32943483573) (lf 32943483573))) (node (node (lf 11416121877) (lf 24441796624) (lf 11416121877) (lf 11416121877)) (node (lf 8740697655) (lf 54041658) (lf 8740697655) (lf 8740697655)) (node (lf 124645) (lf 16373517940744) (lf 124645) (lf 124645)) (node (lf 34560400093) (lf 16790399774762) (lf 34560400093) (lf 34560400093))) (node (node (lf 15281266963606) (lf 21246262296) (lf 15281266963606) (lf 15281266963606)) (node (lf 52792967) (lf 29966233608) (lf 52792967) (lf 52792967)) (node (lf 33481411273) (lf 18806239244) (lf 33481411273) (lf 33481411273)) (node (lf 220075) (lf 16244131530808) (lf 220075) (lf 220075)))) (node (node (node (lf 99979) (lf 218447) (lf 99979) (lf 99979)) (node (lf 10633247847107598) (lf 17350626701340) (lf 10633247847107598) (lf 10633247847107598)) (node (lf 10892384785) (lf 28364535850) (lf 10892384785) (lf 10892384785)) (node (lf 12956660216680528) (lf 9018489146722324) (lf 12956660216680528) (lf 12956660216680528))) (node (node (lf 53302923) (lf 42759196) (lf 53302923) (lf 53302923)) (node (lf 16930540702870) (lf 17488603052078) (lf 16930540702870) (lf 16930540702870)) (node (lf 65385161) (lf 9638995040264) (lf 65385161) (lf 65385161)) (node (lf 66973415) (lf 8601226628356132) (lf 66973415) (lf 66973415))) (node (node (lf 14592728181394) (lf 26862443536) (lf 14592728181394) (lf 14592728181394)) (node (lf 8470158879) (lf 33336389696) (lf 8470158879) (lf 8470158879)) (node (lf 30724709) (lf 5780013988191244) (lf 30724709) (lf 30724709)) (node (lf 34560931567) (lf 9020278805920810) (lf 34560931567) (lf 34560931567))) (node (node (lf 20003) (lf 7472301445513240) (lf 20003) (lf 20003)) (node (lf 28104297097) (lf 15346491738124) (lf 28104297097) (lf 28104297097)) (node (lf 62772939) (lf 17611010111500) (lf 62772939) (lf 62772939)) (node (lf 217373) (lf 15969252575292) (lf 217373) (lf 217373)))) (node (node (node (lf 39129733) (lf 202089) (lf 39129733) (lf 39129733)) (node (lf 16654588003474) (lf 41448478) (lf 16654588003474) (lf 16654588003474)) (node (lf 32267147464) (lf 28366633010) (lf 32267147464) (lf 32267147464)) (node (lf 9023792654438608) (lf 13488899520532) (lf 9023792654438608) (lf 9023792654438608))) (node (node (lf 10611335695) (lf 13218609922102) (lf 10611335695) (lf 10611335695)) (node (lf 10985779033827352) (lf 33870116916) (lf 10985779033827352) (lf 10985779033827352)) (node (lf 128735) (lf 7328538151626760) (lf 128735) (lf 128735)) (node (lf 9024343486091480) (lf 13078997006374) (lf 9024343486091480) (lf 9024343486091480))) (node (node (lf 48049799) (lf 16518473613328) (lf 48049799) (lf 48049799)) (node (lf 8740698681) (lf 8458432923343948) (lf 8740698681) (lf 8740698681)) (node (lf 64342725) (lf 6274107029604364) (lf 64342725) (lf 64342725)) (node (lf 17347441217) (lf 14317562916914) (lf 17347441217) (lf 17347441217))) (node (node (lf 10351220965000198) (lf 8882974874460184) (lf 10351220965000198) (lf 10351220965000198)) (node (lf 105037) (lf 17622153363468) (lf 105037) (lf 105037)) (node (lf 32408718029) (lf 8319473550413836) (lf 32408718029) (lf 32408718029)) (node (lf 207143) (lf 16799526607932) (lf 207143) (lf 207143)))) (node (node (node (lf 43851399) (lf 205173) (lf 43851399) (lf 43851399)) (node (lf 15718443557) (lf 33864349726) (lf 15718443557) (lf 15718443557)) (node (lf 8599858840176788) (lf 31730751548) (lf 8599858840176788) (lf 8599858840176788)) (node (lf 6705727369733253172) (lf 8174478674646052) (lf 6705727369733253172) (lf 6705727369733253172))) (node (node (lf 4464137) (lf 65095288) (lf 4464137) (lf 4464137)) (node (lf 16793237045) (lf 8739904949361718) (lf 16793237045) (lf 16793237045)) (node (lf 66435797) (lf 7330049980126216) (lf 66435797) (lf 66435797)) (node (lf 129661) (lf 8601226896791590) (lf 129661) (lf 129661))) (node (node (lf 15482395) (lf 62971920) (lf 15482395) (lf 15482395)) (node (lf 5840189336398889988) (lf 33348972656) (lf 5840189336398889988) (lf 5840189336398889988)) (node (lf 119401) (lf 8385306809617420) (lf 119401) (lf 119401)) (node (lf 34560402113) (lf 9023440975616050) (lf 34560402113) (lf 34560402113))) (node (node (lf 31182112904) (lf 13218315528220) (lf 31182112904) (lf 31182112904)) (node (lf 31867640517) (lf 28358768660) (lf 31867640517) (lf 31867640517)) (node (lf 6597710796861000782) (lf 11701384664078) (lf 6597710796861000782) (lf 6597710796861000782)) (node (lf 198969) (lf 8319482677219408) (lf 198969) (lf 198969))))) (node (node (node (node (lf 4650039322884967428) (lf 204101) (lf 4650039322884967428) (lf 4650039322884967428)) (node (lf 20630354285580) (lf 53516316) (lf 20630354285580) (lf 20630354285580)) (node (lf 32132931215) (lf 29974097958) (lf 32132931215) (lf 32132931215)) (node (lf 15195757137) (lf 17611278546958) (lf 15195757137) (lf 15195757137))) (node (node (lf 71179) (lf 221567) (lf 71179) (lf 71179)) (node (lf 7664848407) (lf 53516334) (lf 7664848407) (lf 7664848407)) (node (lf 102039) (lf 16799283079276) (lf 102039) (lf 102039)) (node (lf 8742593090398388) (lf 15964957603876) (lf 8742593090398388) (lf 8742593090398388))) (node (node (lf 4974933052512019460) (lf 14352) (lf 4974933052512019460) (lf 4974933052512019460)) (node (lf 8740695599) (lf 66123834) (lf 8740695599) (lf 8740695599)) (node (lf 124647) (lf 8316586795498504) (lf 124647) (lf 124647)) (node (lf 17626208790748) (lf 14316489177130) (lf 17626208790748) (lf 17626208790748))) (node (node (lf 8141337) (lf 13214557428760) (lf 8141337) (lf 8141337)) (node (lf 102985) (lf 15349980363784) (lf 102985) (lf 102985)) (node (lf 65397481) (lf 15961736376332) (lf 65397481) (lf 65397481)) (node (lf 206089) (lf 16386939738168) (lf 206089) (lf 206089)))) (node (node (node (lf 68101) (lf 218453) (lf 68101) (lf 68101)) (node (lf 7933291059) (lf 14177439079454) (lf 7933291059) (lf 7933291059)) (node (lf 15187876425) (lf 14526160865322) (lf 15187876425) (lf 15187876425)) (node (lf 63299309) (lf 6907839122527252) (lf 63299309) (lf 63299309))) (node (node (lf 10342375949) (lf 33865660444) (lf 10342375949) (lf 10342375949)) (node (lf 16255315509) (lf 13218315531316) (lf 16255315509) (lf 16255315509)) (node (lf 63069) (lf 7327988395808776) (lf 63069) (lf 63069)) (node (lf 17345866345) (lf 11704606938150) (lf 17345866345) (lf 17345866345))) (node (node (lf 77335) (lf 33317477392) (lf 77335) (lf 77335)) (node (lf 5730834862954798110) (lf 8883529998987328) (lf 5730834862954798110) (lf 5730834862954798110)) (node (lf 28625477) (lf 9776971914252) (lf 28625477) (lf 28625477)) (node (lf 34291441343) (lf 8388197054193706) (lf 34291441343) (lf 34291441343))) (node (node (lf 85667) (lf 7261744967225368) (lf 85667) (lf 85667)) (node (lf 8177645701663940) (lf 28356669452) (lf 8177645701663940) (lf 8177645701663940)) (node (lf 8812479994762410) (lf 8316587332369420) (lf 8812479994762410) (lf 8812479994762410)) (node (lf 217375) (lf 17618526308412) (lf 217375) (lf 217375)))) (node (node (node (lf 43326085) (lf 200045) (lf 43326085) (lf 43326085)) (node (lf 7664330261) (lf 7261196016713758) (lf 7664330261) (lf 7664330261)) (node (lf 124627) (lf 28369779768) (lf 124627) (lf 124627)) (node (lf 65923827) (lf 16787446986772) (lf 65923827) (lf 65923827))) (node (node (lf 4866635141830415366) (lf 99898) (lf 4866635141830415366) (lf 4866635141830415366)) (node (lf 8471209515) (lf 47739958) (lf 8471209515) (lf 8471209515)) (node (lf 108187) (lf 11288263542792) (lf 108187) (lf 108187)) (node (lf 17625670865112) (lf 16240104994854) (lf 17625670865112) (lf 17625670865112))) (node (node (lf 14955029) (lf 52465680) (lf 14955029) (lf 14955029)) (node (lf 17331157561) (lf 32266313806) (lf 17331157561) (lf 17331157561)) (node (lf 29151847) (lf 8174063136557068) (lf 29151847) (lf 29151847)) (node (lf 17346912833) (lf 17616110383154) (lf 17346912833) (lf 17346912833))) (node (node (lf 60649127) (lf 14039999593500) (lf 60649127) (lf 60649127)) (node (lf 5984586550283113484) (lf 15347297571854) (lf 5984586550283113484) (lf 5984586550283113484)) (node (lf 17349582640356) (lf 8601223407130636) (lf 17349582640356) (lf 17349582640356)) (node (lf 216365) (lf 8317006360119358) (lf 216365) (lf 216365)))) (node (node (node (lf 6977933276680327) (lf 213369) (lf 6977933276680327) (lf 6977933276680327)) (node (lf 15719492117) (lf 24442858542) (lf 15719492117) (lf 15719492117)) (node (lf 42567) (lf 32807643196) (lf 42567) (lf 42567)) (node (lf 34021435093) (lf 12254093272100) (lf 34021435093) (lf 34021435093))) (node (node (lf 10876099081) (lf 66668158) (lf 10876099081) (lf 10876099081)) (node (lf 17070645) (lf 33870641206) (lf 17070645) (lf 17070645)) (node (lf 48671) (lf 9018899852973064) (lf 48671) (lf 48671)) (node (lf 16807942717) (lf 12254898578474) (lf 16807942717) (lf 16807942717))) (node (node (lf 7612941) (lf 17074673999888) (lf 7612941) (lf 7612941)) (node (lf 30791799493) (lf 34156379256) (lf 30791799493) (lf 30791799493)) (node (lf 12674634408839240) (lf 11701116228620) (lf 12674634408839240) (lf 12674634408839240)) (node (lf 17695063007424) (lf 27938289720) (lf 17695063007424) (lf 17695063007424))) (node (node (lf 44909706) (lf 13768341875740) (lf 44909706) (lf 44909706)) (node (lf 8318658068976836) (lf 17620544847892) (lf 8318658068976836) (lf 8318658068976836)) (node (lf 34288819947) (lf 8385581955961870) (lf 34288819947) (lf 34288819947)) (node (lf 208185) (lf 9023994757965904) (lf 208185) (lf 208185))))) (node (node (node (node (lf 83589) (lf 214345) (lf 83589) (lf 83589)) (node (lf 8468059663) (lf 17482429013020) (lf 8468059663) (lf 8468059663)) (node (lf 8389164252632262) (lf 15972892725286) (lf 8389164252632262) (lf 8389164252632262)) (node (lf 17343765097) (lf 8388193296097294) (lf 17343765097) (lf 17343765097))) (node (node (lf 37558923) (lf 26222821392) (lf 37558923) (lf 37558923)) (node (lf 5588619561984091174) (lf 17482429013038) (lf 5588619561984091174) (lf 5588619561984091174)) (node (lf 23374409) (lf 17624188387438) (lf 23374409) (lf 23374409)) (node (lf 31780407) (lf 17614231336996) (lf 31780407) (lf 31780407))) (node (node (lf 28628560531) (lf 34124347408) (lf 28628560531) (lf 28628560531)) (node (lf 17062723119) (lf 8739493974675520) (lf 17062723119) (lf 17062723119)) (node (lf 120515) (lf 8317823746088968) (lf 120515) (lf 120515)) (node (lf 130687) (lf 16790399776810) (lf 130687) (lf 130687))) (node (node (lf 17055257) (lf 12527361092632) (lf 17055257) (lf 17055257)) (node (lf 14116229701) (lf 14527762571272) (lf 14116229701) (lf 14116229701)) (node (lf 120427) (lf 17611010109452) (lf 120427) (lf 120427)) (node (lf 197903) (lf 13494536666172) (lf 197903) (lf 197903)))) (node (node (node (lf 18092549) (lf 212315) (lf 18092549) (lf 18092549)) (node (lf 5516420955310679586) (lf 17475986545694) (lf 5516420955310679586) (lf 5516420955310679586)) (node (lf 28105874121) (lf 15972893773866) (lf 28105874121) (lf 28105874121)) (node (lf 34557254377) (lf 8597238751192084) (lf 34557254377) (lf 34557254377))) (node (node (lf 37033092) (lf 25787400238) (lf 37033092) (lf 37033092)) (node (lf 8739121689) (lf 8738942608244788) (lf 8739121689) (lf 8739121689)) (node (lf 63003) (lf 8594625800443912) (lf 63003) (lf 63003)) (node (lf 6777925770117435480) (lf 8315216432485414) (lf 6777925770117435480) (lf 6777925770117435480))) (node (node (lf 40185491) (lf 24442858512) (lf 40185491) (lf 40185491)) (node (lf 34276212383) (lf 8458294947518536) (lf 34276212383) (lf 34276212383)) (node (lf 26511909) (lf 8594763776269324) (lf 26511909) (lf 26511909)) (node (lf 9024756338244798) (lf 9023165023965226) (lf 9024756338244798) (lf 9024756338244798))) (node (node (lf 10280715586651140) (lf 8880500973279256) (lf 10280715586651140) (lf 10280715586651140)) (node (lf 8177645701663880) (lf 15349981412364) (lf 8177645701663880) (lf 8177645701663880)) (node (lf 32825965) (lf 8316999649232908) (lf 32825965) (lf 32825965)) (node (lf 199973) (lf 17620136927292) (lf 199973) (lf 199973)))) (node (node (node (lf 51726981) (lf 205711) (lf 51726981) (lf 51726981)) (node (lf 15719492147) (lf 27421874206) (lf 15719492147) (lf 15719492147)) (node (lf 6128983214411523140) (lf 31730751544) (lf 6128983214411523140) (lf 6128983214411523140)) (node (lf 8813030826419378) (lf 5992772710976548) (lf 8813030826419378) (lf 8813030826419378))) (node (node (lf 14177456166022) (lf 51216448) (lf 14177456166022) (lf 14177456166022)) (node (lf 5660817894048289818) (lf 8738942876680246) (lf 5660817894048289818) (lf 5660817894048289818)) (node (lf 8811378329097370) (lf 11425702497288) (lf 8811378329097370) (lf 8811378329097370)) (node (lf 32831035) (lf 8316590822030374) (lf 32831035) (lf 32831035))) (node (node (lf 14863981684872) (lf 53516304) (lf 14863981684872) (lf 14863981684872)) (node (lf 67207870) (lf 8742244632813646) (lf 67207870) (lf 67207870)) (node (lf 64869095) (lf 5992769489751052) (lf 64869095) (lf 64869095)) (node (lf 34560932601) (lf 16379155085362) (lf 34560932601) (lf 34560932601))) (node (node (lf 61165221) (lf 15227932) (lf 61165221) (lf 61165221)) (node (lf 27567950477) (lf 15349981936654) (lf 27567950477) (lf 27567950477)) (node (lf 17349582637260) (lf 11289068849166) (lf 17349582637260) (lf 17349582637260)) (node (lf 211253) (lf 8319480261300286) (lf 211253) (lf 211253)))) (node (node (node (lf 9293624183622660) (lf 201607) (lf 9293624183622660) (lf 9293624183622660)) (node (lf 24340417173) (lf 25786610734) (lf 24340417173) (lf 24340417173)) (node (lf 111315) (lf 16247776925758) (lf 111315) (lf 111315)) (node (lf 34022484693) (lf 8597240898675748) (lf 34022484693) (lf 34022484693))) (node (node (lf 13380115) (lf 20413165584) (lf 13380115) (lf 13380115)) (node (lf 32801341) (lf 14594320924730) (lf 32801341) (lf 32801341)) (node (lf 52837) (lf 14311925772296) (lf 52837) (lf 52837)) (node (lf 6849983639568037948) (lf 9019454172193834) (lf 6849983639568037948) (lf 6849983639568037948))) (node (node (lf 5119330265992800268) (lf 12527360030744) (lf 5119330265992800268) (lf 5119330265992800268)) (node (lf 7473132551373956) (lf 14518635730952) (lf 7473132551373956) (lf 7473132551373956)) (node (lf 32407670473) (lf 7330050516997132) (lf 32407670473) (lf 32407670473)) (node (lf 199555) (lf 32779565112) (lf 199555) (lf 199555))) (node (node (lf 31451858058) (lf 17341768297500) (lf 31451858058) (lf 31451858058)) (node (lf 8318657665534092) (lf 29973573668) (lf 8318657665534092) (lf 8318657665534092)) (node (lf 34288819919) (lf 8386131711779854) (lf 34288819919) (lf 34288819919)) (lf 217403)))) (node (node (node (node (lf 83591) (lf 218445) (lf 83591) (lf 83591)) (node (lf 14914706983) (lf 65073180) (lf 14914706983) (lf 14914706983)) (node (lf 8389164117101710) (lf 17622160179238) (lf 8389164117101710) (lf 8389164117101710)) (node (lf 6633810031209926736) (lf 11289873106964) (lf 6633810031209926736) (lf 6633810031209926736))) (node (node (lf 40705675) (lf 26212317208) (lf 40705675) (lf 40705675)) (node (lf 13081309170838) (lf 66123822) (lf 13081309170838) (lf 13081309170838)) (node (lf 31765017) (lf 5216926054750216) (lf 31765017) (lf 31765017)) (node (lf 65400551) (lf 8317827504185380) (lf 65400551) (lf 65400551))) (node (node (lf 28635902613) (lf 17338547059728) (lf 28635902613) (lf 28635902613)) (node (lf 17062196791) (lf 28504533056) (lf 17062196791) (lf 17062196791)) (node (lf 100003) (lf 8319473013542920) (lf 100003) (lf 100003)) (node (lf 6886012574026480702) (lf 8175853869497386) (lf 6886012574026480702) (lf 6886012574026480702))) (node (node (lf 17054225) (lf 8738251655375896) (lf 17054225) (lf 17054225)) (node (lf 5912387943877871624) (lf 15972884860936) (lf 5912387943877871624) (lf 5912387943877871624)) (node (lf 65919723) (lf 15961736378380) (lf 65919723) (lf 65919723)) (node (lf 205077) (lf 16380765699132) (lf 205077) (lf 205077)))) (node (node (node (lf 9710085) (lf 200035) (lf 9710085) (lf 9710085)) (node (lf 12531150963858) (lf 8949358694788126) (lf 12531150963858) (lf 12531150963858)) (node (lf 28105611464) (lf 16385210637354) (lf 28105611464) (lf 28105611464)) (node (lf 34557252305) (lf 16237689073684) (lf 34557252305) (lf 34557252305))) (node (node (lf 27417449604) (lf 34142485550) (lf 27417449604) (lf 27417449604)) (node (lf 10981929802819608) (lf 28501387316) (lf 10981929802819608) (lf 10981929802819608)) (node (lf 113355) (lf 7328125834763272) (lf 113355) (lf 113355)) (node (lf 34559355625) (lf 12254362756134) (lf 34559355625) (lf 34559355625))) (node (node (lf 41758355) (lf 13769684058128) (lf 41758355) (lf 41758355)) (node (lf 34141732510) (lf 33338486856) (lf 34141732510) (lf 34141732510)) (node (lf 61196965) (lf 8313701114325004) (lf 61196965) (lf 61196965)) (node (lf 17347443321) (lf 9023577340828714) (lf 17347443321) (lf 17347443321))) (node (node (lf 15692243223684) (lf 32252157976) (lf 15692243223684) (lf 15692243223684)) (node (lf 61709003) (lf 16246153205772) (lf 61709003) (lf 61709003)) (node (lf 34020383467) (lf 8177086793555980) (lf 34020383467) (lf 34020383467)) (node (lf 197927) (lf 17623358165052) (lf 197927) (lf 197927)))) (node (node (node (lf 10231303) (lf 218023) (lf 10231303) (lf 10231303)) (node (lf 8202250789) (lf 8740314044999710) (lf 8202250789) (lf 8202250789)) (node (lf 32939281045) (lf 28371355708) (lf 32939281045) (lf 32939281045)) (node (lf 16808995381) (lf 11704337454116) (lf 16808995381) (lf 16808995381))) (node (node (lf 14177456166022) (lf 55658068) (lf 14177456166022) (lf 14177456166022)) (node (lf 8740173341) (lf 8880230121902134) (lf 8740173341) (lf 8740173341)) (node (lf 32815693) (lf 11700579357704) (lf 32815693) (lf 32815693)) (node (lf 66451179) (lf 8317827772620838) (lf 66451179) (lf 66451179))) (node (node (lf 29031213192) (lf 54041616) (lf 29031213192) (lf 29031213192)) (node (lf 104131) (lf 33878505556) (lf 104131) (lf 104131)) (node (lf 62770855) (lf 6907563170876428) (lf 62770855) (lf 62770855)) (node (lf 34560930497) (lf 9021516830253106) (lf 34560930497) (lf 34560930497))) (node (node (lf 84617) (lf 23580) (lf 84617) (lf 84617)) (node (lf 28105345677) (lf 16247764342798) (lf 28105345677) (lf 28105345677)) (node (lf 17075330639) (lf 11426507803662) (lf 17075330639) (lf 17075330639)) (node (lf 210231) (lf 8317831799152708) (lf 210231) (lf 210231)))) (node (node (node (lf 40178311) (lf 215421) (lf 40178311) (lf 40178311)) (node (lf 24340154516) (lf 33317483566) (lf 24340154516) (lf 24340154516)) (node (lf 111255) (lf 15972903735376) (lf 111255) (lf 111255)) (node (lf 33484548789) (lf 14315683868708) (lf 33484548789) (lf 33484548789))) (node (node (lf 7400970914441363) (lf 39858192) (lf 7400970914441363) (lf 7400970914441363)) (node (lf 16793233949) (lf 17480549957690) (lf 16793233949) (lf 16793233949)) (node (lf 58947) (lf 13487288907784) (lf 58947) (lf 58947)) (node (lf 34560407277) (lf 14316489175082) (lf 34560407277) (lf 34560407277))) (node (node (lf 21381328527) (lf 39860248) (lf 21381328527) (lf 21381328527)) (node (lf 101959) (lf 15346759126024) (lf 101959) (lf 101959)) (node (lf 61198025) (lf 9018900389843980) (lf 61198025) (lf 61198025)) (node (lf 205711) (lf 16243326221368) (lf 205711) (lf 205711))) (node (node (lf 16012813) (lf 33317483548) (lf 16012813) (lf 16012813)) (node (lf 6020685853485732934) (lf 16246159497252) (lf 6020685853485732934) (lf 6020685853485732934)) (node (lf 17487022118118) (lf 16374323245070) (lf 17487022118118) (lf 17487022118118)) (lf 205119))))) (node (node (node (node (node (lf 5637) (lf 198981) (lf 5637) (lf 5637)) (node (lf 28592653) (lf 50364444) (lf 28592653) (lf 28592653)) (node (lf 28105873039) (lf 14522670142502) (lf 28105873039) (lf 28105873039)) (node (lf 123505) (lf 16236883769358) (lf 123505) (lf 123505))) (node (node (lf 52761221) (lf 213375) (lf 52761221) (lf 52761221)) (node (lf 8470687283) (lf 17480549957678) (lf 8470687283) (lf 8470687283)) (node (lf 126687) (lf 16386432490600) (lf 126687) (lf 126687)) (node (lf 8883537143515348) (lf 13078728570916) (lf 8883537143515348) (lf 8883537143515348))) (node (node (lf 11422413333) (lf 15218704) (lf 11422413333) (lf 11422413333)) (node (lf 8740697647) (lf 55617594) (lf 8740697647) (lf 8740697647)) (node (lf 117443) (lf 16785836374024) (lf 117443) (lf 117443)) (node (lf 34021432029) (lf 17615036641322) (lf 34021432029) (lf 34021432029))) (node (node (lf 15281266963598) (lf 8455127409114136) (lf 15281266963598) (lf 15281266963598)) (node (lf 60661447) (lf 28355622920) (lf 60661447) (lf 60661447)) (node (lf 65393381) (lf 13075507343372) (lf 65393381) (lf 65393381)) (node (lf 198921) (lf 16245742149688) (lf 198921) (lf 198921)))) (node (node (node (lf 83603) (lf 211285) (lf 83603) (lf 83603)) (node (lf 123585) (lf 12528165346334) (lf 123585) (lf 123585)) (node (lf 15187877449) (lf 29975148586) (lf 15187877449) (lf 15187877449)) (node (lf 32409246441) (lf 11427313110036) (lf 32409246441) (lf 32409246441))) (node (node (lf 7118946179815563) (lf 26222821404) (lf 7118946179815563) (lf 7118946179815563)) (node (lf 8668436843023510) (lf 7190143030029364) (lf 8668436843023510) (lf 8668436843023510)) (node (lf 56988313) (lf 9638996088840) (lf 56988313) (lf 56988313)) (node (lf 66973367) (lf 9023439096567844) (lf 66973367) (lf 66973367))) (node (node (lf 7471476828873860) (lf 27400363024) (lf 7471476828873860) (lf 7471476828873860)) (node (lf 17062194735) (lf 33873262656) (lf 17062194735) (lf 17062194735)) (node (lf 27576901) (lf 5850382732893196) (lf 27576901) (lf 27576901)) (node (lf 34560931519) (lf 8598478654572586) (lf 34560931519) (lf 34560931519))) (node (node (lf 22051) (lf 25809682456) (lf 22051) (lf 22051)) (node (lf 31329718981) (lf 14522126453772) (lf 31329718981) (lf 31329718981)) (node (lf 62772907) (lf 6909212438330380) (lf 62772907) (lf 62772907)) (node (lf 218397) (lf 16244131530812) (lf 218397) (lf 218397)))) (node (node (node (lf 43324037) (lf 204137) (lf 43324037) (lf 43324037)) (node (lf 92725) (lf 16513910207518) (lf 92725) (lf 92725)) (node (lf 43603) (lf 16246163167282) (lf 43603) (lf 43603)) (node (lf 124531) (lf 15962810120212) (lf 124531) (lf 124531))) (node (node (lf 10615529999) (lf 47793718) (lf 10615529999) (lf 10615529999)) (node (lf 8471737907) (lf 34138553396) (lf 8471737907) (lf 8471737907)) (node (lf 114331) (lf 8313700577454088) (lf 114331) (lf 114331)) (node (lf 17625670871272) (lf 13491315439654) (lf 17625670871272) (lf 17625670871272))) (node (node (lf 6414433838244998) (lf 17068231524368) (lf 6414433838244998) (lf 6414433838244998)) (node (lf 17071677) (lf 28507678796) (lf 17071677) (lf 17071677)) (node (lf 64342693) (lf 11288799365132) (lf 64342693) (lf 64342693)) (node (lf 17347437121) (lf 15966836650034) (lf 17347437121) (lf 17347437121))) (node (node (lf 10351222038742022) (lf 21218475036) (lf 10351222038742022) (lf 10351222038742022)) (node (lf 14651005509) (lf 15346492262414) (lf 14651005509) (lf 14651005509)) (node (lf 34020383437) (lf 8600948529221644) (lf 34020383437) (lf 34020383437)) (node (lf 208167) (lf 17624163474492) (lf 208167) (lf 208167)))) (node (node (node (lf 52240007) (lf 207221) (lf 52240007) (lf 52240007)) (node (lf 15718443541) (lf 34132786206) (lf 15718443541) (lf 15718443541)) (node (lf 8600133718083732) (lf 31733897276) (lf 8600133718083732) (lf 8600133718083732)) (node (lf 34022484723) (lf 8315216164049956) (lf 34022484723) (lf 34022484723))) (node (node (lf 10876100105) (lf 65111672) (lf 10876100105) (lf 10876100105)) (node (lf 16021021) (lf 28501911606) (lf 16021021) (lf 16021021)) (node (lf 66435789) (lf 8174474916549640) (lf 66435789) (lf 66435789)) (node (lf 17346914925) (lf 9023439365003302) (lf 17346914925) (lf 17346914925))) (node (node (lf 41760403) (lf 65073168) (lf 41760403) (lf 41760403)) (node (lf 5840189336935760900) (lf 33885845616) (lf 5840189336935760900) (lf 5840189336935760900)) (node (lf 16270021193) (lf 8596413043723276) (lf 16270021193) (lf 16270021193)) (node (lf 34559353537) (lf 9023990731434034) (lf 34559353537) (lf 34559353537))) (node (node (lf 87595) (lf 47212572) (lf 87595) (lf 87595)) (node (lf 29715958413) (lf 15971277393940) (lf 29715958413) (lf 29715958413)) (node (lf 6597710796861000750) (lf 11701385712654) (lf 6597710796861000750) (lf 6597710796861000750)) (node (lf 201017) (lf 9023170124238928) (lf 201017) (lf 201017))))) (node (node (node (node (lf 69253) (lf 206149) (lf 69253) (lf 69253)) (node (lf 8468059687) (lf 17069842143260) (lf 8468059687) (lf 8468059687)) (node (lf 27836386959) (lf 28363487270) (lf 27836386959) (lf 27836386959)) (node (lf 17343766121) (lf 8598062579612686) (lf 17343766121) (lf 17343766121))) (node (node (lf 3938827) (lf 203137) (lf 3938827) (lf 3938827)) (node (lf 15986880039) (lf 54041646) (lf 15986880039) (lf 15986880039)) (node (lf 126615) (lf 16799286225004) (lf 126615) (lf 126615)) (node (lf 8883330578753716) (lf 16239836559396) (lf 8883330578753716) (lf 8883330578753716))) (node (node (lf 4974933053048890372) (lf 32241629200) (lf 4974933053048890372) (lf 4974933053048890372)) (node (lf 8740695583) (lf 66649146) (lf 8740695583) (lf 8740695583)) (node (lf 118467) (lf 7331836686534664) (lf 118467) (lf 118467)) (node (lf 17626208786652) (lf 15965762910250) (lf 17626208786652) (lf 17626208786652))) (node (node (lf 8141329) (lf 39869464) (lf 8141329) (lf 8141329)) (node (lf 14112034373) (lf 14526151952392) (lf 14112034373) (lf 14112034373)) (node (lf 63296201) (lf 16236615331852) (lf 63296201) (lf 63296201)) (node (lf 208137) (lf 16799258171448) (lf 208137) (lf 208137)))) (node (node (node (lf 3412485) (lf 221525) (lf 3412485) (lf 3412485)) (node (lf 15450533427) (lf 41442334) (lf 15450533427) (lf 15450533427)) (node (lf 10891858449) (lf 14527771484202) (lf 10891858449) (lf 10891858449)) (node (lf 63299305) (lf 12251945788436) (lf 63299305) (lf 63299305))) (node (node (lf 20193805) (lf 42810398) (lf 20193805) (lf 20193805)) (node (lf 8739122713) (lf 47215668) (lf 8739122713) (lf 8739122713)) (node (lf 47643) (lf 8172413332232200) (lf 47643) (lf 47643)) (node (lf 17345866297) (lf 6907841538446374) (lf 17345866297) (lf 17345866297))) (node (node (lf 8139287) (lf 33855396880) (lf 8139287) (lf 8139287)) (node (lf 5733016363415923758) (lf 8953898743689280) (lf 5733016363415923758) (lf 5733016363415923758)) (node (lf 28625445) (lf 6694807669316620) (lf 28625445) (lf 28625445)) (node (lf 34290392767) (lf 9021515756511274) (lf 34290392767) (lf 34290392767))) (node (node (lf 87715) (lf 26883428376) (lf 87715) (lf 87715)) (node (lf 7614145052117128) (lf 29967282188) (lf 7614145052117128) (lf 7614145052117128)) (node (lf 121453) (lf 8386956077071372) (lf 121453) (lf 121453)) (node (lf 218399) (lf 15970863194172) (lf 218399) (lf 218399)))) (node (node (node (lf 51714693) (lf 203117) (lf 51714693) (lf 51714693)) (node (lf 15718443571) (lf 25811255326) (lf 15718443571) (lf 15718443571)) (node (lf 108179) (lf 29980392504) (lf 108179) (lf 108179)) (node (lf 64349875) (lf 17612083853332) (lf 64349875) (lf 64349875))) (node (node (lf 27824823947) (lf 32263430202) (lf 27824823947) (lf 27824823947)) (node (lf 5658706694147429402) (lf 17479207777334) (lf 5658706694147429402) (lf 5658706694147429402)) (node (lf 128715) (lf 7329637663262728) (lf 128715) (lf 128715)) (node (lf 17625670340824) (lf 16377544472614) (lf 17625670340824) (lf 17625670340824))) (node (node (lf 7656974857) (lf 16519547359248) (lf 7656974857) (lf 7656974857)) (node (lf 33849913) (lf 33340059726) (lf 33849913) (lf 33849913)) (node (lf 27577895) (lf 8314800625960972) (lf 27577895) (lf 27577895)) (node (lf 17345864257) (lf 13080607619122) (lf 17345864257) (lf 17345864257))) (node (node (lf 31052353159) (lf 14177439071260) (lf 31052353159) (lf 31052353159)) (node (lf 31864494795) (lf 29967806478) (lf 31864494795) (lf 31864494795)) (node (lf 16524545476812) (lf 9023435875342348) (lf 16524545476812) (lf 16524545476812)) (node (lf 216367) (lf 8598481338927166) (lf 216367) (lf 216367)))) (node (node (node (lf 70153) (lf 214393) (lf 70153) (lf 70153)) (node (lf 15717386773) (lf 13218583964718) (lf 15717386773) (lf 15717386773)) (node (lf 60999) (lf 34415116348) (lf 60999) (lf 60999)) (node (lf 34021435061) (lf 12254094320676) (lf 34021435061) (lf 34021435061))) (node (node (lf 21242381) (lf 66684542) (lf 21242381) (lf 21242381)) (node (lf 8740170269) (lf 34139077686) (lf 8740170269) (lf 8740170269)) (node (lf 114383) (lf 12250336224264) (lf 114383) (lf 114383)) (node (lf 6849983639570143324) (lf 12254899627050) (lf 6849983639570143324) (lf 6849983639570143324))) (node (node (lf 16005653) (lf 17486992433168) (lf 16005653) (lf 16005653)) (node (lf 30791801541) (lf 34157427836) (lf 30791801541) (lf 30791801541)) (node (lf 12674635349150792) (lf 11701117277196) (lf 12674635349150792) (lf 12674635349150792)) (node (lf 17695061958848) (lf 31165806648) (lf 17695061958848) (lf 17695061958848))) (node (node (lf 61429410) (lf 14043220831260) (lf 61429410) (lf 61429410)) (node (lf 7754883078391948) (lf 14522669618212) (lf 7754883078391948) (lf 7754883078391948)) (node (lf 32409245391) (lf 9018900658279438) (lf 32409245391) (lf 32409245391)) (node (lf 210235) (lf 8601235755161704) (lf 210235) (lf 210235))))) (node (node (node (node (lf 99973) (lf 218441) (lf 99973) (lf 99973)) (node (lf 14914706987) (lf 55617564) (lf 14914706987) (lf 14914706987)) (node (lf 7825252091006094) (lf 16246160021542) (lf 7825252091006094) (lf 7825252091006094)) (node (lf 15195230801) (lf 9021511998414862) (lf 15195230801) (lf 15195230801))) (node (node (lf 40704651) (lf 83472) (lf 40704651) (lf 40704651)) (node (lf 5588619561984091158) (lf 55617582) (lf 5588619561984091158) (lf 5588619561984091158)) (node (lf 31765077) (lf 17624990548084) (lf 31765077) (lf 31765077)) (node (lf 33353271) (lf 8316590553594916) (lf 33353271) (lf 33353271))) (node (node (lf 28635900563) (lf 21218475024) (lf 28635900563) (lf 28635900563)) (node (lf 17062723103) (lf 27430787136) (lf 17062723103) (lf 17062723103)) (node (lf 120483) (lf 8388192490790920) (lf 120483) (lf 120483)) (node (lf 17347436095) (lf 17615036643370) (lf 17347436095) (lf 17347436095))) (node (node (lf 17055249) (lf 7049401782529048) (lf 17055249) (lf 17055249)) (node (lf 14112033289) (lf 14311929716744) (lf 14112033289) (lf 14112033289)) (node (lf 29153899) (lf 13075507345420) (lf 29153899) (lf 29153899)) (node (lf 206095) (lf 14319173532732) (lf 206095) (lf 206095)))) (node (node (node (lf 5511685) (lf 207763) (lf 5511685) (lf 5511685)) (node (lf 5516420680164066322) (lf 24200636446) (lf 5516420680164066322) (lf 5516420680164066322)) (node (lf 32401366733) (lf 16246161070122) (lf 32401366733) (lf 32401366733)) (node (lf 63298281) (lf 9019451219403796) (lf 63298281) (lf 63298281))) (node (node (lf 27417449604) (lf 83502) (lf 27417449604) (lf 27417449604)) (node (lf 16257413685) (lf 8879680097648692) (lf 16257413685) (lf 16257413685)) (node (lf 6237280849675981850) (lf 9016838268655624) (lf 6237280849675981850) (lf 6237280849675981850)) (node (lf 6777925770117427256) (lf 8385585177187366) (lf 6777925770117427256) (lf 6777925770117427256))) (node (node (lf 41759383) (lf 14043220831248) (lf 41759383) (lf 41759383)) (node (lf 34275683999) (lf 8458432386473032) (lf 34275683999) (lf 34275683999)) (node (lf 62247653) (lf 9016976244481036) (lf 62247653) (lf 62247653)) (node (lf 9024755801373886) (lf 8390121199556650) (lf 9024755801373886) (lf 9024755801373886))) (node (node (lf 47532677) (lf 27688737816) (lf 47532677) (lf 47532677)) (node (lf 8177645701662856) (lf 14526153000972) (lf 8177645701662856) (lf 8177645701662856)) (node (lf 29678157) (lf 8387368393934860) (lf 29678157) (lf 29678157)) (node (lf 204069) (lf 16248963387452) (lf 204069) (lf 204069)))) (node (node (node (lf 6907426824589445) (lf 209263) (lf 6907426824589445) (lf 6907426824589445)) (node (lf 7126927893) (lf 27690310686) (lf 7126927893) (lf 7126927893)) (node (lf 6128138514200037396) (lf 32804497464) (lf 6128138514200037396) (lf 6128138514200037396)) (node (lf 125557) (lf 11429459545124) (lf 125557) (lf 125557))) (node (node (lf 27686409350) (lf 52528712) (lf 27686409350) (lf 27686409350)) (node (lf 5660817756472759322) (lf 8879680366084150) (lf 5660817756472759322) (lf 5660817756472759322)) (node (lf 24422989) (lf 7329775102217224) (lf 24422989) (lf 24422989)) (node (lf 33355323) (lf 7331840713066534) (lf 33355323) (lf 33355323))) (node (node (lf 29031214228) (lf 16520084232208) (lf 29031214228) (lf 29031214228)) (node (lf 35395) (lf 8954175500646478) (lf 35395) (lf 35395)) (node (lf 61198023) (lf 11426238319628) (lf 61198023) (lf 61198023)) (node (lf 34560932593) (lf 16791473518642) (lf 34560932593) (lf 34560932593))) (node (node (lf 85641) (lf 25786604572) (lf 85641) (lf 85641)) (node (lf 31863445133) (lf 15352397864974) (lf 31863445133) (lf 31863445133)) (node (lf 122479) (lf 8314800894396430) (lf 122479) (lf 122479)) (node (lf 214325) (lf 8389849006002238) (lf 214325) (lf 214325)))) (node (node (node (lf 9293625257364484) (lf 211325) (lf 9293625257364484) (lf 9293625257364484)) (node (lf 32930883237) (lf 26862449710) (lf 32930883237) (lf 32930883237)) (node (lf 114393) (lf 16385215880254) (lf 114393) (lf 114393)) (node (lf 34022484661) (lf 9019453366887460) (lf 34022484661) (lf 34022484661))) (node (node (lf 40708755) (lf 13764315328528) (lf 40708755) (lf 40708755)) (node (lf 16794286621) (lf 50364474) (lf 16794286621) (lf 16794286621)) (node (lf 54885) (lf 16236078460936) (lf 54885) (lf 54885)) (node (lf 6849877879488034876) (lf 22832771114) (lf 6849877879488034876) (lf 6849877879488034876))) (node (node (lf 81439) (lf 20416313368) (lf 81439) (lf 81439)) (node (lf 8036082504795268) (lf 15343269451784) (lf 8036082504795268) (lf 8036082504795268)) (node (lf 63296231) (lf 8174475453420556) (lf 63296231) (lf 63296231)) (node (lf 199939) (lf 34393323576) (lf 199939) (lf 199939))) (node (node (lf 16012837) (lf 17479207775260) (lf 16012837) (lf 16012837)) (node (lf 8318658068973708) (lf 28362962980) (lf 8318658068973708) (lf 8318658068973708)) (node (lf 34288293583) (lf 19074674702) (lf 34288293583) (lf 34288293583)) (lf 219451)))) (node (node (node (node (lf 99975) (lf 210255) (lf 99975) (lf 99975)) (node (lf 14910508559) (lf 66123804) (lf 14910508559) (lf 14910508559)) (node (lf 107089) (lf 14523744937002) (lf 107089) (lf 107089)) (node (lf 12955629021876304) (lf 11289874155540) (lf 12955629021876304) (lf 12955629021876304))) (node (node (lf 44899979) (lf 13426107645976) (lf 44899979) (lf 44899979)) (node (lf 16930540709030) (lf 66649134) (lf 16930540709030) (lf 16930540709030)) (node (lf 56994505) (lf 5779876012365832) (lf 56994505) (lf 56994505)) (node (lf 65400503) (lf 9021514951204900) (lf 65400503) (lf 65400503))) (node (node (lf 28635900549) (lf 24441805840) (lf 28635900549) (lf 28635900549)) (node (lf 8471207455) (lf 8740318608402496) (lf 8471207455) (lf 8471207455)) (node (lf 8530729332999330) (lf 8390116636153864) (lf 8530729332999330) (lf 8530729332999330)) (node (lf 6886012573489609790) (lf 8316591358901290) (lf 6886012573489609790) (lf 6886012573489609790))) (node (node (lf 17052177) (lf 13764315345944) (lf 17052177) (lf 17052177)) (node (lf 28104298181) (lf 16246152157192) (lf 28104298181) (lf 28104298181)) (node (lf 62248651) (lf 16236615333900) (lf 62248651) (lf 62248651)) (node (lf 206101) (lf 16793084132412) (lf 206101) (lf 206101)))) (node (node (node (lf 18098693) (lf 209251) (lf 18098693) (lf 18098693)) (node (lf 16654588274338) (lf 13215362741278) (lf 16654588274338) (lf 16654588274338)) (node (lf 16520780028104) (lf 16795916888106) (lf 16520780028104) (lf 16520780028104)) (node (lf 67494633) (lf 16787446984724) (lf 67494633) (lf 67494633))) (node (node (lf 53549700) (lf 47269428) (lf 53549700) (lf 53549700)) (node (lf 10985779033828404) (lf 8458842018981940) (lf 10985779033828404) (lf 10985779033828404)) (node (lf 128733) (lf 8313288260590600) (lf 128733) (lf 128733)) (node (lf 34559355609) (lf 8315766188303398) (lf 34559355609) (lf 34559355609))) (node (node (lf 48049811) (lf 14044563013648) (lf 48049811) (lf 48049811)) (node (lf 17480567057566) (lf 33875359816) (lf 17480567057566) (lf 17480567057566)) (node (lf 64346853) (lf 8595176093132812) (lf 64346853) (lf 64346853)) (node (lf 17347443313) (lf 9023989657692202) (lf 17347443313) (lf 17347443313))) (node (node (lf 85543) (lf 33325903896) (lf 85543) (lf 85543)) (node (lf 53843595) (lf 16247763818508) (lf 53843595) (lf 53843595)) (node (lf 32408721101) (lf 8317824282959884) (lf 32408721101) (lf 32408721101)) (node (lf 200999) (lf 16386939738172) (lf 200999) (lf 200999)))) (node (node (node (lf 37556871) (lf 219505) (lf 37556871) (lf 37556871)) (node (lf 8202250773) (lf 8881051534403614) (lf 8202250773) (lf 8202250773)) (node (lf 8600134121530564) (lf 28374507580) (lf 8600134121530564) (lf 8600134121530564)) (node (lf 16271059509) (lf 11704338502692) (lf 16271059509) (lf 16271059509))) (node (node (lf 2285640201) (lf 55674452) (lf 2285640201) (lf 2285640201)) (node (lf 16794286651) (lf 27428165686) (lf 16794286651) (lf 16794286651)) (node (lf 24418845) (lf 11700580406280) (lf 24418845) (lf 24418845)) (node (lf 66975475) (lf 8599302751428646) (lf 66975475) (lf 66975475))) (node (node (lf 79387) (lf 16520352668688) (lf 79387) (lf 79387)) (node (lf 100933) (lf 34146942036) (lf 100933) (lf 100933)) (node (lf 64868007) (lf 7329775639088140) (lf 64868007) (lf 64868007)) (node (lf 34560926401) (lf 8600953629495346) (lf 34560926401) (lf 34560926401))) (node (node (lf 119461) (lf 32241638428) (lf 119461) (lf 119461)) (node (lf 31867642573) (lf 16385203297294) (lf 31867642573) (lf 31867642573)) (node (lf 17075330607) (lf 7329775907523598) (lf 17075330607) (lf 17075330607)) (node (lf 213303) (lf 9021519246172228) (lf 213303) (lf 213303)))) (node (node (node (lf 27017941639) (lf 219517) (lf 27017941639) (lf 27017941639)) (node (lf 32796664996) (lf 34124362798) (lf 32796664996) (lf 32796664996)) (node (lf 108231) (lf 16385220598864) (lf 108231) (lf 108231)) (node (lf 34021427925) (lf 16239836557348) (lf 34021427925) (lf 34021427925))) (node (node (lf 76309) (lf 16513104883728) (lf 76309) (lf 76309)) (node (lf 32799261) (lf 52465722) (lf 32799261) (lf 32799261)) (node (lf 6381115388755739682) (lf 14311925774344) (lf 6381115388755739682) (lf 6381115388755739682)) (node (lf 34023009005) (lf 15965762908202) (lf 34023009005) (lf 34023009005))) (node (node (lf 25677346447) (lf 17337741752344) (lf 25677346447) (lf 25677346447)) (node (lf 20746823) (lf 14522662278152) (lf 20746823) (lf 20746823)) (node (lf 33483510501) (lf 12250873095180) (lf 33483510501) (lf 33483510501)) (node (lf 207763) (lf 16380765699128) (lf 207763) (lf 207763))) (node (node (lf 28604971) (lf 33855403036) (lf 28604971) (lf 28604971)) (node (lf 6020121941324106766) (lf 16247770109988) (lf 6020121941324106766) (lf 6020121941324106766)) (node (lf 16524813913294) (lf 13075775780878) (lf 16524813913294) (lf 16524813913294)) (lf 209815))))) (node (node (node (node (node (lf 5639) (lf 200005) (lf 5639) (lf 5639)) (node (lf 28604941) (lf 17343110479900) (lf 28604941) (lf 28604941)) (node (lf 32132931271) (lf 15347303863334) (lf 32132931271) (lf 32132931271)) (node (lf 15195757161) (lf 16374323247118) (lf 15195757161) (lf 15195757161))) (node (node (lf 52769417) (lf 215423) (lf 52769417) (lf 52769417)) (node (lf 7664854567) (lf 14183076237358) (lf 7664854567) (lf 7664854567)) (node (lf 114327) (lf 16798746208360) (lf 114327) (lf 114327)) (node (lf 8883537143515316) (lf 13491047004196) (lf 8883537143515316) (lf 8883537143515316))) (node (node (lf 11422415381) (lf 26862434320) (lf 11422415381) (lf 11422415381)) (node (lf 8740697631) (lf 62971962) (lf 8740697631) (lf 8740697631)) (node (lf 117411) (lf 17610473240584) (lf 117411) (lf 117411)) (node (lf 9024618900871388) (lf 13079533877290) (lf 9024618900871388) (lf 9024618900871388))) (node (node (lf 15281266961550) (lf 8736602387921944) (lf 15281266961550) (lf 15281266961550)) (node (lf 54365831) (lf 29966235656) (lf 54365831) (lf 54365831)) (node (lf 61197001) (lf 13487825776652) (lf 61197001) (lf 61197001)) (node (lf 200969) (lf 17620136927288) (lf 200969) (lf 200969)))) (node (node (node (lf 99987) (lf 212309) (lf 99987) (lf 99987)) (node (lf 123072) (lf 21221628958) (lf 123072) (lf 123072)) (node (lf 10892382737) (lf 14525355555882) (lf 10892382737) (lf 10892382737)) (node (lf 34557255405) (lf 11702189970452) (lf 34557255405) (lf 34557255405))) (node (node (lf 72205) (lf 83484) (lf 72205) (lf 72205)) (node (lf 8739122741) (lf 24474840116) (lf 8739122741) (lf 8739122741)) (node (lf 65385113) (lf 6694669693491208) (lf 65385113) (lf 65385113)) (node (lf 64868023) (lf 9023988852385828) (lf 64868023) (lf 64868023))) (node (node (lf 14592727393412) (lf 23568) (lf 14592727393412) (lf 14592727393412)) (node (lf 17062194719) (lf 34141699136) (lf 17062194719) (lf 17062194719)) (node (lf 27576869) (lf 5991120222297100) (lf 27576869) (lf 27576869)) (node (lf 34560925375) (lf 9020691122784298) (lf 34560925375) (lf 34560925375))) (node (node (lf 26147) (lf 8457463871340568) (lf 26147) (lf 26147)) (node (lf 31325522569) (lf 14522663326732) (lf 31325522569) (lf 31325522569)) (node (lf 65918635) (lf 7331424906542092) (lf 65918635) (lf 65918635)) (node (lf 220445) (lf 16381571008572) (lf 220445) (lf 220445)))) (node (node (node (lf 51712645) (lf 207209) (lf 51712645) (lf 51712645)) (node (lf 8202250803) (lf 17063668118558) (lf 8202250803) (lf 8202250803)) (node (lf 109267) (lf 55343160) (lf 109267) (lf 109267)) (node (lf 32303731) (lf 16237689075732) (lf 32303731) (lf 32303731))) (node (node (lf 10615537167) (lf 51211318) (lf 10615537167) (lf 10615537167)) (node (lf 8471737899) (lf 8742241143152692) (lf 8471737899) (lf 8471737899)) (node (lf 108235) (lf 5992631513925640) (lf 108235) (lf 108235)) (node (lf 17625670871256) (lf 14315952306214) (lf 17625670871256) (lf 17625670871256))) (node (node (lf 78361) (lf 14045636759568) (lf 78361) (lf 78361)) (node (lf 17071673) (lf 32265789516) (lf 17071673) (lf 17071673)) (node (lf 60132005) (lf 11288800413708) (lf 60132005) (lf 60132005)) (node (lf 17346916977) (lf 16379155083314) (lf 17346916977) (lf 17346916977))) (node (node (lf 5299825684776764422) (lf 21221620764) (lf 5299825684776764422) (lf 5299825684776764422)) (node (lf 10891856397) (lf 15346760698894) (lf 10891856397) (lf 10891856397)) (node (lf 34019330765) (lf 9023160997433356) (lf 34019330765) (lf 34019330765)) (node (lf 197931) (lf 17624968783932) (lf 197931) (lf 197931)))) (node (node (node (lf 43855495) (lf 203659) (lf 43855495) (lf 43855495)) (node (lf 8201194005) (lf 8883525435584542) (lf 8201194005) (lf 8201194005)) (node (lf 61017) (lf 32002333756) (lf 61017) (lf 61017)) (node (lf 33484564181) (lf 8385584908751908) (lf 33484564181) (lf 33484564181))) (node (node (lf 21242383) (lf 66143868) (lf 21242383) (lf 21242383)) (node (lf 32799291) (lf 32260022326) (lf 32799291) (lf 32799291)) (node (lf 48719) (lf 8315212405953544) (lf 48719) (lf 48719)) (node (lf 17346914877) (lf 8601364335746086) (lf 17346914877) (lf 17346914877))) (node (node (lf 41760395) (lf 66123792) (lf 41760395) (lf 41760395)) (node (lf 28642218693) (lf 34154282096) (lf 28642218693) (lf 28642218693)) (node (lf 12674635349150820) (lf 9018625511934988) (lf 12674635349150820) (lf 12674635349150820)) (node (lf 17695063011568) (lf 25517652024) (lf 17695063011568) (lf 17695063011568))) (node (node (lf 15490603) (lf 24442858524) (lf 15490603) (lf 15490603)) (node (lf 31863442061) (lf 16246155302932) (lf 31863442061) (lf 31863442061)) (node (lf 6597218146260130862) (lf 8174475721856014) (lf 6597218146260130862) (lf 6597218146260130862)) (node (lf 205113) (lf 9023445002147920) (lf 205113) (lf 205113))))) (node (node (node (node (lf 71301) (lf 209221) (lf 71301) (lf 71301)) (node (lf 6319525391) (lf 17482160576540) (lf 6319525391) (lf 6319525391)) (node (lf 32132404879) (lf 29974100006) (lf 32132404879) (lf 32132404879)) (node (lf 15195755089) (lf 7331837491841038) (lf 15195755089) (lf 15195755089))) (node (node (lf 11278859) (lf 205185) (lf 11278859) (lf 11278859)) (node (lf 8470160935) (lf 16520352668718) (lf 8470160935) (lf 8470160935)) (node (lf 8670640303869078) (lf 17623916806252) (lf 8670640303869078) (lf 8670640303869078)) (node (lf 8883537139837108) (lf 16377276037156) (lf 8883537139837108) (lf 8883537139837108))) (node (node (lf 4974933053049678340) (lf 33317468176) (lf 4974933053049678340) (lf 4974933053049678340)) (node (lf 17062723127) (lf 17350626701370) (lf 17062723127) (lf 17062723127)) (node (lf 118435) (lf 8387367857063944) (lf 118435) (lf 118435)) (node (lf 17419646130396) (lf 16240641865770) (lf 17419646130396) (lf 17419646130396))) (node (node (lf 17055261) (lf 24199063576) (lf 17055261) (lf 17055261)) (node (lf 14114132549) (lf 15350785673224) (lf 14114132549) (lf 14114132549)) (node (lf 65393353) (lf 16374054809612) (lf 65393353) (lf 65393353)) (node (lf 199949) (lf 17623895038008) (lf 199949) (lf 199949)))) (node (node (node (lf 5509637) (lf 214359) (lf 5509637) (lf 5509637)) (node (lf 15450531347) (lf 16513910201374) (lf 15450531347) (lf 15450531347)) (node (lf 15187876369) (lf 15352405205034) (lf 15187876369) (lf 15187876369)) (node (lf 67494639) (lf 12251946837012) (lf 67494639) (lf 67494639))) (node (node (lf 20199949) (lf 51199006) (lf 20199949) (lf 20199949)) (node (lf 16257413687) (lf 7472305203609652) (lf 16257413687) (lf 16257413687)) (node (lf 63051) (lf 8313150821636104) (lf 63051) (lf 63051)) (node (lf 16271069753) (lf 7330054006658086) (lf 16271069753) (lf 16271069753))) (node (node (lf 14430743) (lf 34124356624) (lf 14430743) (lf 14430743)) (node (lf 25954184863) (lf 7262026287585352) (lf 25954184863) (lf 25954184863)) (node (lf 30722629) (lf 8313288797461516) (lf 30722629) (lf 30722629)) (node (lf 9024756340350174) (lf 8319477576945706) (lf 9024756340350174) (lf 9024756340350174))) (node (node (lf 91811) (lf 8458013627158552) (lf 91811) (lf 91811)) (node (lf 8177095005538440) (lf 28356671500) (lf 8177095005538440) (lf 8177095005538440)) (node (lf 29678181) (lf 8598062311177228) (lf 29678181) (lf 29678181)) (node (lf 205089) (lf 16245742149692) (lf 205089) (lf 205089)))) (node (node (node (lf 43330181) (lf 197999) (lf 43330181) (lf 43330181)) (node (lf 8201201189) (lf 8950045889560606) (lf 8201201189) (lf 8201201189)) (node (lf 109141) (lf 29985120312) (lf 109141) (lf 109141)) (node (lf 64874163) (lf 9023162071175188) (lf 64874163) (lf 64874163))) (node (node (lf 27824823943) (lf 14182002492992) (lf 27824823943) (lf 27824823943)) (node (lf 5660817894048293930) (lf 7261199237939254) (lf 5660817894048293930) (lf 5660817894048293930)) (node (lf 104091) (lf 8314800089090056) (lf 104091) (lf 104091)) (node (lf 128635) (lf 16789862905894) (lf 128635) (lf 128635))) (node (node (lf 14955017) (lf 17069305270288) (lf 14955017) (lf 14955017)) (node (lf 11267803901884472) (lf 33876932686) (lf 11267803901884472) (lf 11267803901884472)) (node (lf 29150759) (lf 8385169370662924) (lf 29150759) (lf 29150759)) (node (lf 6922076486969122880) (lf 14317562918962) (lf 6922076486969122880) (lf 6922076486969122880))) (node (node (lf 15829951136902) (lf 41434140) (lf 15829951136902) (lf 15829951136902)) (node (lf 28105348749) (lf 28357195790) (lf 28105348749) (lf 28105348749)) (node (lf 17349582640332) (lf 9023985631160332) (lf 17349582640332) (lf 17349582640332)) (node (lf 197939) (lf 8317830993846334) (lf 197939) (lf 197939)))) (node (node (node (lf 9804456457) (lf 215971) (lf 9804456457) (lf 9804456457)) (node (lf 5552520258781471764) (lf 47737902) (lf 5552520258781471764) (lf 5552520258781471764)) (node (lf 60951) (lf 34418262076) (lf 60951) (lf 60951)) (node (lf 32947153589) (lf 7330603494040612) (lf 32947153589) (lf 32947153589))) (node (node (lf 21242377) (lf 17349571573872) (lf 21242377) (lf 21242377)) (node (lf 16794286645) (lf 8883528656810038) (lf 16794286645) (lf 16794286645)) (node (lf 130783) (lf 7330599735944200) (lf 130783) (lf 130783)) (node (lf 6849983639570143292) (lf 6697285597029418) (lf 6849983639570143292) (lf 6849983639570143292))) (node (node (lf 16005645) (lf 20413167640) (lf 16005645) (lf 16005645)) (node (lf 28642216581) (lf 8883536441438320) (lf 28642216581) (lf 28642216581)) (node (lf 12674635349149768) (lf 6696731814679564) (lf 12674635349149768) (lf 12674635349149768)) (node (lf 17694793523392) (lf 31703726136) (lf 17694793523392) (lf 17694793523392))) (node (node (lf 31451858058) (lf 47737884) (lf 31451858058) (lf 31451858058)) (node (lf 8317833031813260) (lf 15347303339044) (lf 8317833031813260) (lf 8317833031813260)) (node (lf 34288819943) (lf 12251141530638) (lf 34288819943) (lf 34288819943)) (node (lf 212283) (lf 9023448223373416) (lf 212283) (lf 212283))))) (node (node (node (node (lf 71303) (lf 212301) (lf 71303) (lf 71303)) (node (lf 14910510607) (lf 17345794844700) (lf 14910510607) (lf 14910510607)) (node (lf 8389164252632206) (lf 16247770634278) (lf 8389164252632206) (lf 8389164252632206)) (node (lf 17343765073) (lf 9023573582732302) (lf 17343765073) (lf 17343765073))) (node (node (lf 44898955) (lf 34320) (lf 44898955) (lf 44898955)) (node (lf 5588619561848556566) (lf 62971950) (lf 5588619561848556566) (lf 5588619561848556566)) (node (lf 23374361) (lf 17624993693812) (lf 23374361) (lf 23374361)) (node (lf 65400563) (lf 8386959298296868) (lf 65400563) (lf 65400563))) (node (node (lf 24333593221) (lf 14039999593488) (lf 24333593221) (lf 24333593221)) (node (lf 8471211567) (lf 27699223616) (lf 8471211567) (lf 8471211567)) (node (lf 124611) (lf 8599298724896776) (lf 124611) (lf 124611)) (node (lf 6886012574028586078) (lf 6909216464862250) (lf 6886012574028586078) (lf 6886012574028586078))) (node (node (lf 7614993) (lf 7190139271932952) (lf 7614993) (lf 7614993)) (node (lf 14114132489) (lf 15352396292104) (lf 14114132489) (lf 14114132489)) (node (lf 29152811) (lf 13487825778700) (lf 29152811) (lf 29152811)) (node (lf 198933) (lf 15968447265852) (lf 198933) (lf 198933)))) (node (node (node (lf 9705989) (lf 220075) (lf 9705989) (lf 9705989)) (node (lf 24609384083) (lf 12528166399006) (lf 24609384083) (lf 24609384083)) (node (lf 32401366729) (lf 16247771682858) (lf 32401366729) (lf 32401366729)) (node (lf 67494637) (lf 19879981076) (lf 67494637) (lf 67494637))) (node (node (lf 27417449604) (lf 99886) (lf 27417449604) (lf 27417449604)) (node (lf 16255314457) (lf 26890768436) (lf 16255314457) (lf 16255314457)) (node (lf 114397) (lf 5991119685426184) (lf 114397) (lf 114397)) (node (lf 6777925770114281528) (lf 8596691411293222) (lf 6777925770114281528) (lf 6777925770114281528))) (node (node (lf 40185479) (lf 47737872) (lf 40185479) (lf 40185479)) (node (lf 25819966622) (lf 28506630216) (lf 25819966622) (lf 25819966622)) (node (lf 64344805) (lf 10189288777740) (lf 64344805) (lf 64344805)) (node (lf 8989227831901374) (lf 8601227433662506) (lf 8989227831901374) (lf 8989227831901374))) (node (node (lf 60123813) (lf 8458425944022040) (lf 60123813) (lf 60123813)) (node (lf 20748875) (lf 15352397340684) (lf 20748875) (lf 20748875)) (node (lf 32823885) (lf 8598474628040716) (lf 32823885) (lf 32823885)) (node (lf 207141) (lf 16386402865212) (lf 207141) (lf 207141)))) (node (node (node (lf 3936775) (lf 211313) (lf 3936775) (lf 3936775)) (node (lf 15717393957) (lf 8880639217540126) (lf 15717393957) (lf 15717393957)) (node (lf 6128983214411523092) (lf 34415116344) (lf 6128983214411523092) (lf 6128983214411523092)) (node (lf 15733664309) (lf 11429460593700) (lf 15733664309) (lf 15733664309))) (node (node (lf 27690344074) (lf 53577292) (lf 27690344074) (lf 27690344074)) (node (lf 8740173365) (lf 7191380249055286) (lf 8740173365) (lf 8740173365)) (node (lf 32815701) (lf 8314937528044552) (lf 32815701) (lf 32815701)) (node (lf 66976507) (lf 8317003138893862) (lf 66976507) (lf 66976507))) (node (node (lf 14863981684872) (lf 17069842143248) (lf 14863981684872) (lf 14863981684872)) (node (lf 101059) (lf 32267886676) (lf 101059) (lf 101059)) (node (lf 64872167) (lf 11426239368204) (lf 64872167) (lf 64872167)) (node (lf 34560932545) (lf 17616110385202) (lf 34560932545) (lf 34560932545))) (node (node (lf 119463) (lf 27400363036) (lf 119463) (lf 119463)) (node (lf 29717011141) (lf 15972886433806) (lf 29717011141) (lf 29717011141)) (node (lf 15195756111) (lf 8385169639098382) (lf 15195756111) (lf 15195756111)) (node (lf 219445) (lf 8601230118017086) (lf 219445) (lf 219445)))) (node (node (node (lf 9293625259201030) (lf 212349) (lf 9293625259201030) (lf 9293625259201030)) (node (lf 32930883221) (lf 27669328942) (lf 32930883221) (lf 32930883221)) (node (lf 111303) (lf 16246167885892) (lf 111303) (lf 111303)) (node (lf 33484557013) (lf 22027464740) (lf 33484557013) (lf 33484557013))) (node (node (lf 47000211) (lf 14039194284048) (lf 47000211) (lf 47000211)) (node (lf 16017949) (lf 17068231524410) (lf 16017949) (lf 16017949)) (node (lf 58983) (lf 16785836371976) (lf 58983) (lf 58983)) (node (lf 6849983638762731580) (lf 13079533875242) (lf 6849983638762731580) (lf 6849983638762731580))) (node (node (lf 16530959) (lf 13214557419544) (lf 16530959) (lf 16530959)) (node (lf 8036632260609156) (lf 15343537888264) (lf 8036632260609156) (lf 8036632260609156)) (node (lf 33481412297) (lf 8315212942824460) (lf 33481412297) (lf 33481412297)) (node (lf 201607) (lf 14319173532728) (lf 201607) (lf 201607))) (node (node (lf 11291149) (lf 25786610716) (lf 11291149) (lf 11291149)) (node (lf 106063) (lf 29973575716) (lf 106063) (lf 106063)) (node (lf 34288291535) (lf 14312731078670) (lf 34288291535) (lf 34288291535)) (lf 220475)))) (node (node (node (node (lf 75403) (lf 215375) (lf 75403) (lf 75403)) (node (lf 14914706959) (lf 66649116) (lf 14914706959) (lf 14914706959)) (node (lf 10892384841) (lf 28364533802) (lf 10892384841) (lf 10892384841)) (node (lf 12956660217206864) (lf 7329639273875476) (lf 12956660217206864) (lf 12956660217206864))) (node (node (lf 53288587) (lf 42807320) (lf 53288587) (lf 53288587)) (node (lf 16930540709014) (lf 17349552955438) (lf 16930540709014) (lf 16930540709014)) (node (lf 65385173) (lf 5850244757067784) (lf 65385173) (lf 65385173)) (node (lf 66973427) (lf 8319476771639332) (lf 66973427) (lf 66973427))) (node (node (lf 12389946041476) (lf 15227920) (lf 12389946041476) (lf 12389946041476)) (node (lf 17062196783) (lf 8881056097806400) (lf 17062196783) (lf 17062196783)) (node (lf 117349) (lf 8601222870259720) (lf 117349) (lf 117349)) (node (lf 6885977045520137278) (lf 8386960103603242) (lf 6885977045520137278) (lf 6885977045520137278))) (node (node (lf 10137501241978896) (lf 39875608) (lf 10137501241978896) (lf 10137501241978896)) (node (lf 31325523653) (lf 14519710525452) (lf 31325523653) (lf 31325523653)) (node (lf 62248619) (lf 16374054811660) (lf 62248619) (lf 62248619)) (node (lf 212253) (lf 17617720998972) (lf 212253) (lf 212253)))) (node (node (node (lf 18106885) (lf 199017) (lf 18106885) (lf 18106885)) (node (lf 8527149196461202) (lf 14177439085598) (lf 8527149196461202) (lf 8527149196461202)) (node (lf 32267148492) (lf 17620550615082) (lf 32267148492) (lf 32267148492)) (node (lf 63296209) (lf 17612083851284) (lf 63296209) (lf 63296209))) (node (node (lf 73231) (lf 51210292) (lf 73231) (lf 73231)) (node (lf 10985778093516824) (lf 32259498036) (lf 10985778093516824) (lf 10985778093516824)) (node (lf 113307) (lf 5991532002289672) (lf 113307) (lf 113307)) (node (lf 33484559065) (lf 22295900198) (lf 33484559065) (lf 33484559065))) (node (node (lf 41758343) (lf 14182002491408) (lf 41758343) (lf 41758343)) (node (lf 34141465758) (lf 34143796296) (lf 34141465758) (lf 34141465758)) (node (lf 62245573) (lf 9017388561344524) (lf 62245573) (lf 62245573)) (node (lf 17347443265) (lf 23906512946) (lf 17347443265) (lf 17347443265))) (node (node (lf 10347922430116870) (lf 33862776856) (lf 10347922430116870) (lf 10347922430116870)) (node (lf 61710027) (lf 16795909023756) (lf 61710027) (lf 61710027)) (node (lf 34019333837) (lf 8388193027661836) (lf 34019333837) (lf 34019333837)) (node (lf 202023) (lf 16799258171452) (lf 202023) (lf 202023)))) (node (node (node (lf 52236935) (lf 199029) (lf 52236935) (lf 52236935)) (node (lf 15719494197) (lf 32253730846) (lf 15719494197) (lf 15719494197)) (node (lf 7755433910044820) (lf 29985120316) (lf 7755433910044820) (lf 7755433910044820)) (node (lf 16807930421) (lf 6696735035905060) (lf 16807930421) (lf 16807930421))) (node (node (lf 4464141) (lf 62998128) (lf 4464141) (lf 4464141)) (node (lf 16021045) (lf 8880504999811126) (lf 16021045) (lf 16021045)) (node (lf 32815645) (lf 6696731277808648) (lf 32815645) (lf 32815645)) (node (lf 66975467) (lf 9021515219640358) (lf 66975467) (lf 66975467))) (node (node (lf 8141339) (lf 17344989535248) (lf 8141339) (lf 8141339)) (node (lf 11428729413) (lf 8742245438120020) (lf 11428729413) (lf 11428729413)) (node (lf 60657319) (lf 8174200575511564) (lf 60657319) (lf 60657319)) (node (lf 34560406257) (lf 9023166097707058) (lf 34560406257) (lf 34560406257))) (node (node (lf 61164169) (lf 34124356636) (lf 61164169) (lf 61164169)) (node (lf 29717011085) (lf 17622153887758) (lf 29717011085) (lf 29717011085)) (node (lf 15195741743) (lf 8314938333350926) (lf 15195741743) (lf 15195741743)) (node (lf 214327) (lf 8601230923323460) (lf 214327) (lf 214327)))) (node (node (node (lf 52761223) (lf 221565) (lf 52761223) (lf 52761223)) (node (lf 32796664980) (lf 14182002491438) (lf 32796664980) (lf 32796664980)) (node (lf 126675) (lf 17622171189328) (lf 126675) (lf 126675)) (node (lf 34021427893) (lf 16377276035108) (lf 34021427893) (lf 34021427893))) (node (node (lf 11422411283) (lf 21214279696) (lf 11422411283) (lf 11422411283)) (node (lf 5696917197384345628) (lf 17069305270330) (lf 5696917197384345628) (lf 5696917197384345628)) (node (lf 118501) (lf 15961199507464) (lf 118501) (lf 118501)) (node (lf 34560404205) (lf 16240641863722) (lf 34560404205) (lf 34560404205))) (node (node (lf 25677344399) (lf 17475181230104) (lf 25677344399) (lf 25677344399)) (node (lf 54366919) (lf 15347295998984) (lf 54366919) (lf 54366919)) (node (lf 32407669449) (lf 6697281570497548) (lf 32407669449) (lf 32407669449)) (node (lf 209815) (lf 16793084132408) (lf 209815) (lf 209815))) (node (node (lf 28595725) (lf 34124362780) (lf 28595725) (lf 28595725)) (node (lf 6020685853485732878) (lf 16385209064484) (lf 6020685853485732878) (lf 6020685853485732878)) (node (lf 17487022118094) (lf 13488094214158) (lf 17487022118094) (lf 17487022118094)) (lf 211265))))) (node (node (node (node (node (lf 9735) (lf 202053) (lf 9735) (lf 9735)) (node (lf 20623907112972) (lf 52465692) (lf 20623907112972) (lf 20623907112972)) (node (lf 28105870991) (lf 28363485222) (lf 28105870991) (lf 28105870991)) (node (lf 17343766125) (lf 16786641680398) (lf 17343766125) (lf 17343766125))) (node (node (lf 13764332424324) (lf 217471) (lf 13764332424324) (lf 13764332424324)) (node (lf 8470687271) (lf 52465710) (lf 8470687271) (lf 8470687271)) (node (lf 126663) (lf 16386966215788) (lf 126663) (lf 126663)) (node (lf 8883537143507124) (lf 14315683870756) (lf 8883537143507124) (lf 8883537143507124))) (node (node (lf 4973805503337735172) (lf 27669313552) (lf 4973805503337735172) (lf 4973805503337735172)) (node (lf 17062723131) (lf 65073210) (lf 17062723131) (lf 17062723131)) (node (lf 120551) (lf 7331424369671176) (lf 120551) (lf 120551)) (node (lf 17626208790764) (lf 13491852310570) (lf 17626208790764) (lf 17626208790764))) (node (node (lf 7824008685366414) (lf 8947708622027800) (lf 7824008685366414) (lf 7824008685366414)) (node (lf 8106588688450694) (lf 14525346642952) (lf 8106588688450694) (lf 8106588688450694)) (node (lf 33483510473) (lf 14312462643212) (lf 33483510473) (lf 33483510473)) (node (lf 204041) (lf 16248963387448) (lf 204041) (lf 204041)))) (node (node (node (lf 6836920372497540) (lf 214357) (lf 6836920372497540) (lf 6836920372497540)) (node (lf 91699) (lf 13215362735134) (lf 91699) (lf 91699)) (node (lf 15187877393) (lf 15349989276714) (lf 15187877393) (lf 15187877393)) (node (lf 32409246417) (lf 11702191019028) (lf 32409246417) (lf 32409246417))) (node (node (lf 7610893) (lf 99868) (lf 7610893) (lf 7610893)) (node (lf 7664855577) (lf 8738255413472308) (lf 7664855577) (lf 7664855577)) (node (lf 17071611154584) (lf 6905775927597064) (lf 17071611154584) (lf 17071611154584)) (node (lf 127609) (lf 11704605889574) (lf 127609) (lf 127609))) (node (node (lf 14592728181380) (lf 32241638416) (lf 14592728181380) (lf 14592728181380)) (node (lf 17062190623) (lf 8953348987871296) (lf 17062190623) (lf 17062190623)) (node (lf 30726757) (lf 9776970865676) (lf 30726757) (lf 30726757)) (node (lf 34291445439) (lf 8317828309491754) (lf 34291445439) (lf 34291445439))) (node (node (lf 84643) (lf 8738938850148376) (lf 84643) (lf 84643)) (node (lf 31327621769) (lf 14523737072652) (lf 31327621769) (lf 31327621769)) (node (lf 61707947) (lf 8175849842965516) (lf 61707947) (lf 61707947)) (node (lf 213279) (lf 16793889441852) (lf 213279) (lf 213279)))) (node (node (node (lf 39131781) (lf 209257) (lf 39131781) (lf 39131781)) (node (lf 7664330277) (lf 17475986551838) (lf 7664330277) (lf 7664330277)) (node (lf 108227) (lf 58488888) (lf 108227) (lf 108227)) (node (lf 30729779) (lf 16375128553492) (lf 30729779) (lf 30729779))) (node (node (lf 4865508142411944966) (lf 83514) (lf 4865508142411944966) (lf 4865508142411944966)) (node (lf 8202774059) (lf 8882978632556596) (lf 8202774059) (lf 8202774059)) (node (lf 128723) (lf 11288262494216) (lf 128723) (lf 128723)) (node (lf 17144231350488) (lf 15965226039334) (lf 17144231350488) (lf 17144231350488))) (node (node (lf 6564361) (lf 14183076237328) (lf 6564361) (lf 6564361)) (node (lf 17070649) (lf 33876408396) (lf 17070649) (lf 17070649)) (node (lf 118375) (lf 7329638200133644) (lf 118375) (lf 118375)) (node (lf 17346916929) (lf 16791473516594) (lf 17346916929) (lf 17346916929))) (node (node (lf 48057991) (lf 13215362726940) (lf 48057991) (lf 48057991)) (node (lf 14649952781) (lf 14522663851022) (lf 14649952781) (lf 14649952781)) (node (lf 8882986311862476) (lf 8390117173024780) (lf 8882986311862476) (lf 8882986311862476)) (node (lf 199979) (lf 7331843934292030) (lf 199979) (lf 199979)))) (node (node (node (lf 52252295) (lf 211321) (lf 52252295) (lf 52252295)) (node (lf 15719492133) (lf 47212590) (lf 15719492133) (lf 15719492133)) (node (lf 45591) (lf 32804497468) (lf 45591) (lf 45591)) (node (lf 33484564149) (lf 9018903611069476) (lf 33484564149) (lf 33484564149))) (node (node (lf 4463113) (lf 66160252) (lf 4463113) (lf 4463113)) (node (lf 16793237021) (lf 33333768246) (lf 16793237021) (lf 16793237021)) (node (lf 65119) (lf 8596687384761352) (lf 65119) (lf 65119)) (node (lf 17346910781) (lf 9023576803957798) (lf 17346910781) (lf 17346910781))) (node (node (lf 21247108234) (lf 66649104) (lf 21247108234) (lf 21247108234)) (node (lf 27567426181) (lf 33887942776) (lf 27567426181) (lf 27567426181)) (node (lf 12674084653025352) (lf 6274519346467852) (lf 12674084653025352) (lf 12674084653025352)) (node (lf 17695063011520) (lf 26324531256) (lf 17695063011520) (lf 17695063011520))) (node (node (lf 5372024291182003210) (lf 13218583964700) (lf 5372024291182003210) (lf 5372024291182003210)) (node (lf 31867640461) (lf 16795911120916) (lf 31867640461) (lf 31867640461)) (node (lf 6597710727469374510) (lf 8315213211259918) (lf 6597710727469374510) (lf 6597710727469374510)) (node (lf 207161) (lf 9023582441102416) (lf 207161) (lf 207161))))) (node (node (node (node (lf 75397) (lf 213321) (lf 75397) (lf 75397)) (node (lf 14910510631) (lf 54041628) (lf 14910510631) (lf 14910510631)) (node (lf 32132402831) (lf 15971282112550) (lf 32132402831) (lf 32132402831)) (node (lf 17343766097) (lf 8177087061991438) (lf 17343766097) (lf 17343766097))) (node (node (lf 11279883) (lf 51132432) (lf 11279883) (lf 11279883)) (node (lf 5586648824694721558) (lf 17344989535278) (lf 5586648824694721558) (lf 5586648824694721558)) (node (lf 111193) (lf 17623919951980) (lf 111193) (lf 111193)) (node (lf 33354359) (lf 16789594470436) (lf 33354359) (lf 33354359))) (node (node (lf 24333593235) (lf 33855387664) (lf 24333593235) (lf 24333593235)) (node (lf 8740691487) (lf 26893914176) (lf 8740691487) (lf 8740691487)) (node (lf 124651) (lf 8177086256685064) (lf 124651) (lf 124651)) (node (lf 17626207213788) (lf 16378081343530) (lf 17626207213788) (lf 17626207213788))) (node (node (lf 8139281) (lf 8738114216421400) (lf 8139281) (lf 8139281)) (node (lf 10890807817) (lf 14311926571016) (lf 10890807817) (lf 10890807817)) (node (lf 8742248285587656) (lf 16786373242892) (lf 8742248285587656) (lf 8742248285587656)) (node (lf 203021) (lf 17624968783928) (lf 203021) (lf 203021)))) (node (node (node (lf 9703941) (lf 210267) (lf 9703941) (lf 9703941)) (node (lf 5514450355327091730) (lf 17338547067934) (lf 5514450355327091730) (lf 5514450355327091730)) (node (lf 15187874321) (lf 15971283161130) (lf 15187874321) (lf 15187874321)) (node (lf 63299281) (lf 7330601346556948) (lf 63299281) (lf 63299281))) (node (node (lf 4830534739116168196) (lf 42759214) (lf 4830534739116168196) (lf 4830534739116168196)) (node (lf 16255315481) (lf 25817022516) (lf 16255315481) (lf 16255315481)) (node (lf 38427) (lf 8383519566338056) (lf 38427) (lf 38427)) (node (lf 17345860153) (lf 8174478943081510) (lf 17345860153) (lf 17345860153))) (node (node (lf 14433815) (lf 47212560) (lf 14433815) (lf 14433815)) (node (lf 34276212407) (lf 27432884296) (lf 34276212407) (lf 34276212407)) (node (lf 30722597) (lf 8383657542163468) (lf 30722597) (lf 30722597)) (node (lf 9024756340341950) (lf 8600952555753514) (lf 9024756340341950) (lf 9024756340341950))) (node (node (lf 84517) (lf 8458288505067544) (lf 84517) (lf 84517)) (node (lf 8177644761352328) (lf 29967284236) (lf 8177644761352328) (lf 8177644761352328)) (node (lf 16806894157) (lf 7331837223405580) (lf 16806894157) (lf 16806894157)) (node (lf 198949) (lf 16383181627452) (lf 198949) (lf 198949)))) (node (node (node (lf 51718789) (lf 203119) (lf 51718789) (lf 51718789)) (node (lf 8201201173) (lf 26885001246) (lf 8201201173) (lf 8201201173)) (node (lf 15725791765) (lf 31193878584) (lf 15725791765) (lf 15725791765)) (node (lf 65922739) (lf 9023436949084180) (lf 65922739) (lf 65922739))) (node (node (lf 21243958406) (lf 50415168) (lf 21243958406) (lf 21243958406)) (node (lf 5660817894048293914) (lf 25817546806) (lf 5660817894048293914) (lf 5660817894048293914)) (node (lf 128667) (lf 5992768952880136) (lf 128667) (lf 128667)) (node (lf 33356411) (lf 17614499772454) (lf 33356411) (lf 33356411))) (node (node (lf 20574709896) (lf 14183613110288) (lf 20574709896) (lf 20574709896)) (node (lf 67470015) (lf 34145369166) (lf 67470015) (lf 67470015)) (node (lf 62771943) (lf 9018488072980492) (lf 62771943) (lf 62771943)) (node (lf 13519680369123392) (lf 16241715607602) (lf 13519680369123392) (lf 13519680369123392))) (node (node (lf 85669) (lf 24441805852) (lf 85669) (lf 85669)) (node (lf 31863445189) (lf 29967808526) (lf 31863445189) (lf 31863445189)) (node (lf 17349179197644) (lf 5992632319232014) (lf 17349179197644) (lf 17349179197644)) (node (lf 199987) (lf 8599305972654142) (lf 199987) (lf 199987)))) (node (node (node (lf 9290325648739332) (lf 199555) (lf 9290325648739332) (lf 9290325648739332)) (node (lf 5552520258378024980) (lf 17479207775278) (lf 5552520258378024980) (lf 5552520258378024980)) (node (lf 6165082517612825622) (lf 15971288404030) (lf 6165082517612825622) (lf 6165082517612825622)) (node (lf 34022484709) (lf 8386134664569892) (lf 34022484709) (lf 34022484709))) (node (node (lf 75283) (lf 20408446992) (lf 75283) (lf 75283)) (node (lf 17070621) (lf 14182002491450) (lf 17070621) (lf 17070621)) (node (lf 114335) (lf 18269368328) (lf 114335) (lf 114335)) (node (lf 6849983639570135100) (lf 8315766725174314) (lf 6849983639570135100) (lf 6849983639570135100))) (node (node (lf 8194894349) (lf 12389920552984) (lf 8194894349) (lf 8194894349)) (node (lf 8036632798268098) (lf 8953905186140272) (lf 8036632798268098) (lf 8036632798268098)) (node (lf 33483510503) (lf 6907838048785420) (lf 33483510503) (lf 33483510503)) (node (lf 197891) (lf 31972685880) (lf 197891) (lf 197891))) (node (node (lf 31451858058) (lf 17066889341980) (lf 31451858058) (lf 31451858058)) (node (lf 8318658068976780) (lf 14523743364132) (lf 8318658068976780) (lf 8318658068976780)) (node (lf 32409243343) (lf 7330600541250574) (lf 32409243343) (lf 32409243343)) (node (lf 215355) (lf 9023998516062316) (lf 215355) (lf 215355))))) (node (node (node (node (lf 75399) (lf 216397) (lf 75399) (lf 75399)) (node (lf 8468057615) (lf 62971932) (lf 8468057615) (lf 8468057615)) (node (lf 8389164252630158) (lf 16385209588774) (lf 8389164252630158) (lf 8389164252630158)) (node (lf 17343763025) (lf 6274108103346196) (lf 17343763025) (lf 17343763025))) (node (node (lf 53287563) (lf 99856) (lf 53287563) (lf 53287563)) (node (lf 25683650215) (lf 65073198) (lf 25683650215) (lf 25683650215)) (node (lf 31765065) (lf 5005819820644360) (lf 31765065) (lf 31765065)) (node (lf 66974455) (lf 8598065532402724) (lf 66974455) (lf 66974455))) (node (node (lf 28628560517) (lf 41434128) (lf 28628560517) (lf 28628560517)) (node (lf 8471211551) (lf 8951012525644864) (lf 8471211551) (lf 8471211551)) (node (lf 124579) (lf 9021511193108488) (lf 124579) (lf 124579)) (node (lf 6886012574028577854) (lf 7331428933073962) (lf 6886012574028577854) (lf 6886012574028577854))) (node (node (lf 17054233) (lf 24467500056) (lf 17054233) (lf 17054233)) (node (lf 5912387943877872648) (lf 15971274248200) (lf 5912387943877872648) (lf 5912387943877872648)) (node (lf 62773995) (lf 14312462645260) (lf 62773995) (lf 62773995)) (node (lf 199957) (lf 16243326221372) (lf 199957) (lf 199957)))) (node (node (node (lf 18094597) (lf 197987) (lf 18094597) (lf 18094597)) (node (lf 32662973107) (lf 24469072926) (lf 32662973107) (lf 32662973107)) (node (lf 32401365705) (lf 16383600024618) (lf 32401365705) (lf 32401365705)) (node (lf 63298257) (lf 14313536385044) (lf 63298257) (lf 63298257))) (node (node (lf 53549706) (lf 32255041582) (lf 53549706) (lf 53549706)) (node (lf 16257413657) (lf 8739492364062772) (lf 16257413657) (lf 16257413657)) (node (lf 113363) (lf 9776435043336) (lf 113363) (lf 113363)) (node (lf 34559356661) (lf 9018903879504934) (lf 34559356661) (lf 34559356661))) (node (node (lf 48050839) (lf 29712) (lf 48050839) (lf 48050839)) (node (lf 34141732534) (lf 32264740936) (lf 34141732534) (lf 34141732534)) (node (lf 61196997) (lf 8172963624921100) (lf 61196997) (lf 61196997)) (node (lf 131713) (lf 9023439901874218) (lf 131713) (lf 131713))) (node (node (lf 60115589) (lf 28494047256) (lf 60115589) (lf 60115589)) (node (lf 54368971) (lf 15971275296780) (lf 54368971) (lf 54368971)) (node (lf 6561611630829422668) (lf 9020687096252428) (lf 6561611630829422668) (lf 6561611630829422668)) (node (lf 208165) (lf 16798721298492) (lf 208165) (lf 208165)))) (node (node (node (lf 10228231) (lf 216433) (lf 10228231) (lf 10228231)) (node (lf 15717393941) (lf 28495620126) (lf 15717393941) (lf 15717393941)) (node (lf 29181184661) (lf 29980392508) (lf 29181184661) (lf 29181184661)) (node (lf 16808995413) (lf 6274522567693348) (lf 16808995413) (lf 16808995413))) (node (node (lf 27690344070) (lf 54101582) (lf 27690344070) (lf 27690344070)) (node (lf 17070651) (lf 26891292726) (lf 17070651) (lf 17070651)) (node (lf 24422941) (lf 6274518809596936) (lf 24422941) (lf 24422941)) (node (lf 66451187) (lf 8598478117701670) (lf 66451187) (lf 66451187))) (node (node (lf 29031214216) (lf 17482160576528) (lf 29031214216) (lf 29031214216)) (node (lf 102083) (lf 33341632596) (lf 102083) (lf 102083)) (node (lf 62770887) (lf 6696456936770572) (lf 62770887) (lf 62770887)) (node (lf 34560930545) (lf 8316592432643122) (lf 34560930545) (lf 34560930545))) (node (node (lf 61165193) (lf 27669322780) (lf 61165193) (lf 61165193)) (node (lf 31864494789) (lf 16246153730062) (lf 31864494789) (lf 31864494789)) (node (lf 15195756079) (lf 5992769758186510) (lf 15195756079) (lf 15195756079)) (node (lf 220469) (lf 8601367556971582) (lf 220469) (lf 220469)))) (node (node (node (lf 9293625259201028) (lf 213919) (lf 9293625259201028) (lf 9293625259201028)) (node (lf 32930876053) (lf 29742) (lf 32930876053) (lf 32930876053)) (node (lf 126681) (lf 17620557430852) (lf 126681) (lf 126681)) (node (lf 33484556981) (lf 13078728568868) (lf 33484556981) (lf 33484556981))) (node (node (lf 47003283) (lf 14176633761808) (lf 47003283) (lf 47003283)) (node (lf 32799285) (lf 17343110479930) (lf 32799285) (lf 32799285)) (node (lf 58987) (lf 13074970474504) (lf 58987) (lf 58987)) (node (lf 34560407285) (lf 13491852308522) (lf 34560407285) (lf 34560407285))) (node (node (lf 5155429569463331854) (lf 14039194286104) (lf 5155429569463331854) (lf 5155429569463331854)) (node (lf 8036632797480068) (lf 14522125405192) (lf 8036632797480068) (lf 8036632797480068)) (node (lf 65393383) (lf 8385581687526412) (lf 65393383) (lf 65393383)) (node (lf 203659) (lf 15968447265848) (lf 203659) (lf 203659))) (node (node (lf 28595749) (lf 29724) (lf 28595749) (lf 28595749)) (node (lf 14919441935) (lf 14527769911332) (lf 14919441935) (lf 14919441935)) (node (lf 8953355324476622) (lf 16236883767310) (lf 8953355324476622) (lf 8953355324476622)) (lf 199997)))) (node (node (node (node (lf 83595) (lf 216399) (lf 83595) (lf 83595)) (node (lf 10633247847109646) (lf 17486992433180) (lf 10633247847109646) (lf 10633247847109646)) (node (lf 15187877453) (lf 29975146538) (lf 15187877453) (lf 15187877453)) (node (lf 12956660217204816) (lf 8596276678510612) (lf 12956660217204816) (lf 12956660217204816))) (node (node (lf 44906123) (lf 51195928) (lf 44906123) (lf 44906123)) (node (lf 16929599868054) (lf 17486992433198) (lf 16929599868054) (lf 16929599868054)) (node (lf 56994457) (lf 5990982246471688) (lf 56994457) (lf 56994457)) (node (lf 64874167) (lf 8390120394250276) (lf 64874167) (lf 64874167))) (node (node (lf 14588969297028) (lf 25786604560) (lf 14588969297028) (lf 14588969297028)) (node (lf 17062196767) (lf 32262643776) (lf 17062196767) (lf 17062196767)) (node (lf 28627557) (lf 9023435338471432) (lf 28627557) (lf 28627557)) (node (lf 34560931575) (lf 8598066337709098) (lf 34560931575) (lf 34560931575))) (node (node (lf 18979) (lf 17062862812184) (lf 18979) (lf 18979)) (node (lf 31327621829) (lf 14521858017292) (lf 31327621829) (lf 31327621829)) (node (lf 65920747) (lf 16786373244940) (lf 65920747) (lf 65920747)) (node (lf 215325) (lf 14319978842172) (lf 215325) (lf 215325)))) (node (node (node (lf 37032581) (lf 201065) (lf 37032581) (lf 37032581)) (node (lf 16654319568018) (lf 14589757518878) (lf 16654319568018) (lf 16654319568018)) (node (lf 32267148488) (lf 17622161227818) (lf 32267148488) (lf 32267148488)) (node (lf 67494609) (lf 13076581087252) (lf 67494609) (lf 67494609))) (node (node (lf 6316368399) (lf 24470385718) (lf 6316368399) (lf 6316368399)) (node (lf 10985779033828376) (lf 33333243956) (lf 10985779033828376) (lf 10985779033828376)) (node (lf 114379) (lf 10188751906824) (lf 114379) (lf 114379)) (node (lf 34559349465) (lf 16240104992806) (lf 34559349465) (lf 34559349465))) (node (node (lf 48053911) (lf 50364432) (lf 48053911) (lf 48053911)) (node (lf 98881) (lf 27702369356) (lf 98881) (lf 98881)) (node (lf 62245541) (lf 5992632050796556) (lf 62245541) (lf 62245541)) (node (lf 17347441265) (lf 13080607617074) (lf 17347441265) (lf 17347441265))) (node (node (lf 10351222040579618) (lf 34131213336) (lf 10351222040579618) (lf 10351222040579618)) (node (lf 54367883) (lf 17620542750732) (lf 54367883) (lf 54367883)) (node (lf 34020383461) (lf 9021511729979404) (lf 34020383461) (lf 34020383461)) (node (lf 204071) (lf 17623895038012) (lf 204071) (lf 204071)))) (node (node (node (lf 39657095) (lf 200053) (lf 39657095) (lf 39657095)) (node (lf 7664323093) (lf 33327476766) (lf 7664323093) (lf 7664323093)) (node (lf 8600134121530516) (lf 31193878588) (lf 8600134121530516) (lf 8600134121530516)) (node (lf 6705727369736931380) (lf 7330053738222628) (lf 6705727369736931380) (lf 6705727369736931380))) (node (node (lf 10876100109) (lf 63014512) (lf 10876100109) (lf 10876100109)) (node (lf 8202775069) (lf 27696602166) (lf 8202775069) (lf 8202775069)) (node (lf 58043085) (lf 6907837511914504) (lf 58043085) (lf 58043085)) (node (lf 17488635880682) (lf 8319477040074790) (lf 17488635880682) (lf 17488635880682))) (node (node (lf 15481371) (lf 55617552) (lf 15481371) (lf 15481371)) (node (lf 5840188786643076100) (lf 8882982927523924) (lf 5840188786643076100) (lf 5840188786643076100)) (node (lf 8671741968485542) (lf 8314938064915468) (lf 8671741968485542) (lf 8671741968485542)) (node (lf 34560406209) (lf 8601228507404338) (lf 34560406209) (lf 34560406209))) (node (node (lf 119433) (lf 24174422044) (lf 119433) (lf 119433)) (node (lf 31864494733) (lf 14522665423892) (lf 31864494733) (lf 31864494733)) (node (lf 17074789935) (lf 8385307078052878) (lf 17074789935) (lf 17074789935)) (node (lf 220471) (lf 9023443391535172) (lf 220471) (lf 220471)))) (node (node (node (lf 40178309) (lf 210303) (lf 40178309) (lf 40178309)) (node (lf 32796657812) (lf 50364462) (lf 32796657812) (lf 32796657812)) (node (lf 108183) (lf 16248990390376) (lf 108183) (lf 108183)) (node (lf 34021419701) (lf 16789594468388) (lf 34021419701) (lf 34021419701))) (node (node (lf 7121154581) (lf 12072976) (lf 7121154581) (lf 7121154581)) (node (lf 97855) (lf 53516346) (lf 97855) (lf 97855)) (node (lf 120549) (lf 16236078462984) (lf 120549) (lf 120549)) (node (lf 34560404189) (lf 16378081341482) (lf 34560404189) (lf 34560404189))) (node (node (lf 15277104901262) (lf 7047752515075096) (lf 15277104901262) (lf 15277104901262)) (node (lf 60658375) (lf 28355620872) (lf 60658375) (lf 60658375)) (node (lf 63296229) (lf 9019450145661964) (lf 63296229) (lf 63296229)) (node (lf 215971) (lf 14319978842168) (lf 215971) (lf 215971))) (node (node (lf 16009741) (lf 14182002491420) (lf 16009741) (lf 16009741)) (node (lf 6020685853485730830) (lf 17620549042212) (lf 6020685853485730830) (lf 6020685853485730830)) (node (lf 17487022116046) (lf 14312731080718) (lf 17487022116046) (lf 17487022116046)) (lf 213313))))))
set_option maxRecDepth 524288 in
private def part0 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x1178f9e3ba8f760df84320f68b466894717678851668399a6143821668a8a860d08a4e660834e105858a0fc995202483720ed84e668799da2a581e20df857b29c845d145c51668899f615e83f6670457b0859a2a14599f62a199a60d08a4e66099e20d3857a0dc83b61399a1e67681e214283d2044813604a997265480b201987663dd8eea3b98f9e00489f2119457b68880921029951145d9f60d3857a08699c2145867e112451767883b668785163579a2e1a7844915ed9a62939982678834e3198c6a3149a1e68b96826898d5e14599c22ce83da04d812a65c995211182de10d93a5145c21668a8a8666983422939982678834e0fc9952024837213999da078850a163845e144c5763e690de3f0421b2ce83d5085d9a6085821a0ed9a1d086d9e21439a0e67d821a3748dca6889a2e1a78c6a112421b6788a963568a42293998215e8ad21c489ee33090ba3b88f726788d5a2908a4e6608a9615e8ad21c489ee33090c63bd8f364308ef24048aca14585121438ca608687221c59a151c8c6aa0288a8a1b9471729399821c489ee29097265c786a61ad80761c887161b188de4168efe40e910a1fd8b6668847f7426906e3018a9629083425c98a7e2e58b222cb8b3a27d9a2667099be3228c1606b8e2e2f3876a1fd421b29399821e0821a68586a601d86c5086d9f6678850e6838a4e66097221aa80a22a286ea26f88be24e8cbe68887ca65480660b79fee0864cbf3018c223029a2e689869e3928ed527bc89a2279a161a0c6aa0288a8a1ba457b6788d5a29096666768a4e660834e41f8eea42490be3308cbe226889e27b8c8668586aa0288a8a1bb878267d857a6888b6e10283f630299526709a2604a8bfd15ed9f614087ca65483f212099c200e83e1085d9a6293998267883b66878a423568a96085889a2279a161aa80a22a286ea1c48ad24218ef23f28579085d9a60ed9a1e2a599e23568a4259999da329834229399820d3972280f9a161aa80a22a2837267d82162b28ad21c486ea1b989be22f88ea23b893a1a085763f08fc63b88eea3dc8f2e1d98002003a0391a0cc0667d86aa6699a1e2a599e23568a4232983425ca867e5a086823b68ed66838dc23918e4a3308e1a6898abe42e879e8008ee2208846e3dc95c22ee837d085cd5a290834241e907e4218ee23ba8ef23dc8f2e42f8fca1d98cc215d800200385e6085603f0ed9a1e2a599e23568a420d08a4e660807680f8c062b2907a41f90863b88eea3bc8f723cb90be3f287663308576003821617999f580fca4e66080761ad86a60ed9a1e2a599e23568a420d0a03e3b88f720df857a3f18fca3ba8ef240290be42186c2330a0422b2457b15e99e1810cdc28108b62688604329f8b922cb8b3a66f603f1a98a42401907a42e86c62b28cc21e08b5e3708b9a688603b7fb82113e2d0de3e25fe72ce8b957f8c40a6885667678850a0d08c8e293998207884663e68ee23f083b66878d5a15edfee15e4a4f678834e0268a4e6888a7e0dc839e0ed848613884ee6699a1e67d99da68a83422a5850a2908c8e5998dc23729a2e31a8b922cb8b3a68999c2107858e0df846229ccf764388f9d293ca7212184e213b99f66769a2a3748a4e599cc8e0d296666784a7380e995202699e20d383722808a3a29c8a860e79a1e68a99a67f999c280f849667681ea7f8824a08e826e24f82ad80fda2a35681622a5803a048997206b8f723b8907a42e8aca0928b622268cc17f9c34e7f9a03a654812a0f6603b10299f5599c39e0ed99a6687850a3568cbe42e8ee23dc8f9a1d9800e119500f00a83d91f9c8f215047db1f989721f64b4f3c790ca40343df0248161050cb4e05083dd598cc9611f565b12484c66769a2a4a9ca864a7cc9611f801e0dc4ba311c84760078a020dc4b9b2e689fe2e841af0d180b2106838106ac1aa00a81ad4a3d28e4a9929e214883a4ad528f596929e4a5883e4a3565b59696622109665596c85a21396595a0d9f668b869267852a7217885621296814a7d29e4a988464a25a1b3549a1980dc0ae2a58381686cc2237196d94c2c8e6238813204e89a14c1c1360f8cb3a0f852ff4bf93062b1930966fd9be1079a261c69a1966fd9c21c699bd808c9d68085ca30d0833e0d19ca11d1c12a058473b1d1873a24660332d283d980bc2ca01347672a583851d6c76623a87592d0cb422cf89a1410c9460aa4adb25182ad2b5d0ee41249e32b689e22b541470b281453c0cf02410602b08c82a9809c9d61be876e2188825808c6fa20b601f1db87d1806cc9e11f4bff2d183e12fecbfe2838bf9805c94a0ab42b30af85be167429f0ac88f20a760132a48b2a2f2600f09c82c60c3600b2f981a5801ca6a2c760032de8b8a28d5fff17785ae4fb5ffb15286027fdc4521495ff311485aa13655a324c855e359554f3068c127d9531f4c7954e568854e558531f4d39332152931d553c562155954d7fbd9820a499e17fac12604b89a17f9ca2627f809a0dc5fe307a8479) (ReplayFast.packedGroup 6 0x396c9da3964e632768e61665c216665447b0d6847911cc35a11c44770d68475870c26e805430b27783090bfc9de0bf43032778301397c9da3974e672768e65850cdaa85060e3197a0e13e3c3563e341430d58141803c9de80360c73628d868518d2a83161bf36e8db62f69a2e8218d850c3c9de0c361bb00b824586dcb0e3604307277830583be0ee3595fe33509fe186cccf6334a07586bcb7283a61ab24582a5869c9d61be8919868ce6e3888d9e3b48dde2c38ca6363619f13184d673a604b32ea049866c2662b6503343d906a40c604b22189ba17ca049865d05243d604b377820a8124ccf34b8d8a3648cce68b619304c82cd863c9121d850ff3478e7236789ba17c8cb243a8ddd30dcac22d58c353fecffa1a650cf36c8dae28d502343690213d2d0023d24d6b35a90ce44089ce43f8e2d862cb8632f618734da1833398d8980ecda627386323498e2d3f6e03a3f6617f34d8d9185ecda618ca0d985dcce636161730b1a02d22fc93e22f572b27786665ca48a722188a51cbc6f61cb616f3648aa6246616b3a8a16734b8d8922fccfe22f616324482a1414d06a41450374409035857cce6384615b01f8161855c9ce347a1550f8c3560f861572ed8c3e38da15381690a9829cd828299a2d853c886249820a32d89ae22a46cb22286c966fc88a66f50af42c90ad852c8f22458d89851cd322b78d81850c9da3a88d2e39748bf22289c222f613f2718e1584ed10e3e5d0b23e561372e189c6386613322288bd43acd6614dc53643a4fff8138ffd84be10a359422708d8226013612b2708e19434c76e268504b26a904914dd0ee434453314c891614d61273d1906a43d504b3678d1e221892632b9049848cda232ca11f1708ddd833e0ce35860e3351a0e1846c26e845c93e0a960e32768eaa83861132218cae22a610f20481a9819c97a25aa065412c8aa412905243b906a434910643d8d6238a8c0a375610b2b590d17e9cac67e961070ab82a6020a0c1840c52683fc59e83ecfb683dd0ee3f660f3367a0513ecd1023ec60ef81690cd83acd3a3508a35839d10e40fd0b240f60e336a8e5d837ccfe2708e117fdcd221549ff5836c4520ac48bf08c88bd835dfea01360d336b8e11833c8d61cb60cb34d8d89831caf628d8b7236c8e09830c9de196a0be02d830982fc9de196a06a67082c601360bb2678e1182dc4ce7394fbb4368fb982ccd3234a8a353fecffa43f60af2768662397899e0c060ab36e8db628d60a72248db632860a322289be22f48b722288bd1b2c6ca22d609f2998b91826c88a22d60972cb8c465c7609307a8471823c27a822c7022465a2f2bd9a2d821ccce33b8a35820ca6a345607f36885b6377607b1149e9581dcbd22f68a3581cc94a0a9606f153852581ac9de196a06709f8301818c94a68a4fbf4008fbd817c9422c38d91816d10243f60572718b863855a171799a15814c9ce349864a38b604f43b90e9812d0f281188a9413d04e37790da43c501f11484d91ccc73241290ee4075fef2529fed811d0da41360432738d9e39e9a1638ba03f43aa03b43b91057fbc2660a95fe32a78e5968bcd2e2768ade28d8dba2f48e5968ac26e0a95a273318cde28d4f5741a8f553ced0ee3ce4ffb4408ff9687c26e3518539685ce7a683cd9e37759db24e8d89670c2ca0c059bf26f86ca22e4f730388f724378f05669caba2ad8919660cb462fc572b3518e5d11fca1e28981ee11f572702397237fa81615c7ca662e5568306e815d3e6c35a3e656673578c162b2565b2ac8bf1570c13e26852a71a5858105dca76384416f05b801a05d42ab25282a9403cab22d1900e0e64f9b67d82163e699954a7cd2e36344eb0d684e9432ca8234244830d68481431cc963de50c306780be24650bf2a78bf113ac1ea13a966142ec9422c68d8d424c1360f650174199015420ca4e3d7507705c905b1e987ce268503b1bf87613e7c08e08e4f9b0ff83e610099526709a223e3c12a0f84f7b07a8f5b0d6847d3cdc9362464d9702788b20924d8736188ee3654f1b43290813bfcb2e2e44efb4388f193bdc9c63844edf2878bf1004cede00444630d0850a1184ee73b980113bcca7e2e44eef0be819d3bacb4a26846ef1aa87ca1bb4ee31a98a5a22786c5387c7c21e789a1383d0de3e64cc326587dd32fce0e25d8e1d322c6aa1bb4bcf03389192e8c34e4a94a730d38ba1293d0de3dc49f33bb8f7927bc9f63be9075237d0a23d647f72cc8b3626847172cb8bf10e5ca36013839628d804e352857b0a08541145c34e2a18c960dc801e11e42170d399e229399820858486596445f4388f8d085c39e67d8516683821668a8a860d3845e16199da139929d117c716670845e654857a1fd476731a8b9115ed9a66788516683850e0859a2a2a1834229399820d3801a04d837265c83b613980b268799da1d981e215e47f70d383da2ce9fe1117d9a66788516683850e0859a2a2a1834229399820d3809204a83720ed84e668799da2a581e2)) (q (ReplayFast.packedGroup 6 0x8e0c32a49a637f4b08e7e4b3637b0ca92bd877c27a87760ff114862e83fa36583bcd2283b63771988e5d8dccda22d78de18d9c25e8d9636f2878b958dac45218b85c27a5622b88a82ed8d9c62e7fd5e4318a83ca7904fab22a84db3ea84d98d8cb6a37850eb32c90e98d7ca1234461bb005a1b98d6c09a8d5ca860dc63538d3a352193863a51a6353511863e534634f8d286321929449435cac6435634b190862a191948d8d1d37e531831e4b360ef39fa0ed8d0ce7e582633f2a98aa2246473321487314d5c92a24893558cee3323858cbe36b8a8634460b71149269752c8621f551134449d4a82d9ea9752c4a212a9d21444dd4a4449f898cdcb8605a633329f83718cbd32e51b831e49a632b520933a0c7926d8c9d57a39f95858c8d25e519831e4c6631f27789da19e63178c592c564ad91e37499298c6e1966835c1705f9c158c5d3760c794bd444c49a7b14fbf3ef91113ead0523ea501f170901d8c4c8f20c050eb43aa12183ec45218c8d2685ea0fa14960ef83ba0398c3c6fa21a87618c2c10a09b8ad98c1cb86807630380f89d1093cf463f94243093801e0904d6732b8d6586fcd2e397a1be39962ff2ed8c3d8bec1360134c432b08c418bdc81221f62f3367a04988ae22a1ff62ef369863a27462e38b88cbd8bac12a0f662e721988298b8cc6636162df1ac89a18b6cec681762d72f88821847ccba8474cef34d8eb28b2865e3648e5e3998cee2a7a0a9887c63a88762d382a8e592c2c0920dc4af32bc8b0a28d62cf2cb8a358b2ceb2859611f368a11d8b1cb1a36462c34068f6d2f9cbea2f98a358afca7a1b962bb0b281960bf470f1c38919842e10a35862b72848d098acca821b762af1678feb3fa90f98a1c9c2338a2858aac12205862a72438761801caa680162a31be88218a7c26e0ab4e0b80090ce382629b25687918a5c10a0a761af2dfa1ad1b8c0961b86293252a1aa8a0628f26687dd8a2c0962a086e98a1c94a8316283252a27f2c48d9189ecb1236162771ba8a7a1f760c73aea0c589cc0c20e6601f219a01d3cbc20e3cb8fc589bceae34b8d9189acea236aa26734b8e59898c0d60a7616323aa161833cd268764b072c18a35408d022423a0cd897c76e20c625b2a28c89895c9160ab625309982ad893c6fa21e624b2cb8b95891c6660c047331ae89a61cc88a584be12e22a624302586e588fe196375623b048816988dc9961f86233351866639a622f02d810d88ad03e3d4608b02fa089889d0ce26862231ef8169887cbb638c621b2368d65885c75e884c90e364620f0238161882cd3e11b8ca1881c95a38a62037fa816987fca3687ec77a2f5882143fc93215a90fd87dcd9e3478e2987cc08204361ef00e823987ac02a043614785190ce38460cf32b8ac683350df29d8b910a0c28243761e70a399e5878cfb27fd50b71ffa0e638c4f033c090b5877c27201361db36789d1875ca821b94d1b1db8821343cd1a2808d0d07cc27207c61b32ac8399398cdaa39861a336989d13e6cf9a08584f5867cd46397615729b86e515ec9ba36885ce377438f0e38579830c0a22a2837182fcdaa396608f86c8e5980ac76a1fc5ff32ed864638d5a2f1e589a1685cb1a1d6511b34d8d8d440c6fa1d450ef020808a22e50e30a080bb02e89191b5c6d682650df09d804d436cdc28684ccf2528ccd435ce7e85550b309fa0bd429c27e830504b39f9049428ceae68b509b1529ff141ac4d2867500f26e9a15400c9de823421b0d4821938bc35608644670d5900d0f5c3520f543cf24fa0290dec3420de434b0d284650e0c3420e0438b0d083890dfc3420df43470d183cd1afc6a61af46c31a986c11b1c6a61b148ab22188a9228c88622849d32738e2d0bbc9d20bb4e332738e3138ac9ce38a4e3b2738e39200c9ca20047ff27287fd1fcc9ca1fc47fb27287f90d8c33e0d84feb4008fe93ebd0023eb4f4741a8f45409d06a409505f438905d3b9d0e23b9500b43890093fbd0e23fb4f2f4388f2d3d8d0e23d8502f42c902d3e4d0b23e4508f43690d53e9d0da3e9506343b906140ad0ee40a496744089653f5d1023f54ff73fd90a5419cff6423501b3fd90193c9d0663c94f134198f1141cd0a24464ff34288ff13f2d0a23f24f334288f3127dd0de27d4013437801141bd0de4264f234378f2127dd06e27d505f41c89f5259d05e25950634188965874ca960e1c3420e161cf8718a1e0f4803a3d646cb24d89be1b261cb099830138dc9ce38d55a334895a17f8c9da7f8617f252a17d670c9de67060930d6a0913b8c0763b850930d590914c1c3564c156630d696612e8c4e62e84517139851580cc35680c601b0d6a0192ffc3562ff43730d383711b7c6aa1b746eb1aa86e9328c89232841f322581f10e6c3520e643d30d583d1231c88a23148bb22288b9230c88a23046e31aa86e11b9c6aa1b9482727588251c3c6ae1c361c70d583d50f6c3560f6482b2758829208c9d6208482f275882d20cc9d620c4e6b2768e69) (ReplayFast.packedGroup 6 0x5d7d7625d798ad51cc9da27794de8d2a35251c577719d948e0e794992d3e4b25da898224189da25a88e6111949a0ed84ee3638b4d5dae4b219d8626871976262b8b3a5d7c40a638575704d83d15d0c9d627794ab05f818652a549b929975e5d084025dd497f27689de1a7867119de31e19d949a23989061a7890a0ec82ae0e7898225a853e38b84e638598d119dc9da277989a19da4b262689d627684462fe89de06a896a1a7898224288e638b8e1625f83be0ab9756929975e5dd8dce92257575e098da5ee992260c82da10d93b125fd75624188e60f08d9263c897e5daa4a65e0576b5e2976925fc9d625f896a1d087e221e578b63e97895d5d756623578b27589da2fe9906307978963ecc2e35796c163cc9d625f896a21f87de4a3976b9299769626c3a60eaa46a111869e92c989a14ba31d626c90a23982ae26084f213d989a29d8b3a0f68b92006803a837823d626c96a2398906364890a0ab8982385989a0278a8222c823e341803a28783d9626c8e62418d9224282ae275897e24089de25a87e21d7887a4a398fa63c989a92ecd5e8c5646b24288e60e982ae1a1a469631e4ba61183ee63164bb0f9840261a64b70c6915980dc34280d58d3634a4895c6c72a1c69719647c3560f68a22013468727789da19f86721a15897636987e0fd991d1a1c67e1a1862662b46871a1868e62564b304a83d15f8c32e4c057575d583fe5f8549b27689de0e786775268675929e4a610183fe63164af3da8f1203764ab2838b95929d7ea10297f5928cc6a3b464931fb92b5922d43627794c20c4937991ae492501980b0c49345526c906242a46a15054772ec951d189c9da277862651d949a922578b27696ca5e28bbe54a578b275969154fd53e10d841e5e4553f5e2842a602548f241890a150547751d8627523862551dc9da277a48a51d864e57c54f753d953d518d462927cbb251464672ec9515546c9d6277924e516818254654f739d9529189c9da277a46653d8626512646727689de182860e51854df27689de8d4946291994dd64ac7ee804591739e9535634d91663498da37198c5645d92a3738dca645649b06d80aa0376497925979210e9871925c42610897b5420d08291b64932779495923c33248b43270c9831a484648b27689de538944e18f9505921c0ae548549b18d863a526648327589de06a647f3a18e925b5548f27689de188861e181948d91ec0ae0e164773a396d591cca922b3646f02c8436548646b27689de19c646718b94f5918c9d62768c522fe645f2a789d62768b2e3118bed548ca9a0e0525b27589da27794625488182496645b0e985418d4c9da277a35153ac9d6277944a53a818248e4bff04d8bfd915cace90fd0663e14b4f3868ec9236c94a364452312d84be747451f14888da147406f01b86be2d3815d033c0ce0308825860ca7e90f8ec22e74c4f2cb8ab231388122fd5e834068f1573cdcf271584ca7345cf3127849a70c5cdb3afa18171bcbbe38c5c5f325847970edc3a71b9cf21299e8170edc3a71784be7365c3b123849270e64532cb8b8d913c93a2708ce28264bdf2f7870620841470658145889c9c6889474b1d28a6e02286e9912c1e604c804d887cda6887644709f865a0c244633238461910c08a29b874a1b9643f2ce8a7e2e54173024817190ec9c22718c8972bca7a2a08cbd2d1cb468ba5acf2718b8a3855a836a09cae77583fe6b35caf0f983ea6bd5a8372b9cd60fc9a8190de43674383ea6cb64370fc83e66a364337849ae20ff9cbd902c4fe731c1ea1205aeb6ba9cc66b583ee6a25cc70fea4096badb3674583ea7865a976a583f20ff9cc56a5daea0f99a9590bc3fa7d6642b005802e08f6427909a42a78d83f26d4642b0fd840a6b664277cb9e0a0fe9b25908d1c62b191a5907d1be469884646b641b6c08d5e6d063fb8fe93c5905db42904c3ea789640f3aa86a1499c15a0539265902c40672d64070088161900c452153933d729dca675fa3b26a963ff56483ca5365ebb7ae94cd8fec31651963f78e899c20aba3f303fa3ef03c804d8fac3a60ab63e755f960e11495cd8d9cb468714fb70b0a36618b8fb58f8c03a0925ec77faa3ba0585ebb0f295557add60e0f2952d7a1de867a49ec63569eb97a1e3e27ad8d567a163e33578d527a363df02382493edcfb683d85958f6c9b605682e189ccab289c630f2c5a30d868cd1e86863d7066819601363d3025a239823c09a02888b9256ce168238e111fcc95a1fc63cf29d8d098f2e09a22d809e08e416700581658f1d9a60e6427b244827a209a3c31df804d66fc93666f63bf24d87618eec08e02588b9823cdaa86ba08d80be3a20c2830609ea02d8ede0ea39963b3024a3318ebcda237763ab04881a58e9c8f2244875d8cec0928ce63a30b182720c0452712885258b0e2c21af41f30b181f18e7c2c21708da283f639b0ca92c5136e14e08285be11484d98e5cace038a3933c490898e3e17a3f6a0398e2c81221e63871da87f9))) (q (q (ReplayFast.packedGroup 6 0x71a64ef2818a2a34256bf55d8cb65af64eb0e687062ac8831939ca062858b1d8cfe33e2c757f728586ae28886b25fd612f249a12d938c12293564df575864254d64db8e795c5935c0b606764d3150853234f8f59896c0a289664cf72b86dd35acd1e369863e35a64cb026a331902e40a13d64c7048819d930ca0a2898b953cdc7023cd636f280a36d71cdc7218f862e5755c73585864a56459876619c7192fceaa8e161571cfa155844c92684464b72938379929c806268649f2cc8e69925c8ee23c8539922cc9236f648327f8a1e342619f197a19d91ac9fe2878d05661c2920a6998509dc53215082763d664633518e65239c8e626861e7325a35171ce1e671c64371c0876190cc9368c3642304a8169900c31e49263c38f0863e19394ed8f0d61618d95358e9c18a4ac638736a8e158dcc9d61be8f351f9c8ee1f961a318fa1a18d6df6279583f67f2624f1d7a24e1d663532a18d098d3c82a20c86fa220557732b8cb255d634b0d384f18d1c5ba8b5c3ca16862cb0da84fd8a6c5da32c8ddd891c016006819d88fcde2254c9528a661ab2b98afe82a555b86a8cb232b955986ad56632d96396f3dc066e983e66f35ddf7779e367ab858e7cb5ddf86a9e1a1619ddd86ac5921629e9d860c6ae2238919854c9da22289c236a9fe983fc3264e642a323888fe0a85ff323ba1a97a2c35a0d4853d61ac8fa2248f5a14f49a709b986a0ab4887216883e4ac40ef441a0f616740eb22189a6418400303a800203b5d4338da0e68e1582b249982973ec4fe13c8c961205cdf8548c39648c336484591f154a4013edc4523ed590726ca37163ec2c283f47332488731333ceae333580b0c69809118c49611858f33499ff1639cb3a86058e309c82fd148c4c6148589b388a34d1dfce82626459b2a08599051c77e051417304a8171634c27e89158cb3268a1e2848bf63278e69412c9ce41258af13ba359626cda618389d11fccbb21fc8e31274cd1e274589720b882a1c2a3c13cdc88a3cd588f13f84f23258d0561fcebe61ccce632f584f613987212e84ce73d58737b69f7a1309d1561ac8ee14f584f7c59d4212c9f79413ccba41388a9611d1068139a0d60ccd2e3ac88d960bc6aa28a8a0624f88ba8268232342582b32b8de95fec94a8b257f72fc88315f6c99e38551732ee8bb245c57bb90891bd5edc6aa1ab89461d757b38e98ad95eae43690c57a3453831644b579f009804205857970f9993d44fd13e0ca914d5e4c35e6ba84026a5578b276888e1ab96eb35196e95e1c6aa1ac89c62e187e15ddc6b21aba2d55dac93a22e575f252888e1ab8d365bac26e246559709f8541523c9428b1525b28d8f52471925a4688e864758d2e27691a222386ae565894a2468266523559744f832e45354df339894a85a548f92d914d496ca36523917a5378f524718e6e01286a254f91d639d925a473553f1978481496c6a20128482196a186252925a44f54df28d948e45e8a364648f524718e6e010916a0f683ca5378ce613d94eb0ed8d85537cc064738b921728b62786548f28d84860128f5a00983723019472523918a197916a2fc91d62ed93674d994de73e849a7b754df123848a746548f4648026012804200d845264785ba77583ca45a547339b86a14d9dcde7a284b27a84f531ac86ae01080363a58e7e3a291d646891ce9038662456916a51c93663d48bba46b819e20c547339f91d63a591a23a291ce903916a198915a2e98f5205f912d3d4ce964688e7e4758e8a473a40e464866245682c2838918a097916a17f82ee3d48f960f2843d4d9c6b21ab817a062883246b525b456831e44b51033aba26537ac9aa88f88a922cc86a440459b22c86e9165c59a25885952c1caee2c14b3f2a78b3e28d4ddb376895237a4b4f00a816125fc01600a81691bbc09629e86ed25ad27e5898856587468761f83e6636467739f94b9189c9d627686761a185fe189896a523a482111839e2fea49625f8b4e5e783e65e14b4f27589da2fe89de54694ea496858a18fa49e632497f27589da2fea496277979261c951a53a925a2ec863e514496b27689de8d494de51ca34a18d95951a1c6761a1896a920979125ac68625a897e9208b4e4d9a4625ed83be5ee9796275890627688e65ea8d92357952e5b48bbe5a553675e783f65ec4b4f92097965e7890a23996ea0ab829a27589da277a3464c593660fd8bbe5eca4625ed496b92097a11a1c17a19d8906239975e2d3896a5da842a54f983e61f839e5f686860ea8d911a1c68612189de0ea98622a48c163578a4a2b290863f29743160828a8c5496b5d78b4e19d898225aa4626318e166259776611986a37397424b2577710697760fd981a0e797e95dde46260a839e5fd576b61c98ca10683e660b839e5fe4b4f19d897e6138b4e27589da3168bf95d8d53654b8e7e54a575f27589de515924a545c1825454b4f10a98e519dce2e2d3976a19d86a12d3e4b2239890a2d382a65dd86765d789de8ca94de18d9471) (ReplayFast.packedGroup 6 0x250950e70c81ea091808249280da67a998e13399dd373ccb27b88dce7c766831a7a67e4c5829e7fc83be236667f15394da196924a99ec31e515601b1978d46687a01a3974bd72f5a2a199dc8da29a97f999cc81e06a666f252a2c51b0c05a290872622786c295a8ad199acd3614e659326e85f696466673afa17580fe03e641666318ea64e3f6a2ed997e0f699366131988266872a6120c2660f9838309996cec6995cd368a040ef11480ee80e62d70af85c68b5665386b8c5282f664f36885ca8b5664b36885ce0af859d991d72a234c99e6344803418903e2348801168c2be16862af4288db64404ddf368a2ae3774aa33848d863628aa2433648f7aa9d221239ee503dc26a03d8ad9747df7e738dd22718c3ee7894b832e08a356baca663615a973678e7638a4e6734b8e654e3d63e5928e7659147871e1871e1af508354c952e3a394fd21dd0820d844d720c8875134c16204982fd132c49e129c326501831649f449f127a48e525449f83f938d126c49e12984ca133849a718449f135849e74784ae735449f12784d273844d770b9c361289c3d132c4a671684aa72444a713584ca1299ea569fdaea6a5840a0fd9a7d720e64601c807a720664770d8076742664301f874598fca4a0d8434b1428349968ce7a968663b198a40d093c24e0b8663702da3a998cd1f20cc93457a4d25e0cc955d71edc7a12f84a67a45c7b71e848e719420f078820d893e622893888182dd26e82d925d98bda0a1c99f5198ac6fe1d7662700f802205a66232508881987c02e00e81a54a5c72a4a54e0f07982cd1fecbb21fe49eb26d89ba5a3434b2938e0e91e89ea0d2661b29187260009e821af661739c8e8a5b260af0998eb234ba0ad984e0ae912c8ee912660f252a44b0ab82a602d80829125ca775e9d4e0fd83e60fc9ca5982c896981c88a092660328a80263d6824a7fc853997fcc9611d65fb0b0825e18b82ed97dc0aa01581b603865f328f8a961ca8c262b365ef291a03697ac6be862d00a3dd613324fa1317a3ccfe8625cff73f9ce27a984b27a35cff73f9d1e1239ee173fc48a1269cfd96cc34e96c83711fed03681687f9979c65a1a84afb34c8d2a28d9a262be65e3208882a1c2819d977c94a36265db345976a3424b4b2d2a1c5975c1e608e62073518e691fec7fe1fe88d688165d30158a3e1e3a5cf1c986bd71dd61e217963d70cdc6a71d84ce70c65cb08285ea69a65c7870a5c30efa17d96fcd2e3aba281810c8ca810410309b8ada04090a5460d1822c0c26e34d9e892bacb022baa0a97b1c03200f819d1b5ccea24e86d5648c32e64858e30b198e1408c88a7b1427b248902109cc27209e61bf3aba1bd948e5221f54b531dc8b51884cce21b24c7323aa2111d2c74a02286ea2a08d8d318cd8e31c8c621f665bb158854e56965b717ba59196cc02628d65af026837196aca7634565a737584ba37865a33678de1967c89622484791fcce3623587f1966cd9e38c65971c18825964cb6237850db817894243660a324ea0a1963c03601086ae06788252becaf63614ae32be8ae228d4cfb8828cd628d8cfa88262df223a2dd962cbe28b94c332b18c31961cb8621b87d1344c892344634b0d6a349960c76e20a65133688b62944657f1db88661f762e71dba2e5434c9d643448bb1b688b995edee67c683f678152bb06292b995dc7be1e9882195ce0262c7656f2b386be95ad00a41f65671db88628a86563351865e399655f17195e5951e546441610b84288a9956d0563d2a551835c8fe09aa0d5955c706246655317aa3d9953cdaa3a9a055952c0220118239951e0f6168654329e8c8994fc05e2958361187c1ea026824915bc55a15b932d166c09e1664617185861d94ec6ba4f5625723ba25594dcff63e1620b882a00238665333d8836194bc35a0d4854584accfe84a652b29e8a768264f032ee8f01949c08e08f622b21186f6062a229948ca7a2e4651f2838b91946d10a4238d61945ca262e4622b18d8bba88a65131728de1413c9aa4134cdb336a20989dcc763b64d672498d6588fc05e0d8621b89d87d5547c0fe08a829d495d51e060925581fccae81f461f18794d143ec9120ab502f030819d3d0cf423d2902e43ea23d844c9aa844536b86ea1f14d4e39e4f651ef17593f53c0cc3e3c087fd479d1e6213885e4d451e7479884647b535b4d6936a21291f51a6c69a8a650cb22e90ca22d49532da8156254a2198c3cc5a3b6558f233958d0c8c3224bc4fff042a30d1adc6b62b0a24d1b7ca7a1b7469b3ff8699943c10a410621b26c85e28d8613b33e8cd628d443f84e843d35acd1e0b0863e3698d6a2749106442a0f64238d6212e849616756bf27c8f1d563d08e88655775af9576563650b29e8a661d465073be8f09413c20641355f33678da257c65032998b1d03ac76a03a64ff80d80ae3dc588f13f8a7662364fb32b8ddd92de4b63c149671da9036259a4f7234a0298adc9fa8ad64f37b884ca73f5cf373c9cea79e84a6)) (q (ReplayFast.packedGroup 6 0x2a48ace41e8a4e107a03590fca962b3a43e06b66ab24fa0999a9cc7e3b666a301fa2a9915ca4e4228f1691e8ad215780e50d2ca961c98062294a5ee80d8b6691541e307883499a7c0ae874669b4068f1603966970398f0a3c5900a41986be2d98acd5c7c9da3b552ef319971d4a2ca96707478b1e281d24a251eb4bb814e05691e9505ca1e34552ab2b4a392039521b486814e0559415486d2aa05692199a4e56a27852ef47781564bb6217250a2158b1c94234da2c59a3c5420ea8d859a2c32e4f166870ca93199a0d8d2267a23199fe1de246667b35185411ffc6f621287fd42dcbbe42d63633698e31829cd2e82960e726e85f68d8602b839a02940cd03237860a333ca0a1973cb1a878651b26782fd93cc9c2268612784982e1929c63a91ad106900e0f68b5630309482a58abc94236462971a79e25878c9421d861a32048bf9865c4e2824612f0d6835214c6113291a5cd83ede16763841a7005c1f0e0a43e2b2597365c9c1d706ce823478e3565cd9721c99c1983bdf86789841e76760d732da12d7a1c10a2b65cc7098821e81c56eb114854e11d9e79310cebe61f8d862d58c415b6c8923d6558f09982fd3c0c1863c054cb3688cb217685661148d2253289568a690ea43988ce87854cb348859e840958e3f754b704e81a552cd4b65328cba52c54b732c8cb652d544718596da51a860651156db180861251256bb27696e902ec26a02e4617182861558dc9fa947556391a90dd556d55a594963632e9561297ca5e88f557755d96da5628cba5ae5c9b538944e18b94d5534c592105851a5345c3309b826619a59db098a0d554fcc7e1124f9b0bda4a5376cb4a8d98e591ccc7325539f563029f591ccdf5e7da8c267dd44af32b857a865a111091d4ee12b952e1a78246536865a97194569009315091c4ae54b8246376953233994ce1148502331847633895261cc953636985fe49285ba79ea68207d93b20af89ae836824f053824d376c73254d8da6349824632985fe111952a1728b6239da302376473349286621cc4d6b315a2ad12bd3b212b93160ca924912bc4ae0918ca635a9456196866209994ee53695364ec844654aa0ee24788ce24982a683e952608c94cd35ad3b20c5924912bd24a35a931615784ad35acd6a3e69456111952a2b1950e362c10a8664d6b0918ca6111952a362931654f94ce15494da196865e8c2945654d94ee5438e7e24b8d69362c93215794da196865e515953636294ed54fc44654a869e5478f9a515866209994ee54d93b239f85c60539b428aa84d153ac2ca0bf4d8b3478e7e946a1a1091c69e0918d8654b953e36294e954fc69e0918d8654b8d8a12842470ed8245325c65a1204247362824512bd4da196a679091c4ae1a78246361952e128c4a23578d567db44a37e28d5a7dc424712884fe1a782460ef924a68281c20739c126d0808e8aa424712884f609184fe07a869e45a9166111924a54a953e54c8cbe325953639f952e2c68b065438b7a4ec885e220816e0539b2d54fce7654f9535544ca9e2cb9259371d53639d953112bcd8a1a79ee612884f609184ae53a952d12bcdc67b884ae7b58c6629999da45a91665448aee80055134ec951205699eb05b9b01676d52a54c8b923a28e762cc8b2e54ba26654d4dc73719ee153ac69e7b89ee612b9ed611183be492952a6778e8a07681ce54c9ed26c08cbe41ac7be05b4c978389cc512bcac23548d8654b44a353384a267684ae3258dcf70c906a93c4c9712b84a267694ea54b94ce1a7855215a85225369316197a30a0a7844654d950e0ef952a39f8ac672644af12899da53a952e53384ae15a99ea4c544af53394ea54b869e373a3b20ec8c966779b020739249128d4ea54b94ce1a784a28a5931615a8dce0eda4ca3259e867b884ae71a6297533a2963738552536839e0ec89a58a5e4ca67ac3b20a74dcf32f95323738cb27c544a35339cfe67a84a212e9cd31339cd17c7c4a273f59eb53384aa67a54eb1a78d865338c960ed94ea67a9f1e67684ab12a84961309cd512adcea12a9e797c7e68271a59eb53394ea7249cfe676c2463de54eb148906a7b8424736282453e6c3164ec4d8b66394ed325c5ea4ec424753b8c9e3268c960918f9a54b8d8a533855215a94da4c5865a8c2865e1119456543953654a892e2b18e7e35a4f9b54b869e7b99ee23548f9a7b54dc732f9eda37195313e6c69e7b984460ef924a54a99de39f8e8a07081da54d95326f99ed298ea10e3964d8b11b94da091952e3258a12280869e1579316111952a3628f9a5438ac67db8d567dc4f9b03da296042839a13883c1362d52e492844615793160ef8b1e86687334ec831651542473258c9a287869e36299da361a5de25095262b09316543824653394ee53a84fe07d84460ef924a871952a21780da1cc8f9a544998e66499b60fa83ee65187be67f598f17193b153ac69e53a42473258c9a1a7a5de4c58d8699f83b61a78c9a32599da549a5de4c582061218d8a) (ReplayFast.packedGroup 6 0x5d05027610a6ce5d2a6e23d98fca22288961a3902615c97be0a2a525409c68e40966e3222a6e20d8807a01a98525d286ee9c1e65261066e32228a62295985261986ee5d2a6cf0ff98419a1c0b210b837999ec486123a59e60d667799497f20fd97d5994c4020f9986598cd7c20a59705239c8e223964af01784be0a5a4ae0d8661b26f87dd97bca9a91b8bcb94d8bc9968c1e23c14f271fba46e3e08f26064658f31f8881961c8229ae881593bc9fa27f8bf173fcd4e73f647700d80420675cff91d951a39c9645597d65e216929170fc90e39588211e2c71e1e2481727588f620589a1546e4763a08e7a5b34dcf04d819d148cdce70f852270d84c272444ab54684aa73f5f1f00b803a067551b7c7951970fcdce14884b212e9c3d939c41e921649b12f9c4d907cb423948bf18efc05607480e18c9db3a74684067dd631f3b58ed235c8e19648c1ea08f52bb4ae934649f832a50152bb648a6324bc5257495817e4ae62e32f9a269688c72668862df048881203081a5726cea699454475119c99532ce8e53262db018a5ed8a6c06298662633aea2e188ac05692641b326e81b1851ceba8514f5718c8f55882c26e99e4ddb3518dd91e1ca521e161f734ba6757a3cec27a3586b22598692f3ca622f34bd72cba6cd1dec77a2f5618339ca1f57f4c6b27f457f75fd81a11b5c9be1b557775dd81a1436e2da4364cfb2718cf9842c9c6882439784b83954d6c926842427b3a28279479d1e64d6586b23f9869847ce8e8a6607f271a5857f4e58e0685fc726aa11d2f3c07a1b140cb8c7839a0328bcd734ca0e0e65c570a580e56fcc94a3b65be302586ee1f2a3be8af5a7f107843277a59078c9957d616d2ca0ca9435602d2c24dc832a50b57e3497a6864f148bb26f88b95dac9de26888fe0c0541727f9415469d75646951af34d8ec9469c3060b283d144fdfd27f18d5a7c250270a485710c8d026602832250150274e697e25254f53252a251359dbe247341a30689191300e4ee08e88c5259c6aa009804a24e89be826a70626f976906cc5e696841a306881b2471472f2768d6506ccc0246b91be616914e06c91ce17389ba368913e0af8c0246f8f5206891ae272872e46d982e46a883e25999051cbd14e06c91ce44f8c0246f8f5206891ae2498cae12b857a07d90f64099a7e5eea41e469a2621cb5be332b91b506ccc0246f8f5245c9be246f91ae288804228580363aaa63a4568bf645a81b22ee818a70a5be3453913e2888c0246f81a246b8a162fb91d62ec9a7e93997ba1719f6969fd12e0c58d8a456585b2ee9169300cc0244f4d6798e9859300d17228a804a44b97a269f91d635984824628c029c54d675e88d6645c5a7f01080363ad9a7d6efc6628725a7f19881a69b84d67196a71514de07e14d8d6563dce869c2582f26f982d5aec88e1ab893e5ae585b36aa2dd5e9c2c288a4c0346b8a220108a1600d82460618bbe30081a60e697a5068c1a244fd13e44b57b7153845271541a344b91725e8a0ae0128a2a068850212091ae288804228580369c582460e681a630081865e98bbe47557a76f89bf21429bbd5e8d7a245657935e49a7d546dcfe5469cd212a551b73f84ba12a51739c391a1068e70e468894a46b8a2222386ae0108a1600d918a5ae975e34da1829c681a20f68c02546887e9079171546c10a2c697b545cd8f65e9985a45c842a546671b3b1a2819c5c04200d826606983099c4ceb239957875e797859c3d14e0cc912d9c2c60e3698bb238c670733c8239230ccf224f88c1860cd36277827e8604983263898224657db25e97d99c0d536181961591dd6d291d96499bfc9c282652af056814e4ab5b1f6c78d5e6e166fb34d8d463b566f71fda09d297c4c229765fb076872a000618f2b689468634c433398c41059c122059a3a9845c232845614785186aa913614724ea14527bc3422a689ed918e46271a829a65f64630a4828e677447b63284798c1c9c64344fbf18c8d263efa0392facbea84e627f268879a88060a334da27d81bc01a0dc4fbf3ef825a114a06d230c232230503708ca0a11fce05a40d8bb221387f185ec266042a015641d0e66414e373498e35412c202412608f199a4613f6e08e8d54f573498da685e8fda38e452b3698632349a0da83d910638e8fe63d58fde3ee8452097a5fa91b8529110c53e0dd84417fec9c68c1426b09a82ad2b7cd322b78d913eccfb27fe66f30ed84f53bdcdae3bda36d9bbca123528f5a14e66eb270893a338a0c5136ccb615484d9844c062844428700d804a0a1a1819b9c65e15061479138ce22709cae85166e30c28306245899e8dd66df3f78fba14762df010804a0b3a2dd9b6c86a8a866d70c592bd81ec60281e495b2708daa25666d3332a0759b3ca663118b919b2c0aa1c980e29b1e392278418f10680b206b818e3c98f819b0cb2e31490dd9afcb2e3148b959aec2f604ca5e397881a9855c7b285566b71ec816d707ca9602c841a70766b30a5805a03966af)))) (q (q (q (ReplayFast.packedGroup 6 0x51940cb66980c9182c49272545ab2a1a0a90c9c32616a85da1828e8e159938a7b2460b16a832618291ee1a68db626798d211d93f252193dd1a6cdb626798d211d85da36e8d9a1a6931e8728e5254b960e573a3e6152a0da7a894fa9b7531f19f931e79e832e4cf84524cc469b17689ba36686994e2ce467b951ef0c985aa1768d9a83f89ba47b869b3a385661a651ef182a0fe0c694bd182c5aa176867e36d860a4e293ee0c891ee538847681e93d947bd14e452867e0c88e4647b86694e2c60a4fb8db626798d211d860a16a94864f6460b4e282e618286154e2c31a18294814c8d75e47b46170cc926d182c5aa1768db6267860a63484760cb861681ea1ca4cb46170cc8db626798d211d85da39186167aa869679e461726798d282d460b16a867e0c89156456860a5388e4647b460b176867e36d847651b866a81e43272678616634832619f83210c9c32617f8616538860a26798d216a938a26e899e634826e3518db636a8d9a25d948a84790f6414a14e51f946a3de8539182c99e18598d216a85da36a8db625d860a4c88f7a818946a34394b21a29ee151ac93e432532318585fe687457b26e82be8498579185c5fe185860616a85da36d847681e94d9185c61618494ed185c61617f93ca51a956e0cb932155bc99e87254e336d894a0a9c26e6878f7a0a945ab53885aa55b55df3948e427ce556f36a956d566c41a10a9d9555bc31a53055079488b9916ac5aa36a961116ad4e236d899e634847636a85aa5418452574550726798d236a9506574551b3918301541cdba36a8d9a15286028369e963f78e523ee9ea2147953253ec4361079bda4249dd5538cdaa50d51ef36d8dba2c1a17d16ac5aa47b54d717985b64ef549322596d9521c54a16d947b1149e79516c02a7345453224888a37e8d05513d88e37e84fd4d2d34a63f544b5f2991222798e94d2d91235698a14c4cdd2642530f15d92ab3f28f7d466cb2e29d8dfa2e4516395a8acd290c8fe23882ad1b0c88a23d88e21d787621eca2590ddd1625bd83765f586c262b97be016839e0ed980660e985e02b8a9629098521c99c563c18a4e0e18502142851660d4a4302b83765f598ae5ef805a2228682830871212184e6715a5a260d46c345883765f5888a23d88fa23898761b0839e0ed980660e985e3638a42356919a89686821d887ae1ec9842619840a5d2519b6178a965bd80ae0dd97d623d88e2614875e01887262b4907a4228a4e3c48386039854e142956e13898351b0d83a45896f65ef805a0dd97d622282960e783b6601985e02b8a962908d5a1b098521a087124aa51630dd83b25f550272928baf2a58acd115ca9e11543770dd98392eadcfe54696411a3c7268b64457224888e299a2cd0ddd0260dd98060d48892223845661b8ab20e996f6017868e19fa7062cb8a3628e8a6629d836261798763d98d5a3f2829a160468f610868e0dd9806115986e0e996f62ac8352224888e23d88fa238a7062cb8a362998a7629e985e61d8d8e614875e356872658849f73148b2e2fd445711589f60dd98060e983aa6178a925168c1a54f9855115c9f611582e6610837660188fe238869e61282ea5e383a65bd82ae40b829a048974a0b681ce47749f70dd98060ea987a610869211582e6409985e2928a923578c162b290863f29741115cba66108376601898e23e88e24c483aa617845661e8e5a36486923578c165b78446595445723d898a2e98456208931226388fa27d8e6a1a7953d27dc37660188f626288220e9953e5bd8992263898a23f896e238869e0ab976a0a6930d115d0260dd98060e983aa5bd985e0178a4a2a4a63e3db9066115966661e44570dd98060ea985e40983a65bd805e98f8f6e4198f5e2a48a4a4c48ba6610833e264898e26288fa23f896e238945a0ab868e0a684561a78e6a5da930d115ca922e9898e224889623e934a39a8bae53e91625138baa27d8666535848211594e12ebcba623e898e39a88922258bae2ee919a52489f6199959a12095de115c45660d534b2a4950658b8bba5938ace31f872a61553135128ba66108376601898a23d88fe238945261e947a2088c7e1a383a65bd82ae0a693122ed934951ed44a0dd980699e985e2a4947a5218bb20e9945b2929842409888a5165487610868e53e547b99e985e2a48a4a61090260dd98062228bb60e9945b5bd805e98f8f6e4198aca2b38d5a1c4872a1c9987661598528ac87ae9945453610869239b837660188fa23883aa6178d923579641512d0260dd9806512984a1a7987a0ea985e2928d5e2a48c162b2907e0e98f6288f96f5512cba6610899223f85fe389987a0c0944a18e947a5148bb25168c6a994547b6108376601898a23d883240b81220ff9749512cba626288f65128bbe2ed947a5218c7e208667b0dd83aa601586b0a6a229409c89212184be12397be3de98350ddc376409848661aa679409c8922259026140850a12098359b3c7be220574361e88fa238985e3648d5e) (ReplayFast.packedGroup 6 0x1478db68e88f5a36e83064248eb22ba825236a8d0e090980a5f8849a96c8a7e2d89ddd24cc93203242c37ce82c27aa4b3f8aa80168ea4aeb11180c91a6c04a00986aa30043270c482ef0c591f10b0c592789427b0ca922d094ce4603282523ad89762679bbe17082561478db636a82c207d820a09e832651a8d0e4c896ae197a01a32c95261a692bd09ec9762679bbe36d8daa456915652b827a51a42c309480ca2679bbe17082561478db60bb915a455827a3ad899e6ef94be2ba82c251b4aeb32c899e6ef8d9a154901e3e88fd6836859f18a94550bbc252032825614785c21738d9a0bb98fa0c592c60c9ceb634ba2810bbc0ca0948eb60b082560a9c31649a4253032825614785c236d8dba3668e460c990463ac97fa60c894a32982a611d82ee09491823e991864628b05094c94a0a98db611d82ee3aca1f636a97fa329983225d8dba366825207da5da0a786aa02283ba16791862c1459f07d85ce0af89ba114862e0b4859e3f590e63798c2a70ea1566bd42ef60c899e6ef8db636e915a4558b05094d7fa3298eb287d894a60c8d2e0af8db62658d9a26389da3e991864628e662baa0aa2cf85fe56b94da85b8aa609497a656f883205e82ee3d3a0f68d14fa717382be26e845218b859e3f78fe63f58fa63d190e613782e21018de5411c51e09585c20328e460c989762679bbe36d8daa36690460a984764c7946a43c8e8a4ccd4be0c592c543cc1f617382be26e90f28f995ce52f862e1678fd6439a51143cc9ba32c933243c8fa64d4946e154901d4d4c3168e792694c7cd0e4c88cba082931e3a284ad4c7c5ce8f99ea5411c99e6ef89ba366891e24f931e4c88cba082a04a22a8e8a411a3e657394be3f5862e99253235aba4da52b531f24f891e23c88ee17382be26e865e14e931e1138e6e81296ae52b8cb2377863654943272679bbe36693220c9865e0a9931e247893e39ba04a5aa532346e91be36d8dba4e2518307d829e71e83ba393dd021249ce5391c256032899e6ef94660c5925d0c9d6c2572a39e52e40cb095851e1708db64fc93520328326140847639185ce1149e9618a8502267a1ca511432739380ca39193f20c994e256740cb39393f20c980ca460932256740cb4d48e4e4fc825614785c2173832636d850211d947a2528d2e0998502267a1ca36e898e2768e52032547b14785c236d850211d93520c9949619aa3694c8c9da4c853f351e832626793f151fc392150547b36d850211d825614785c24d48326173825a4d14e4f0c9955e51e8e4e0c98db6267847614093f151ece4e095851e17085ce0c9899e4fc84520969e7a154934d4d0c20a07f93414fcc322634959d4cfc01a87b4e4f4cf897636a8db651a8f7a24f9352095851e170832613285ce36e899e26389da09998d28728e5239380cb032959e53f84527a894fa75c533f4d48daa095851e17085ce0c98db6267955a34384ca63484764cf9ea54d4c326557533f114959d4ccce8a84845c30c995e609585c2428c32a49b45c34ce899e17049571ab81a291d8be220c493319886a1170dbbe153d4820c5926d095c2564fb427b4289831095c99e4cc82566ef8db609e93c61478dba1539832453914a2c1454f50c93524e6425709592f109ec2564bc93321978d464f1851e36d89964c7826e0a994e239b8e4214e88ea251893e3de829e035854e50c94265039fc643c827a20d8846208941d153d332197931e3ad942d0b0c65e4c742a736d865e0a942574f1851e0c982564fa85c20a28db6267832263496ea4f342574f1851e36d93ee170825611d93da096c54e51e42570958eb219786a1095d3c64cc8256111942d095d3b209594324fb851e2678d9a3a2825a63493d9096c5c215a89320968452348862a43a895684042574cc851e36d8daa50c939a4fb856a095a39e17093da4fc8d0a29a8a760b0942e3a2933e51f431f0c7921151fc65e5779eee7bc8c0a7bd42c34fb82c23ada5624ec8be218d941e06282ee9978f4d4fcd33250c939a15a851e4fb94328e793da1978cb27be933f18d93b14ccc3265014207081940147bc99e25d83028e888f28f24e6736d8e6660ca1f62cf469b7c78636705451f36a943626793324cf9bbe4cc933e099899e546869a0c98daa57b85be4cc933e09991ee36d8dba366898e276a08e11d95a61149ea24fc85fe39382b254094fa3f79d723ee80ca147894a15496514fcd33e55b93314cfd33e36a93df0c592c94e2cb0660c533f36a94c14ccd33e4cc8daa0c494c14cfd3321a6832636a933e57b85be36a95ee36d899e6348476569a5ba51e533f1a691ee4cc8daa2678d9a198a71258496ce16f82be15a98d20c09532574825218a8452348a1014cccdaa4de531f882a01a68781ea0e9829d47bce42394832636a86a2591469b36a95810c9cdaa0c9958247b8326535931e4cc869a267a1ca0998dba2678e460bf90927ae9e254ccc3264f1531f3a38e920c991ee55ea5be55f51ef0c9931a0c9a6891a6c31a)) (q (ReplayFast.packedGroup 6 0x581942617389ba39c82be5aa8e765ada0ae5fe94ae5498ca618d8da23794e7316994265ab8e725ac8fb65ad8e7e11196a93edc9c639b960646d91b298ea0e236a94ae571952617183ca3ed957292f96223849ace2de9de63358a363579fe27854e7360e85a639b91b246d96ae39c96b6429a6d65094cef3618d2a34548672199ffa72b95dd169d60633b85a650996aa5ad82be6178ec23b196b25ab85ce615585f1a882464af85c60f2814e789915b92c9b4133bc5a65aa983a3ad8ced429e61252b4fd7509a63a6144cef50991b646ca61261445a750985c660e8cee5ab85a657190a65ad8fd652b862e54983ca55096b22718eaa45655430af89ba3fa4fd75ab85a6571a63a5ac8da296490e63f5954254950a716990a657145a70af85c609b985e5ad8d46197a0e214e96b21138da296490e63f585a60f29525617c2be171985734794fa54958539b594ad33bd83a50985c633b95c642996b63ac95260f29e268d98b4a89950a70af85c651a952533bd42646d91b233b96b6369978a818a1c25ac808296490a643994ae3f5863e8b595254dbe37a4db584b929a21d611d1b646c863a0c594ae040966a610c85e435583b4af936e0ca9425182dee6725860a13196627e2578b8708ebe970546b34994f9456d6227894cef2528b025e28ced2b7dfee3d480822528ade27789c65e1915a982824a01182c68318afa337946960dd0ce8154feb9448fea99356a72718daa857554318aa2d5456cb8661f510303291012bfcafe86aa0768814cef197894a3ac8cee4564b832dd8b8152dc86e042a5cd51dc83206853433af8ce68528ebe34d8ce69a352eb3afa5e5375ceae86f9159149c5263759d121029a91375c4021019b31149db8274e83fe7d9425f3678d26097864a8149106442a04e3ee8dd6378a5a6149481720596a62ee9541205cbb651d410f03188f6268881652d40330088032252894204342074d082064ba580769a9c8a0fe9c4d5f5db427df97bf0fe9e255edd43a39e94355e9dde61069be55e3d5363a0952d5d2c88a8eea201182d74a12286095d2deaa12d9c655d0e3328d58cbd5bdc0ae2a5a3955bac8ea23b8abd5b6c0629b256671ab86b220881a1595c12a3e3a032385564f71c946e5208632531562f16e85ea4fb562338b8b4a385555b2988875272d55a8f0945618e94c503ac9ca03a55df2658bde43355bf222a4f156bc0220118249569c20a956a14d2bec94a2b79a262bea5dd55bc32a4b3535b0829359556e3c2520535b32d93594fcc93e5354e0f4fc8e0d0a3d55a0a3829266c555b65e829a71244d301fa6a2134551b0af94f9540c3d25d5813e0bf54fb36983ca18ea5468bb54e302183ba8d58d85535c9c28308fda9bf54b387183d227fa06d494c56a49443a352c83a214c8ba252254b334d8d863648ba223ca669522cd36852854151ec1ee0b350bf069a3aa1dd8791311cb2e31190bd51ccb8605b507700781ee41d4e4f71e8e4e710546b1dca225511c03a00781614fcc01a8f8538b2a18b094d4c94a8325323197a2094c7cd2e8ab52ff023904547bcf1288a518b08c829d3b7ca123b74c3b42a8c39461cd9e61189d1460deca741918213084be7cd84ea71f51837b29d061239e95377c2be377515b34b80ca397515780e85ce80f513b099a60e8724de79938b623f590e63794c9b11da5fe326a5dd43ccdaa3a88e15432e3f20a75047090992213d50337809e063549df5407c94234b8eae86d4b4323e8b4282c4fe72c18d853e9c0b62048f4f04d81a53bbce6a3168e5d394c3b21eb8e51399c4860924e531a083b61d84e470fa83f25f94d0327ea4a9328c41e2584adb3318ca129bc9c61f74963015a4fd257c93a1ba48b709185c11cec9be43446df2a78b2e2fc8e56394a45e29b86de0be80be89181322688e1e90ea4511b7ca6e1ce891a2c7893a1ba86de89182f638740bf02f8eed1e4c9c61f545c353f924a0cc93b1126e0162b68b1d09dc95e25890321e4425b2e69fc9095cd0222d425367b99b616499d5032c0ca0968252197a12d094c25a45d8252096a54a09585c244e835a07f97b6461425b12680ca09d865e096451f4378b9229f84a9096cdb611d8252095851e17085ce5f8825a0bbc2ee4c0425b096a381342cd5a30295892bac5223de84a91a6c31252e427712680ca09d94720328daa2ba8dba4378ca68718252095851e17085ce0af89ba36da3ae43d8f461a88eb28d48d0e342979229a814a05b980a5f882e22d881fe07d9f660bb99be4bf4277126825236d869a35182760e789323de8c0314897e124cc4aa5f8469b36e80ca8718252095851e17085ce36d84761a88eb28c597e232c84aa0e78c01126c2520328db636a899e19889323908e3e3ac83028e889123d6869a8ad91ee09097e212683b60e78abd300dea67669f365349e211a6c0ca198893236da3a236e899e0c190920c088f23ac825236a8976300869a43291ee82a823a8d48a760239791300c99e032893219885c2) (ReplayFast.packedGroup 6 0x1e14dd70939401360c93e3ed4bdb025a1551dec86a1de4bd32f68bd22f881a228d4ccb012a60114dce8e14d490b24299d930ec9d63e640ef18c80ed183c60e9c0418f047818d2c0cef632f4aff10a99292bdc99a9ae492b24a904d256dd726f684367a848c318094c9200dc860b49b311ffc90e34fa1fd1dac7ee10da5ed00bc33200b46f32ef87fd095c25628d402f00b92c5186c9d6352a555175cd4609f866694b8afd0ebdc9a31b977506ccea625640eb1ab86b251d40bb7b79de610a9be500bc3ae03a89ce426894a0cc89de09992be222802e449912e492862249b82be36985d649a8d36818a1c2246a6ea08b822202e86f23ec819a01389ba39e92b20b29c6e0bf910605ea3aa04ea04e20090b606c92a220d8b5698645d736982be1888332230925e175912e44980ee39ea2863ec402f230888a277894a0cc92ce449912e34b8dd64408c3a1868be22f6802d186ceae8298eae34b8af633c8cca81d91010ebc0ea0cc867e27392be132888a252833227782661868d8234d8b025d7a062870891a08b822243886f2066804e4ac924a18392c249b82ca63d8e8636982fe441876a05e83ae4a890b63eca2122119291360c61a230833249a92c249785d63fe9249186c9de222894a0cc861a34d8b025d7a062870822e08890e24b3804e0b298d1186c26623083324b3926a497a072186a09249b94863ec4ceb26e8ddd158c5625524c3b34b8eae440901e2bda6d1230c94a33c823240d88c20a79ff230e4af724e8cea2bd8d813edc22e22e4fab987a00d3c0e38e4c64e736f984367b74c633ea961130ee44236348cf20981a11d2d6160f29535186c93a338a169179c7f62e4454b23c82fd098e05a87640eb03a88cd08ac9463ff40eb4268e7209889ce03a83324b3822a3aea65619f861a326866e82d926a497854a79f45b305692a108aceba252a18643540eb09880ea0cc92ca3ed860e179925d03ac3324b28f02273926e36982be18385b2099894a2778e7209889ae2268e7a731a07289481f608a90d634d8b025d7924a06692b271b91063cea04e03a82e240390da4a8814a329874a318419b09989de8ae819a30e804d435c26681c822a252a252731867e19b830a67080b644b91260134c6334d894a3189351429c9920c34f030988fb5000c9e28e48001183c62218394ed1e6c79a05b4e7339c8f01426c67e1324ffb1888e863fe5063497926a8e3926d3fed8f21528ff939cc2620cc92ce3a1924a1888e7249b4fd700a839939ccda63f54e0b2718e09186c61a18392610ebe1c209b8d36183a0f6813a64a403844e329853e0eb8d8d30ece7202e47f32138bb21fc8c393fac3324924fb70cc92cd3ecc3324b24fab8e39581179ce7a17989ae32ea0428bc4fa38c688a9234e47e5b18e7a5b248cf0cc92c5098c33209892c51c3cd4619988d23bb432f35186665654263233a5be0cb402f11c802e098870d0cbc3320cb4f574c6854a4cb49571ac8955375ceae34b827e199a52e8238dd62f881a10cbc32e47c4f4382aa265233c8ce3c0c3324b04e9f2f981a9233c9ce19f8e9e132894a34b8266233866668785420ea83a636384ea0a748cf252867e26b83327a4926e49a820a175854a2338ca632ea16a4b2451b79e9d7a1469ec93a7c9ce19f84ca53789ae3a7833249a92ca49b8e920af86023fa92493a7c6666878d2e09985423a784ea0e982a93a7cd2e150894a0ea8d8d16cc5b2179961139cc9920bf48cf114909a3ea8fa223388ca3ec4de77638c2276449cf19f92b920fd60a57d8846580419b8ae819a013476b1da883e26d8bb627382be8878da637947ff06187fd38ec6660c24c43093963130dc6f63c0424f093942514ecd3e14e424f111824d096d75e44e424f5aa960660e985209396864af885a096a63a3108e6e5ad8da639f96ae46c91b64ba913a57185fe0918d262ed8e3a3d5910e55c90ae61f8c3685d4c432168e9e39c92ea571a38e80e957244390ae3104e733a7885a09996ae39c95c618c95264359e8659a4e736119525096c24e5a192be60e985239c8fb6093983a5a192be21681520969fee07d96b20af89b61738b5e3d082e1096ce225a192be2168eca5ac91b246d8b5e455825a57181022204e7339c885a05482be26d96b65ac91b246d9bbe1738b5e0b182ca3d082e207d90c93f5e46a8874fb739d96b13a7e63a5ad4e7339c96ae3a296b139ce0ae5ad4de7441910e418903e93d4803273876a2ef9c6e44188024434adf8d388792b6c65a4d045a725c8996384452b032a19d093c5a639b983a50991b646c867e5818e72353894a09396b25e295c62a895722b696aa3a78ade3f5911652b96b627c85292b6ce6e5e295c658191b246d894a2a895723268ada5ad8f562ed95252b6c9c639b91b236a8d2e89a983287d8ada54490f12a8c9c6339987e2e28aa1093d83a39c85a639b960650991b646c8de699595c696f96b69b5863252b913a7fb82464af81f617389ba0af824e9934de7169983a))) (q (q (ReplayFast.packedGroup 6 0x18f846a2528de109dc0ee16c82620c38332367827619380ee16c816e09884de15ecf4a0cc44df0cc8d9e15e94a251ba0e6439a05a137a0cd15ec30e0cc82665408b5e8ff9ad509dc33236780ee27a85b205b82620c3857a378946609d922d378c26e196a3a20c2a4d26d097563b28c6a33ac39e5e4427752f94a22daa0e643d8f46414a14e8c2824e527a11a21581f609da55115ec2620cc8e2a3d240ef098830e0cc857a25280ee4b28f3a18fd1ca473945211a40ef098830e15e833203b8de2097a65a49b92c218f9542492425f49789ba49aa0f209791062d8a04e4b08cea3b18ca689e4de30c580ef098857a252830e03b912644b922e514934103bc57a098830e0cc8de203b8f4b5528d263c0d55654694cd378c14e367864f81881f609689ba996948252e82be849a59103bc14e26e80ee093820a378a2f243990f6232a05a3d1a1da0b885fe0ada1ca137946d03bc14e36089be0ee864e52080ee51b464f25282663fa9fee6a29b02824848e6bd457b0cc857a4b1925e4b28d4a3c0864e4924f03098830e15e925e4b183324b28cb233a90f6414a14e093893e44b912648b945238a457b0cc857a5b38d1e3c04f3b0c594c13c0d612546953115ec2620c5833215e957e34795560afa662533457b26e814e0c3833238a8f020938cba082857a407960d3c0c14e24f982e84681f63c094be47094513c0cd4a32c85fe15ea12e514948138ac30e0cc91863528b5e3ce94d9137c64651543bb24fa0c23f6a6a9098d1f20c5830e4c082620ee84de4dd42630988f01137d2ea3c043bb0cc8d1e435430f0c3816e00b9626056955e0ee8e2a58c8f4a59084de6d0a5ca9328eba6cd8b6658f4e2b0ee802e4d1830e24f94d6137c16e00b9626056955e6a29b0212384be1309af669a84ea13743bb0c3816e00b962605696462da9b429289b350c3c4ca0c38e2a00b955e58c820a49f814e0ee802e557963249f814e3d28fde5904f4b08289ae00ba14e4158f4a0b882be57943bb6d083ba7254e2b00b9346360893e0c3826649f8fea0538e2a6d08fdf3ae844938ac02e0cc9642347802e579951a53f430f132833200b9646367955e0c396328bc8de22328922439961e8168e2a2e9a56658a8bbe53f430f26f802e4d18d8224f82660cc927e053830e3b38ed21b583723fa8fde07681ca6519a5203c8c6a95f8f4e5e44feb27790228aaa5193f7cc7e6cb430f00b927e05389be360893e2228266277964655791a24679b4240881628aa899e04a830e78985fe35296421b5837274883ee7df85e61fda0b28a04fbb0539b353ebcfae4e08b6a4d74faf2d88b664d8474b745848e7a7459707aa3dd03bc2be03b44df00b816e6cf814e0569275113dd1a6ce83ea78743330cc83164b343bb511a3dd0ccd58600b94c64df964a09996160cc9fee096a09257583ba1d295021148ebe778433300b964a531937e58582be09991d647496d20cc824e26b820a3fa8cb6853865a0409452415830a8e8a6ee925967a3eb8f4a11197561138f5a59884de0b896ca28083ea2b18b1e79743335b4937e00b964a53191d2475893e51495d6154961611482661d2950254d862a1658fde3ee9ff60cca0927745453099a105500d8ae748538f0c5934341892cd498c69e7b951ef18e9249110c28a1104f970a297e13cec63a1919591110c24e090820272542b336982be887863a2ed91064438f3a83d8f960b882b206e844e11051b351ba38e52051875b4960e55fa38e57347ff21a87fe8dc4ffb2ef88420619d413fad61656195d613696d1378ccba33ac9ba683425b196a12e2778259098c02e4d1937e4ce937a4c693024c5863a098827e1968d4a093937624ea66a113a64a33aa0f63299106832a21e3b19371098e2f27f188ca09890e52d7cd9e26ea38e520918e46494ee09986468339106443a04e40f9a0e3788ca632c8cba583824e7fb8f52088822e4188fea5828b5e57f86ca57d86f2580a2ba8fb4feb3b1a2790eed4c65b5961656195d647491d654d845218a8cea3298cb25b49fee3d4913a824869e36183ba4444f034df932e3c09339352ccb226e9185318c5523fe4617352947d0ccc93e8c0431b7859f2a1059d8d00bc3320c6802e48b45df2718b867fea56695fa28a386446b31895d100bd1b23fa85de00b8d1e3a0951a18541f3087846a07c51b70b2830d46cd1b227343830e0a5362f151b30cc867e4b3844a09995021c38332492926e0f285de00b926a1569de5466c16e6b4515700fa405445cd5a6d345b305385b1408c16e26f9021440d1ee3da50f33a58e8e5b1425736e89765ae893e08c8255403c01a40350e3367a591435d316546933942dd3261ae9329426cac28bf504f0efa25140dc9ee3e1501f2498cae3e8500f1dda21930dc84e2b18c353ffcb821f44ffb26b820a835453726a853503bcda603b4fb759998953eccebe5a94f9b351a6e5078c4920784aff3068afd234c8d24e34ef729d9451312cc4a4664ddf139a1e51e1c062) (ReplayFast.packedGroup 5 0x8280ee0a281fe725933e0ac808e11082390acdb420cca4ca74883ea0ac44435d081ea92343337df8cbe10194010adc20a0ad958600b955e3af957e3478f010c4cb666cd42e33e580ed0adc0ee08282b60a2933e88392ba3af869e0ca82764b182e215a83e2932830f6c09cea0fa9de50b8c0ee0a2933e883a3a208e809a0f497910adc28a4ae8ebe07f9c6a15aa399097dcea1019ed9082c0ee097820a0ad84420a2925e0539b4205b82e209899bd0b8d25e0a2956a0369a0a0aec07e87a81610adde92082c0ee0a2825e07f9c964cf82428839b4205385b24b3820a1b5a5ae74884060fa9f7e0acc3e2789425f03b825e3e5427b09e96c62d9968d09ecb622da9689097c2b203b825e093832a09e425f0ac80ee07f828a0978ec624e832a09d985a60292ce26e8d9e2d8a5b6439a05a0ad82ba6a58e3234985fe8e0a3a209fa06699a84ea8f242bb2ed92490adc9de449912e24e8ec62229c8a2e689be1b588ba1798b920b2847e1a7a1de99a90610acc0ee0a292b909ed85a4b38d9e24a42770c48279097c25e03b42634cfa20d097c32a55b820b61690fe4b141031a7a5c503bc0ee0c38102098978a08241030cc81024b1926e347825d040c316040425f5469249082d38e040c0ee098830e040978a03b830e0408ebe098833215e91b20998f524d08c9a13494e20539afe6c8848e6a74103098830e0cc810209782ba09b85b205b8446196830a5d5820a7ae9ad5082e06a0ad865a84b816e08292c644b92a251495a624f824d082c65a81a82b684b827651488ee24f820a09342772818a2246f91aa2e58b663ee425f04085b205b830e0cc825e55295560af863251a82466c9425f16c816e461833209d85526c04103098830e0cc825e0ac92c6449925e44b922e3479452040844624f92924b0824e2b189ae4d642b30c3826209783320ac82bb52f8d1e520951a51542b309b8446196a06a8e8830a934a6ee84b82b65d582ba0938cca514810223ba4963d68a022c7820a55a957e55e8ac67ae9e15082c9ae053826e08282e23cfa046853960e5b082b254b42bb09b893e8fa425f0cc90620cc8f4a0cc814e46c82620c383324618d1e0978277347959254694d9097c2663188552093893e3608fea6c040ef098830e0cc80ee09d93de0ae8d9e11a831649792a2097a0e681890f607d8f46954446b36782ba0c592c649792a2352a0e619295a643d926a0938f4684681f68f6427703b85b205b82620c3833209d94c2)) (ReplayFast.packedGroup 1 0x27709d82ed0adde6a7af9faa5349dc10acca022878b9107fd5e257a8cae57b40ef0b882b6))))
set_option maxRecDepth 524288 in
private def tab0 : List (Nat × Nat) := [(0,2165675696026820617),(4,7009925527627107332),(11,33309),(12,33477183113),(27,923708835992394799626),(46,8385581942861871),(47,25675243146),(50,66975412),(51,14321487269511),(58,62490254),(59,17478939867165),(61,52769415),(64,17137103892121),(67,8811378326189199),(80,104107),(81,14247790450827),(89,27702402701),(91,104589),(92,27425327757),(93,9024618899032796),(99,3591766132924431),(102,595813447149213152348541572),(104,105667),(106,54082703),(107,20217227660815),(108,8989433312674978),(120,13690644608068105),(124,12599999410835),(127,4548368742997065786),(129,7472301440264725),(130,8954172011477021),(131,4973807084423358980),(133,14315832778760),(134,62215847),(137,3843905110712587398),(138,32400839321),(144,28501422229),(145,50691630),(147,55673428),(148,3429010235613804040),(149,1206522887104516811211929),(150,17137101782681),(151,16239823974413),(152,24199113357),(154,29031207047),(156,1922197201079376878724),(157,41496605),(158,33885886573),(160,6838365632402564),(161,4439367833563511960),(163,11702210941977),(167,40183944),(168,28360124552),(169,24441798173),(170,17131724417160),(172,33886691565),(173,1154437566772418608425068),(174,26883463817),(176,4618383304041723963),(191,21381065870),(192,25543128214),(193,25543128206),(194,25543126158),(195,11704359483448),(196,8313147726526476),(198,4186037189515180079),(199,8140825),(200,50412696),(201,39861789),(203,34273578143),(204,4620603902394398733),(209,10492234943714826),(210,3842321375841801),(216,20079522630148),(220,30648912516),(221,55399466),(222,20210785996294),(223,20217230548007),(224,1164166402040032415238),(225,20217230544390),(226,10351222040579590),(227,33067462279),(229,1144975072032787807147140),(230,30917873286),(232,17625656159909),(235,17557486951074),(238,15146920528537),(243,14661582138504),(244,87690),(245,61429415),(246,61429386),(247,43326090),(248,62215818),(271,13483181986305038),(275,8385584916651068),(277,16455825729186),(279,201515),(280,10774465837557287),(281,32125834919),(284,24474904210),(285,32528492723),(286,2356290586102069290642),(288,32528492178),(294,4331669437093850248),(295,50412574),(296,9023997977327673),(297,98335),(298,32795871285),(299,2310249382205471252),(306,98462),(308,21380012681),(309,2217904083270107237518),(310,4263158111562269),(314,64317077),(324,10809857173384244),(325,32931145381),(326,6697285059637303),(327,8882986311836725),(328,32792193077),(329,16248978085992),(330,17626462252724),(332,25549431974),(333,2256065243031828024),(334,16724382278806),(338,29167006862),(339,41448477),(344,6415933965102105),(347,12527377613369),(357,14592735259277),(358,32935873173),(359,10866148535838),(360,5660817894048289821),(361,34426185931),(362,4602519764505021090),(364,53492237),(368,98350),(373,4602202830680977055),(375,4566455509314543309),(377,2328621563323759043738),(386,4618029395515308085),(387,66617919),(389,31054196374),(390,8142461599575702),(391,14592735267477),(393,114357),(413,8455124326085150),(416,28506688165),(417,17622161227813),(419,3699591022661129),(422,16513910192665),(429,4331069512433586757),(431,11406618723912196),(432,8177301155289736),(433,11406619798702596),(434,32805067465),(439,581415229148358062456012431),(440,14595962014349),(441,15695473642116),(442,15696547383940),(443,31865277069),(444,11760318273576465),(451,34288791199),(453,17487022119654),(456,27432946341),(459,17557481424577),(460,8390129546748476),(462,8810758510844570),(465,44898948),(466,4257672150975017525),(470,15970888681608),(473,17694790636772),(474,3948291784199695),(478,32408182473),(479,26267917517371),(481,22279761463817),(482,7191366691199497),(484,8915967357323404),(486,54892173),(502,16245767637132),(505,29175148198),(508,2310319204286102545),(509,8354875116201114),(510,7444458926604590606),(511,583790496118499569739580566),(512,8172963624941597),(517,8954175500116591),(520,16383207118022),(521,14321487285390),(522,16383207117966),(523,16383207115918),(524,16383071587470),(527,16520375738938),(537,2365749732124346647714),(541,2003120250418372100),(545,27678515789),(552,11970670340647492),(553,11969020535539732),(554,11970670340647444),(556,8495405637407428),(557,97838),(558,14872049166469),(559,34013014681),(560,4406370307436085),(561,16797136160916),(563,14320815146638),(564,17488632971393),(566,17625670865049),(567,204577),(569,17209454072986),(578,2309813013807095421572),(588,16791758260376),(596,3510866666510282424849),(597,34288797342),(598,4293701089996334127),(599,8776605868591748),(600,1894048284620626441),(601,17139791922840),(602,14045667172928),(607,53549703),(608,17281662946454),(617,12599598592648),(626,66665535),(627,77889),(628,13449243308651070),(632,24755147166280),(635,7335878853892539431),(636,203559),(637,32140283086),(656,55390856),(659,199463),(663,20081805642249),(667,8917891906114700),(668,24474904229),(680,1211263825939120246844066),(693,213845),(694,8918783240268447),(695,8460632641868942),(696,4367979984651125922),(698,16800080283701),(700,8530729728574626),(701,16383202899599),(702,2365749661759223448729),(703,12885122160547343),(704,17626207217392),(705,8777570231616674),(706,30648912525),(719,54075021),(720,1178151740606210692957338),(721,62740109),(722,128683),(723,37031556),(724,8812479994763946),(736,4367980190407951522),(742,33885903564),(744,64317093),(746,17488635068545),(747,12674084652486695),(754,5318195852086909998),(755,22276404709925),(756,8988677405264034),(757,33885641449),(758,31327619725),(759,16592452820682),(761,4602202692574348450),(762,1206541388209891731663522),(766,34154340046),(767,62740111),(768,16791754584212),(780,3396511017660887113801),(781,2310108094159674897),(782,2309813579994122501775),(784,55617600),(785,34154076905),(786,34558303981),(787,16455819415183),(796,34425131207),(802,15696548432516),(805,8527906587098770),(808,1025688344169342310921),(815,34426185964),(816,8847524773337740),(819,4602449116047688857),(822,17212540022453),(826,31720033932),(827,2365731647772771330228),(830,1197068786651004311268002),(832,32274501324),(834,1173363743756462919545396),(835,17350658468020),(836,8742591207155380),(838,16383207119558),(857,17345813475957),(858,8989158440010914),(865,34425137384),(866,52772505),(869,16862759955090),(881,17488603832878),(883,22992723590),(885,28476211228),(886,34426678955),(887,17350658451109),(889,4259572247339235366),(890,1182847721010469317140),(898,1211263736783643927217314),(899,14592729757333),(903,4511953607518947994),(907,121515),(908,13449243308645438),(909,13449243305475127),(910,17548070169742),(913,28362954253),(915,9019453372170293),(916,4277026867214125733),(918,17626477227246),(919,17626477227198),(920,17626478009534),(921,14588565850165),(922,17557085609150),(924,8383646790606375),(935,2356327778596313185423),(951,34155127023),(952,22280833894933),(953,7081983121665035268),(954,4241209726855632538),(955,17557085610686),(956,17349582640293),(957,17694255864531),(958,201485),(959,17349583166180),(964,207625),(966,203625),(968,199439),(969,1025255083533475255302),(971,5640338248188568580),(972,204565),(973,8670639898832007),(976,2365785690349556040866),(979,27693751942),(981,6415945644143128),(982,32527967890),(984,201509),(988,10384339718376452),(990,32527967893),(994,199467),(995,62215821),(996,217901),(998,17549418646678),(999,12389946041485),(1000,605636533943530016765972),(1001,16452051345033),(1002,27698740883),(1003,8882981861120536),(1004,8989434384319157),(1005,4294759441364491396),(1007,4512334934207001),(1010,204601),(1013,30917873291),(1017,4620463727171962018),(1019,201533),(1020,204607),(1021,208751),(1022,1182883606523211701777),(1023,586260312361920717789430946),(1024,8670227179323015),(1026,201541),(1027,3970641080187164811),(1029,207685),(1030,208709),(1032,17209722251917),(1033,12674084645129765),(1034,213837),(1035,22455852682),(1036,4620286970984427562),(1037,5318266220830557223),(1038,8178677569393288),(1039,217935),(1040,13833189533832),(1041,8599577370372740),(1042,2292234987460901401),(1043,31329435289),(1044,219989),(1046,4511953607518925965),(1047,7083676930625537058),(1049,208745),(1050,62235277),(1051,199535),(1052,204673),(1053,2310120247046198598282),(1056,17350644531758),(1059,215929),(1060,61429391),(1062,6637505423354404911),(1064,15219225),(1065,14525352717454),(1067,217969),(1068,3501596492101913732),(1069,1885177189232777915416),(1070,33484826825),(1071,4564975356071714438),(1072,2272956331817457753738),(1073,32930621077),(1074,6836921314649226),(1075,8918925657080994),(1076,8811239547181722),(1078,1796800323162938719647804),(1079,17350254516970),(1080,13378874565255709),(1082,605618015212231006646325),(1083,15147331818117),(1084,17349554270785),(1086,29043274376),(1088,20138031847945),(1092,9023990740877365),(1093,2143249982409978442252),(1094,17143959761079),(1102,8774265772523161),(1103,4620286976086569552),(1109,83597),(1110,17615170861068),(1112,11442631629916232),(1116,100032),(1120,13078728570933),(1122,28635902600),(1126,14041604969484),(1129,49895071),(1131,9059872261660855),(1133,13078080593035),(1145,8458432396960280),(1146,27420274701),(1147,17062196752),(1158,33339535373),(1172,8729648413815312),(1173,17344989511183),(1174,4367733418487251569),(1176,13288528181304),(1177,14043215051277),(1186,2165675699790695942),(1187,16520376848465),(1189,4330500227388940297),(1191,17556950864088),(1193,10986405025310744),(1194,160551),(1195,17482160552461),(1198,98456),(1211,31871062732),(1215,8599577370372749),(1217,62215823),(1218,17209454042763),(1219,10387644708318260),(1220,4403690527253647421),(1223,17626476957897),(1224,17549418646681),(1228,33327476765),(1234,8601235780072044),(1236,17625670315673),(1237,26883437141),(1241,16379169266741),(1242,7472854977292937),(1243,28494047261),(1250,32930613901),(1271,33855389213),(1276,17414663260825),(1285,17350253193396),(1297,75405),(1298,4403831274281687125),(1299,4638442456232577172),(1300,3897949133696745113),(1302,31588961931),(1304,4582916074931772446),(1306,2310315555570867738),(1308,34020383373),(1310,24066471562),(1314,9024343203475110),(1315,34425138377),(1316,55404723),(1318,31733926028),(1322,4546887279372411407),(1324,47273637),(1325,8777497611439257),(1332,12515413874215),(1338,21380013195),(1341,8953340531892270),(1342,2310319541435784730),(1344,44908182),(1345,2328621563735804318860),(1349,14162394358287),(1351,47526533),(1352,20218436406790),(1359,67478208),(1363,8319469927309884),(1366,2002029534883618308),(1368,8883537142995668),(1373,4548370669843311216),(1379,21381067406),(1382,8385296055686671),(1384,13238136269205017),(1387,28501427861),(1391,8918855859934362),(1392,4511425704497862283),(1404,17480549725760),(1416,34426173611),(1419,31285),(1421,33885903591),(1427,34139094079),(1429,17626200888973),(1430,17487022118055),(1431,14045646463560),(1432,32930621074),(1433,62496963),(1440,4830534738981950468),(1455,151309),(1462,2165675695622069769),(1466,16386434642598),(1469,1034912703361480397316),(1478,7859602274427465),(1479,17694254546624),(1480,8811378329066116),(1481,8811378329070221),(1482,17626477194911),(1488,17626190400132),(1490,4511425705306069133),(1493,87695),(1495,17140997254809),(1496,17488096068142),(1498,8811238468959898),(1505,34020367043),(1507,17488066937390),(1508,31720032396),(1509,3067382912750196744),(1511,99981),(1512,99998),(1513,5991109488565799),(1514,14316511238224),(1516,15969947824776),(1517,17488603808284),(1518,17074695013993),(1519,9018898774259725),(1525,9023439905030204),(1526,34426181787),(1528,47263796),(1533,34154317454),(1537,8315214024964116),(1538,62992496),(1546,2310249455769659924),(1548,17556947698329),(1549,2365749379527530087586),(1552,2292093694842002961),(1554,2310319823427231261),(1555,16799270754357),(1558,66123801),(1562,18149596207625),(1564,17626208524469),(1567,17419509793461),(1571,4548370463685167252),(1574,21239725623),(1579,64309909),(1585,31733928997),(1586,8988745981852851),(1588,34273574554),(1592,41756302),(1593,9058697573914277),(1596,13449243306257967),(1601,8953905200300596),(1605,17472093979182),(1607,8736177303349811),(1628,2143576213353649967630),(1632,17487022116011),(1633,16237696440345),(1635,16021038),(1637,14311925762056),(1648,25543126155),(1658,27396173836),(1667,6849983777411741756),(1669,17139119786120),(1670,4548370658686720617),(1672,2180467588098120782405),(1673,4566420599288202402),(1674,29039080084),(1675,2310120247737570400922),(1695,6696727920795175),(1696,12254926936114),(1715,17626208783053),(1722,17625670343397),(1735,4403685648710821900),(1775,17549412349081),(1779,8315216172996622),(1784,4277589541349825160),(1788,9059733204205721),(1798,13449173780693566),(1799,2165675699789909519),(1804,25819951767),(1807,8989016565060799),(1815,16860746704530),(1816,9018898774259749),(1821,8458018987737105),(1824,13491067975685),(1832,22860613667),(1833,12392366370854),(1835,34426178245),(1841,33467740819),(1846,8918790362464949),(1847,13484425798539344),(1848,9018903611103804),(1852,12254117392437),(1854,12531281242258),(1863,9023439911321660),(1874,3970464951765928076),(1911,8316592448919611),(1936,4618382748630674991),(1952,166665),(1953,52769430),(1954,33065617046),(1955,8918236174582453),(1965,65073195),(1966,47212587),(1969,42810511),(1991,41494159),(2025,2199348578586585502270),(2036,54625950),(2041,16524543891627),(2042,8811378329066123),(2043,33461973652),(2046,17418428455620),(2047,33341),(2048,4566173758384342178),(2049,8742592823267527),(2050,8988470416315526),(2052,6597218146119605291),(2053,33460399240),(2055,8495681052187332),(2056,16383207117454),(2057,27836912270),(2058,13483184410630726),(2059,6838846670838916),(2060,65885834),(2061,20217631100425),(2064,1173624136215558388796),(2067,213885),(2069,17626208789197),(2070,211839),(2071,17625670869705),(2072,33468265108),(2073,29712019103),(2074,25952075418),(2076,33460399252),(2079,8918235100058308),(2080,8883330580064436),(2081,4494221511301360290),(2082,4439367835581750919),(2083,17626474049183),(2084,24474904213),(2085,32140284620),(2086,16797136956100),(2087,17349582640361),(2088,17625669546167),(2090,8989294401258658),(2091,17556937457305),(2092,8777913827689634),(2093,24474838544),(2094,17626207205531),(2095,17626478013678),(2096,51734693),(2100,17626207217372),(2103,17626208774837),(2104,34291942071),(2106,8989020060222626),(2107,4620071603609303087),(2108,13449243309403679),(2109,213819),(2110,4185333223974271023),(2114,1197068966794989406087842),(2115,32132906127),(2116,22279223282185),(2117,28635902614),(2122,17419644021429),(2123,49901219),(2124,16797136153241),(2125,17419646132941),(2126,4566279105339288226),(2127,17626208786637),(2128,34291970750),(2129,17419511114402),(2132,17557479561867),(2134,37033097),(2136,26749511816),(2137,17626476964056),(2140,6836922121784452),(2141,17626208522421),(2142,33472986777),(2143,17625667169945),(2144,26267918594670),(2146,166695),(2147,15970888659592),(2148,21247108239),(2149,24474634901),(2150,27019522696),(2152,17487022105231),(2153,8670227180917398),(2154,8989295878964386),(2155,4602590272175834274),(2156,32125832838),(2158,14592728181383),(2159,4602449116050057890),(2160,33468265096),(2161,119979),(2162,25543128217),(2163,47277739),(2164,20217633197574),(2165,16863704746628),(2166,13449243309435966),(2167,6836922120737924),(2168,8776879538801800),(2172,13764335571590),(2174,16592989691590),(2176,4511425704498371204),(2177,17557083487415),(2179,39131786),(2181,9024341595752584),(2182,2032968233056112547972),(2183,13449243306260015),(2184,16314604524676),(2185,612804715951486085588665498),(2186,18145167022601),(2187,13764333998724),(2188,17557083483807),(2189,8847524772546700),(2190,27417975428),(2192,15695473642125),(2193,41492101),(2194,16524814698700),(2195,4494045449186019464),(2196,29032788616),(2197,64828040),(2198,28507736741),(2199,16383072373902),(2200,34022484209),(2201,17626477228782),(2202,34291970798),(2203,17556950077656),(2204,32125832847),(2205,17694793519808),(2206,34425137393),(2207,2309849960703840557700),(2208,17625670869657),(2211,8318658068952716),(2212,17625669513876),(2213,6803732083800106),(2214,3699591016882185),(2215,29039080072),(2216,16383207118025),(2217,8706511870202504),(2218,37558916),(2220,16864779538629),(2222,27824827531),(2223,16313948932740),(2224,10315903189158404),(2225,34425115319),(2226,32809249428),(2228,2365785584796439774370),(2229,11056284949044765),(2231,16452050296461),(2232,2356526289790286267554),(2233,16593392081550),(2234,61429389),(2237,16524807344271),(2238,3500820990655270020),(2241,8918854247750298),(2242,52784793),(2243,17694793522880),(2244,29175135898),(2245,33327493240),(2246,6147422235541944380),(2247,2374991083310519007424),(2248,24200687668),(2249,8390120402115644),(2250,41496634),(2251,24469123126),(2252,31856872068),(2253,8918239379002500),(2254,2365749625128785889933),(2255,1173364702432691474763926),(2256,16510021857850),(2258,47531668),(2259,8460632373433486),(2262,9023445013168208),(2263,8742591614003380),(2264,13449243305475131),(2265,122539),(2267,32677944012),(2268,16933634019990),(2269,9024756340327071),(2271,17486993224208),(2273,17626478008540),(2274,16524807346319),(2276,185097),(2280,49888915),(2281,14162528575503),(2282,27686410886),(2284,31856872077),(2285,2365785303046307806370),(2287,9294250176156166),(2289,4006810749037784198),(2290,4403268670215762066),(2291,8883537143519924),(2292,27432132237),(2293,3735817413582200452),(2301,3897948924718953110),(2302,24200636433),(2304,14680275274194461),(2306,16800080816804),(2307,34291942078),(2308,9018898761402893),(2309,9018900389853221),(2310,9016836249384972),(2311,1187531910038060748340890),(2312,27425315460),(2313,16243342514238),(2314,28494080647),(2315,8317816217294349),(2316,16590036636296),(2317,8177645701632135),(2318,17416687291012),(2319,2021313873753951759),(2321,25952075406),(2322,4456393353426447503),(2323,34022468292),(2325,257834140663280590942507838475268),(2326,16930540694665),(2328,19899906073),(2329,14173287538222),(2330,13484006623174173),(2331,39489129999),(2332,12674085459118152),(2333,51199119),(2334,20217230544393),(2336,17350658479796),(2337,20218436406793),(2338,17488635882218),(2340,4330711334426779663),(2342,3067659164514014245),(2343,8988951879997118),(2347,1803447905600672262),(2348,87693),(2349,18217921170950),(2350,8736602390319673),(2351,17557485631681),(2352,32274487459),(2353,21243959942),(2354,31856872085),(2355,9024613790093509),(2357,21243958409),(2359,17479207779871),(2360,21243959945),(2361,20218435620361),(2362,7297070828166278),(2363,34154340069),(2366,3507191623460580272700),(2368,8742248823246024),(2369,137993),(2370,8354461990884038),(2371,27017948308),(2373,17349582637219),(2375,17349582638820),(2377,14588969297037),(2378,16317309628629),(2380,27020189780484),(2382,3681346702626024476),(2383,20080730589705),(2384,16315023723140),(2387,34291966669),(2391,25786612253),(2392,17626474054327),(2393,31998188233),(2394,185157),(2395,1034912775659350690308),(2396,2291727934577092434574),(2397,8390194910039181),(2398,17623906058296),(2400,16383207119502),(2401,2310138190942297489039),(2402,17555867409038),(2403,34548848840),(2405,15902170780814),(2406,13449243309431870),(2407,28367743155),(2410,8883330581113012),(2418,5216919218305548),(2419,17139119787144),(2420,11407241090701833),(2421,12390349482628),(2424,8388201361776266),(2425,34410426015),(2426,10386271933336068),(2428,12673878489058825),(2429,18151609473545),(2430,18156055965705),(2431,32931145907),(2433,14524007916676),(2437,17486993226361),(2440,17143418954444),(2441,53560973),(2442,8178677567555720),(2443,4618591518413066812),(2444,7434091262669337),(2445,27686410889),(2446,34291942047),(2447,20080193718788),(2448,44898953),(2449,34426678943),(2457,17419508744885),(2458,17136699139222),(2459,17625670849177),(2460,32130284687),(2461,16246161098813),(2463,595841864647958121852769412),(2464,34288004767),(2465,20211996053007),(2468,22349965480520),(2469,264042619744616102626593796),(2470,11439871954783236),(2471,20217633197577),(2472,37558921),(2473,17694793507520),(2474,16797136160921),(2475,1035020967602979360265),(2476,9293629689696774),(2477,54889101),(2479,32140282060),(2480,33887215341),(2481,18226796876360),(2483,16524538908813),(2486,16593392080073),(2492,32810298034),(2493,2328621563667356427418),(2494,17694120313015),(2495,17418833472196),(2500,17556949271230)]
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem check0 : fits4 (runProg 6 (evenMask 217) (s29784,get4 s29784 0) part0).1 tab0 = true := by rfl
set_option maxRecDepth 524288 in
private def after0 : Store4 := carry4 6 s29784 tab0
set_option maxRecDepth 524288 in
private def part1 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x74183ee7cb54df06e81ce65b54d74dd9aa9532db3a6aa841e6b554af7d19b2a0fe9e0d16acd2e8998d8631c8abe16a54a37da843670054877019a521019ba151fdd067cb84066c953874dd93861019f7610d9c0551dcb4a39654674e09d91517d2ea764543f74483ee7855423495945d506d4027014e7b59d8e7a59e54036e883ee6f153cf66d9a0210a996d4ebd4fe64595314e9c41e668538f4e9938e765841678753a77829f321079d814e3c4321099d514e1dd1a10d9ba14e0daaa1019ca94dddb3a10d9a514d8df5a4d7dd0e1019b2d4d6dd8a66881c66ec53434d09d96754842a6ec53434d0959a1079c094d0de1e10d9bc54cfdd0a0fb9e0d4c0de120fb9d0d4bedf5e10d9bfd4badcaa0fb9d514afca962b252775018e8350c8e8250e526b50194323a39435488d78e53f51df2188b1d472ce8a5914b430d38d863648a862d051c3277a67d46cc9f249f4467376846543cd63e43c96c10a0c28214f51a34e1818247f4f530458f510e0ca9a0e0518723e898e396466b36ea0aa8ed839219a516353d9539456c05603850ff23a88ee3facabe8b44fbf5ed94053c7c13602f4e2b689a0b236488ea2af4cab2c98769326d6c298596c52f2d8ce62c889e5f049f34b28e8e4b148733579edd11aca922a69d8d083ca9a2f2a485035c296083406f27c80d60ed9f720ec9a0a11a878213a9b4232680560e79d9e02b806e1eb9f62074872a057a506038406f11a878227c80d60ec9a0a0ed9f7213a9b423269f5298b8a46073806d13ac3b268287821f283b67d49f720e7887229180628449d9e7b99006405901a02b8a9691540d774889f211a80d66828f1e78984de0e99d9e748a6a270483be7dc8a9638aa18a06b40d774889f211a80d613a9d9e3fa9f6232a9e2613780ae01787821f29f52298871e1af901a3c581da0384cab27c8caa11a98d663683564c18f8e0f881427049b42010813e3ef8a662a7a2262f54feb74889f211a87be6d0a4123c7ce2e27c44eb748805e27c846a0ea9f727b9821a78983ea6d08e2a4058f6a98f8a5e12f848e7e29c9613a9ea927cd15a43f8fea7dc91627678a9611a8caa7df8fba6d080561e09186704811606d815e3c789f206ba366789518732a846a7df8fea7dc8fba6d08bfe5ef51630e7915b748846a32a9f7e3fa9f723ee90d71019b413eecfba74890d643fc3b268250d73ee9d2202487820e79d9e4359f624189ee5435cb4678987821ec9f521a3841a8aa9c11418c0ae2a5a5f21ca907a41f908a293900a3c4a47a844a6b21429f527259eaa138a0c13facfea0ed9d213faccaa3fa901f6d084067df4feb7df83b67488fbb2d19c6132ac46a1e09f8632a8fba0ec9a0a3fa9f724079d9e4159b4232680563d49c124c1a0ee1a3a4867d48f761eb8efa7d881d20574f5301581b63d450572a49a0a1e087be1f29f627d4a62e3068a46409d162844501f0e78fb93fac3b63ee4fdf00683e13eeccaa7e1846a7488fba7dc8fde7678fea704930678983ea6d087be1f28e2a7d89f524058c1a1c6908a4094feb7488fba7dc8fde7678caa7e1846a1e0a46e3dd8efa4028e2a6d08c9a01a968138aca4a1e087be1f29f627d4807a38a4fdf7e18fba7dc8a927488a4a32a846a1e08fde78983ea6d087be1f29f627d48c1a01e871a95b4fdf3ee8caa4c19c123e39b420e98fbf7dc846a1e09a0a06d8f4a1caa62e1eb9f613eedd2232a9f8611a87820ea9d9e3ee9e2683b83ea6d087be1f29f627d48fbe0ef9a093efca6201e80ae1c7a5ea5484fbb11a8caa74883aa7679f861e093067048fba6d08c9a01a81ba3d44fbb3e38cab7df8fbe32a9e260fb83b27484cab0ec9f7e74884069909b41304c0b22958b261e095223dd8caa7d48fba1ec8c127d84cab4028a9a0cf86a601e8bce41788762268caa32184868209f893efdf867df846a1e09a0a3e58fbe78983fa6d083b67dc8a3e3028f460ed9f721ec839e7d89d9e3f6c72a9ab4fbf6829f7e2c9846a1e0839e76783b67dc8a3e3028f463ee9b42015975670481b60458f513eec7b23ee9f621da9c113eec0968aa4f977df9d220fb9e2610191593d1da0a3d19f513d5d7567044f5391b96be0574f4b015811697da5060574f4798ba11295a8f393cfe25a837a0c11d3cc7a1d388813cecc0a91c4f0397da3922b34e2b1c686bd326c11a0458c9a7894de329ea241360d20a1ae92bd352c1ce6d04ccb143a1d121cc3b20ed8611158c71221c45573d585561584c9b4c19c11318d62658c86ba587460710d9f85180cc6218193a2180939d318d3ea4e9862a4f3461398b9f71181c60618493c92d7d3a64b6833647f463f18f8bb22ed93ad27ac1c20a691dd26bcfbe4f1492b21492a11b5d4fe49283364c5464f1938bb6919464f5a78bba54d464b58595d618a9535062c182483818a47f418305f81824eb463f50f93ba2ee942115ee41674844df0fa9b4111fc156506446b504921205b81566d0444338b9e250bbd2222ed91fd0b8d2da2ed92f9) (ReplayFast.packedGroup 6 0x27b9026295c0928aa49ef11181922959f667869c062a580b210681ae30a8f863fd89ee3179f5a07199fe0ec8f1d27bdf662a58c063209f769ad8b2a2f19f463888a4627b4a571118c060648a563178f220ec83de0498e260bfcb5e132a0fa57482fe35786960a688f22458266364934d389d9fa66d996e38999dd3c8d4024c08f1f11195c65a94a5705b8446064934229583de0498b5d3b8ded60d29ecd2d7c4ca5e982fe0998b5d295d342301959650095a628f80b295389ef4a28d4e488419306483b6519a4b2517445f10d92490e0cf1261a41930ed81925e483826cd83be67f97560ed979252181b65dd9249116c69659542630769f59064c3be0e099fe0ed9d160179eda064a2aa05b809602387827d19c8a29884be0d88f5e3da8a4e40586be1c79f5a5d598f6786a4e67dd41930e09c060ef99fe02b83b6745805e7b6816e51187822958c063c79e1a3b8841a19f845a2a7845e7d68bda4cf8a620648261117c1c6492445b786841a0479d160d096827dd8bda91b8b2a4cf8f763e186a6298845e3b989ee21d8346116848661396627a74f1f2d1812a1d19f76883809691b9c8a7d18f7612f8a6294c4ee32958ae73018449295c38270183be67f8a56111a4b2786841a070924d295c3827019eda0ef99fe2958c7a3158ae530ad23e00b91fd303cb5a6cb81b66ff4b5b07481c66944a5707086964a0479b6ff841a78443830ed879a5e48382303a3668c943830ed97924d7a3660e0449b73a84066c043830ed83be4be80ae5e4a3260e0947e295909227f8a0e3c7849a6024aa707692c1295c3b64e195291e6c3b62958c2a303879a5d58a6b54698f659c479b0ed83be2958c0e60b8b5a2d9935e3c883562d1812a5a080ea7469ede2f6879a017816e8839f4a1ee9c8e0a584be94f8f6a40586be3b887127e0887e29a88322a9a006858a0323d08e165b54f230ed83be2958c0e60b8b5a2d98c2a4d796a65468bda4cf96722a7844a19f81925498263538850e09894da39f91ca8389535064c06251191565ae941a02b829a07080de3c18f0a3c8900a1af871221f87ea064801a009808e5ab90ca92b9522478419305b87ba05881120498192561a41e89f582f55b8b466804a574d791565118a568aa8122023982d63dc8122cf582f00990ca6024a5763d8bda4d783be0ed8a5660b8b4650681c24b04a5766499de55b99f265b8a562d1812a01e9a02883887612f997d63dc3be0ed98f602b990a8aa809602397561e1d6a6546933e5ab871e1e19e829ac590b0ed83be4d798f660b8b46546941a63ec1c64b0582f4d7a4b260b5217485802e4a058f767d956e2d19a022c9876a5d5996d4d7c3be0ed844631e8c562b9935e4be965607698c700b92114bed9923a3c4066514ae75998b162c48ae6455816e3ff90822eaa1aa396890e3468e8e2cf92f957fc68e7d44e2728f95fd0e0cb2638984320e0563f58f816d625db427df987b1019d21456c0ae45654df5379a52070994561dd52e54a586f50b814e4b058675a2942e05492c1617c31652e58578d99385614c1d690696c1611c1da651583b24e89421a04cc325d8cc160dc97688d582f4d095295fec2fe0c857eb25ea28d5b4c02e5795657076927d58fc9c659550f358f802e50b4e933a490f1326d6d2326426302b850e0de8f7e3f2857615f84860a2829609896ad5f0d57e55e502705b87829a8a2aa55b809640957bf09186a13ffd83681589c62809cae2658ffd5e9c02e53f579b36e8db649657778d997755e3cab63f5cfd60f4578b66d99fe0fe99455ddd7564e156b75ad8de55b5d37a39d937d55fd57e3a295815b4d6d65b48e765b356d739f8e8a5b5516f5ac916d5afe63262256bb63197e945bdf663039f69337ccde5fd934245b8e295ade0fa3089e1a1069c055accc163089f755abdc4e70d83ee72256a77799eda0fb9ce95a7d2c63a292c954bd52e472ce8a54c4e9347296423a496cd472ce9647251c37629e121079f5d430d1c2430569b236a22e0f0565f217965d5a5e40a11d568f5a39f5a3089f555a3cc2a30b9f655a0d6827d78c0e7d656833078c2a7dd567b0308f4d575c76e03355cf31ca5cd55cd5d655c4e8f46c95ce21296965a68e8e58a4e7b39e961d21cd5964cf959a1c9a112405908a2b389e22a488714e9d9b64e99a0116ac34e16a55a75069596517934202c959a5695027565945e4cf959a2a58726409567374683ee787566b7d29d8610d9bf9580d9f665181be65b55ff3579c1d57dc0c28ea533f4cf9f4557ae4ba57455e37d99e160fe9b31577d5d67d095731ca99f1549d57254955d71c6871e67e55d35e99d79573d67659c8e8e58755c7072869649f55a74208d4e4a2559b28f8a4a745559750f9f65561c3765e6841a605557355c9bb21059bc555cc42e1089d5155bd99267f83ee66d556b54e9cd6550c49270d553b12384be71655276fd9d821069e09548dcb672a841a6e8551b4c09f59544c42278754f77da9e1610a9c01538de0a)) (q (ReplayFast.packedGroup 6 0x1b9c16e1e081fa78680027dd83aa0e783a67d9916e5a999fe2a4959a35788722b2a6b6025907a7d6a2aa41b8afe7014333000839e11181fa0cc80021b98ba60e98c5e60b9f5a11696a51b9cc0605b8782320a6b60e9887267f41fb000839e00086e60e98ba60cc81fa111816e60b943e1e08c225a98d5e11a933e9ad8096207a2aa500481f50f8c2263e93011b9c0020e780020cc81fa11186e60e9956d1b9c16e1e0916e21ca6b6025a2aa1b941fb112800225683a62ac8ba60cc835231789ee04895f60e781622078be205b809629a943e07e95722a9cbaa8788e7927bc95a31780020e794025a995c64c0495b0cc916e43c833245b8002320839e0e9816e9ad956e1e088711e1d24e4ad8bbe4b546e759c94024c0a582071a4911a5c0162d34607631927d0ccc3aa000c3320009d9e7df86067dc869678986e630287851b9c6e66d084461019d220ec97566d09a0a70481b649384361e1e3667e146e728f8b4605b87467e18782025807e3d1469776786963029f8625683fa6d0469728f83ee0fe9d226d083b202486e68aaa43e70446070009d9e7df83b674883ee78990d67df8b4605b963e7e19756704843630443330009f7e1e19b420cc83b261e433300087866d09d9e1a59f727df89ee1819f7e7b9806e00b8b620b49c9662b833236184a259446077b99a0a01b83fa789814e05690627d892163d58c5e1818c2927bc002625878700086967df87860ec807e1d19ce11e1df7228f9d9e0f080928aa9c121b987863029f86256cfba05b47872a5a43e2b39e2641e8b46293a46e7e146e7682a62e1caa6b67d846970009f7e0ed9d224358ae60009d9e0ef9a0a02b869670490f204883be68283b67df8c7a8aaa20e5d580961e146970009d9e7df90f231e8c567d88caa7e144c304a83dd0bfc02e49f41fb5e78ffd064ce5a2d4a0e9000c19207e9d923799d8e00084460bf9aaa4e083b26689d7a35781ce75e99a24b48d8662b9c460a591f60c6c2aa24588d90bfc002111819207e9d8e3799d920c6816e4ba87820ec80920f799a275ea2aa010812635782fe4d6a6b6761846b1c9a69284442ff6ec9d8e606924e4b496da4d09d8660e87c62d0400307e9d920649d8e28f8de60bf93826aa83b20fe99a275e9d52357829a0009bb22ff9d9611a8aca41f90864028fca9749d8683084864a94003015811606d96da761a0c20288a8a121a22a0008f0a3c387123be8fca1b985821e0802e05742ff92c819207e9d924ba83b202483de668a2aa04982fd0eede1290b9b2d07ec19207e83ba8d9916d0eec1fa5d581921a581fa0c683ba6cd9c064248b5d0eec1921a581fa27b831a19f8f1e0ec83ba8d98a3e2a58f5e02b84c239c94d63578aca41e907e4218a4e4028fca874a5d2140850a59a895a830851612184e232f8d861609a1a0a59c91130cb5e90692890eedb322d7a366528431b04a87460f7807e0f041fb1a5819207e84c20ee968e45ba10e204887e2fe931e112a63a198952e0c6a426308841678643bb07e97920ec869606495e22a99b3667f9eda357980a07383b92d7d3b6053924d2a9d5e22f1980a89588da5b044c307e97920ec819257884c25ad8c226cd9c0667f81b649244c307e97920ec86961309e1a6cd9c0667f81b6106924d130c1fa06495e25e483b21a58bc6537980a0eed2d289588d90d0c41a6b541fb06481fa04883de2cf90265a3881245b41fb1a581920ee9f667869c062a5841a06b8f76402816e1e081fa0ec99fe8449f469ad968e7d681c649341fb05b87825119e1a7d98a9670181ae3dd900a3d8841a02c811e0d09d16130968e9ad9f461a9868e01e8bce67fa63e3b9889a01f848607e824a5ab44c37869c0610695290eec69606489ee19f816e511878213083b22d780ae3898c222a58a3e3b88d5e4a28aca41f90864028fca8448aa6602829a1e6a2560a785829ad87ba23698ae12183ba8ce95767d34ee328f9be65749de63b8a43e9ad872a7b44e27064869627b944613083b22d79c0283e81c249244c356594023088a3e5a980b22a5867e357928a2b29c1e548907a4218a4e3f2a1d26028502142828a775858212184c27179e212d7d9fa3088e2527bc44a1a5c19227b86963c89f665d59b361119c062d783b267f81b630a909310da3667dd4b5f3018b5e7b64f231a597561a5a36606489ee1a58f220ec84463018f5e42493765288a9628f8e723578aca41e8a4e91e8502142895a1458cbe89e91b20539269424d4de30a4f5f67e996e6779a0228f80b235784364a24f233018f1f149849a2d7d48602c959a35798564a2469727b844630181925e495e20ec869678699fe6cd9eda02b8d5e2d79f763179f5a1caa6c68ef4b5f1078c2a05393b11a5c9ee06495e25e483b21118bc63c78b5e1a58c5e1169e120fe9b2d1a5cc062a58a3e2b290863f2907e40297921a5829a160848683094ae97487266cea6ae6b54b5f2d79b013c7d9460fe99b52f1cd5e9068b5f0fe9de527be4b23018192) (ReplayFast.packedGroup 6 0x23ca1c637698ae0eca46247c4ddb2cb8bf23408bfa2ab876e20987be3b78c460f0830e4da8e720d0824618589ee11d9a8214194d90d0cdda0d04e735f8924a0d095220faa499389c8ce1124a57830879289245ab233800200c8b2e3118bfa2fc97622078aae34085aa8688e260ec8a5638a8e636cb81ce67d4e2700c88ce0008c462fe97622078b2e2fc8aae34085aa8689306389a6a2391d7aa38ac1d66cc8c2e6144e2700c800231183c116ac76e20987be16a8de70d08e2e376d5220fa81ba6f143436aa9a5238b8341371df5667d87267cf4d431efa24e29ea24933ad9b60fa999127cdaaa6cc99461a39b29233c00231480311abc6ae1ac88cd203cafe2e445ab0ec94dd00cc00238b8031047c02e58a403300c83b2047800200c85aa00c89f233a880e0478d423618af662b93a6532a462073829e47c4d4300c80922bda2aa4d04ceb203811e000803229f834e27c8b7e85d8d8631c8372331801600680260288dda8858b7a2cd8882208928e0699f567d783d63058785203c4462034c13048a221203c11e00c800216a880d2dfe1768ec49f30ed8031234c02e3a1943916aca7e276918689aa26625d899e1798c6631b966616a480f00c80020ec811e0ed8d8662b880e2348c6e4eb93a6470a462076a29247c480f04780320ed8d860008a7e0d38ce65d0802638a8b7211246d75a792c1047c03227c86d60ed844a00083b22df8c1246189da29f834e1a8866206a9f1e91d90fe33a876e350880e1ed811e86487f5350c82270f87068b44ceb0ec8a7e2e68b9636aa0be2cd8f3e2439c3e1d78881304cc122079b3a0739a012dfc03227c86d600083b229f834e03a934249298765d883d682f81762dea0e91b5c032024a2aa00089f203a93425d886d661d49f300c800231b89f21118bc62df91c1337d27e00b927527ccc6e0ec80921118bc64d091c24e9812259581da8cd89f1320c0460b34c0f00b919d047e0ea3fa403300080320478cea1138c8237998765328c0e3058cde5a74c0f3039875320cc8233a8e26113811e9588032000a63a398a0be91d9ec67c7891634e8d42120a0026a082463718c1e5ea88827a1a32a0f2a32e754850a7794e2700c844933ac11e00c800233aa26a379e2662bf8b322e44ceb00c8002112811e320812205b87a61efa5e2198a63a4e39875320c0323208449047c032000811e1138c1233a8de65328e263058bb64748e463378871391cafe3088b7a3768a164964e2700c8002047844e3048cea3038de72bf916a2bd8c222de9166376cfe62c18e2933ac032047844e3048cea54a8dc761994c933acc1630797aa2208b1a29a4c135d894ca3048c162ed92ce337c1ce4e983be763841e7854c135d88c0f61b94c92bdcdc6458411f00c80020478c0e05b8c121ef80021128c0e2bb816e1f387a60488cde2bf8b922cc8b1a0ef86a202f8af6961a01606a89de091a6f647093a6622829a4794cdf5998c8730881f9303d06a5d891c2303881d047c03200093425d88afe04787be2d3411f00c93425d8800205b87ca960811e32191624928c56213885e2c69509321d3425d880023088b7a3218c563378d85321d3425d880ea4598b05320d3425ef411f7289d8a7439e127d79bfe7cf9ed22a68b2a91b80b204786a601e8a623dd88764178ee6121848e32181de3d69e99315cc2e3079f69265c376391975905dcade2d389722658175308ccc62c04b4f2e58b362b7495b07289591b5e0be34e8d4207ed156800816d05ac6ee1f28096854816900cc0021118c6631b96662d397aa2df80320008c6e2d397aa11181fa00084462d38c6e5ea8b7e59986d52dfcbc607ed4ca07e81d663146d74eb91662dc8b7e82ca2821b54bc7488908245983ad2d3cb4e2f18002319816e304c3c231ca57698d4b4f2f1800231b84462d391c251c91b2303c1da9a893a52f1c00231b966631984464d08b4e2f1803334b83c22bf8d9200c90fd2f1d34200094724eb4b4f48890822e1a6260eb4b4386ba0bd2bfca766ba4a6b7449b320fa9e1527bdd0678283ea6c9495b0759a5121cd2ce4b08e764b2481f8df92c50ccd47200041fb075927d000c0020e781fa3e542ff18e964907ec00207e82fe0cc8ab21199981126e41a6cc433300081fa0ea916e5d5800207e82fe92c83a60cc43d730396010bfc1fa8d98c0600083a60ea839e0bf9d167d99eda67f9f76017959a2a48d5e2b2907e3d8a63e121984e12384be7a790c672242ff07e975600081fa0f58dda0ea84460e9839e2079486149849a4be8d5e21ca17e53782fe27a487349d802e5379285207e4b207e46e75e394750f5c1fa0008fd600081fa28383d50ccd4de4b041fb0008cea07e800205b87821b983a667f83aa0e796a67d98d5e0cc9c068b7a2aa5a3809611a9f450ccc1fa00086e60cc844a0ea9f660e786962ac839a5a98d5e19f85020e999fe05b878251180aa207a6b67d1a1121c990124068fca3c5857615fa6b2121828a3e796ad207d68e63e9f59))) (q (q (ReplayFast.packedGroup 6 0x2ae8ab6340a0be0eb976220783d6152e57657d43d71e08c860c38a6a1138d5e30596de11a8bbe5a88d1a1eb81ce6ca43af27183aa0308d9236188e237d930a40b81a63468c3a1a8413b0e7803103acb2e2ac8bf2197a271033d5de37140bb2cb965900dc0320e9803600c80020ea80ce03a813a3018c6e1118bc646c83d61e18f8e4f380ba3578aa904ec0ea03380320e783aa00d800261d8c9a1b58e929588b9a1b993ce53d80ba04e8d5e0eb40eb03380ea00c83aa0d480022bf85aa1118606899a26e267854a19a460716a84460008c6e00c83aa31c80ce00d93ae2a986063e39be24f394f61c98dd9181c5aa0008c6e0f5844618145ab00c80022bf80ce03a80360d485aa9478be916acd4e03380320e783aa00d80022bd88722e6821a4f394f604e83af1ef8de6389413b1e083d61eb882d033c0320ea80360008b2e2ac8c5227d8bf20eb98761b58e922e48b9a1198a7a1dba02616aa6ce033a4ea197878604e9e126ff84227c9478770099fa0719f5516ac00200d8c5239c83af0008b2e3148036203433300b97b500dc5aa0cc85aa00d80320d4800231b83ae11183d633745ab00d80320d4800216a83aa112878603a8e562d1a0e282f8ab634e839a800897d2d1cf8e5d893ce53d80ba3578de62aace2605b47871128b2e2ac8bf62fca0e241a816e575a1b116ac03616a80320e783aa537878520bc0ba4f3844e3768d5e30584691e1c78600d8032492881e98ea0e282f86e602e94f6895a4b91e1c0360008b2e871830e29a94de2aa403700080362e1816e000803200d8b120d4a1462dc8b86314839e8988c6e03a8e620f5a2b238b97aa577929100dc44a2d18d4e00c80022bf8e463618c723318ce21bb803668586ae2dfa26a20b87861e08c567cf99f638a9f551e1d28e67d9bfe7d59f5e37981c21e14b7f0d48b2e2ac89f62f98bf12d1c03200083aa0e780360f595ce0868a6a5ea8c8630b929500dc0364c7a2165fd87ae2df817500dcc720d4888221f8b7a1e588322ac8bf22d1a142197803539cd4de1b54e632bfa0b28174b4346c8b423374e571ef8175391c3aa00c4c5731595de59b4e2b37984691a6c69a50b4e271e087ca11a8dd9379cc563059f5d376df4a6fe8d7b10a9e0d33adbc60fa9ba1321ccea6514c0f00b8e812facafe3d0403700da1b12dfc3522cb8ab293b8ede28d4b073088b062d1da2636140bf210962900cc03202f8c520004a57303914902fc0be11248cf39881d661148b7106868d200e6be29f83c11e6cac658746df25c8e0620988ea85945ab53792c249f8e964b1451f4d1855e5674343590816b00b943104ecc2e55c966d02fc0be000813a0ac80322cb8b92281a6c22828fe629f8bd62d185aa0f086a261d8b9229f82b2198865e9389696902a0fa574851e357957e562413b02f800200c8b2e2e68bd62e4a6c20ac89fa2818a0a29f89f63f9876e61d86d604e816a2099306391416b02f800200c8b2e2e485aa29f82b2281a6c22828fe62448f9a5a5a40a14797c104ec81237940bf00085aa9038e2e98e8daa276880204e80be0f0a4e205b89c609195864169fea28640bf05a813a00085aa9038e2e00c8e5698e8daa2768b2e0ef8a9e82589f694089c61efa0263849fd2048a4c67b188b684e80be03d8f3686ea32a91883ca66d9e1207691f105ac00216a813a05a88029038e2e00c8e568388dc219f8e22353948e3088afe913a24a3ec87be11d83420f09832389936a7208246574952283e953a98f8f6641c879a3a6434316aa63a000813a00c8afe89287be7f488cd04ec80200085aa9038e2e98e8daa27680320c3899629586de0f08342843a4d65ea813a04c8e2a26892c638184a10d0c5aa9038802000803238b8a5626586de0c382460d0a0fa2aacd5e4b146df2a7a09627da5021db886280986fa1b78791295c80216aa40e0008e2e0c38032395a0e298e8daa5238c222bfa24a2718fb238484763389a8229583be60c936a5f8953a5504a57271899636a89da0f08a9e35e89f64348a56891a67291d9ec604c90c1295c4766a094de82d480300085aa9038e2e98e8daa00c834e29f83b20eda24a2718e1262b829e200a3b21ef8b7e3359fd22f981aa09195d292ea0f9200c5aa36a80320008a7e89289c638498ae0ed83b20d38e2e98e8b2e1cb8a56200a24606a8bea0dc48030a794de484924a57a8801295c0320008a7e89289c616aa40e1cb83b236a8e1262b829e0ed834e38b8e5698e948e308a2e221f81aa0f5980a492a0fa1e6cc2e1e69d89286d4460b348cf2a78c862f545ab00c88ce0008b2e3768bf22aa8a1a2858bfa206a1a23b7a4ee31185aa3f9948e2e48d023818ce23398e261e48a56886808a0f04e272df83c201f9699376c5aa233800200c8b2e3118bfa2fca4ee3b797f62868aae2aa8e263f9948e2368d922e48d023388ce623c876e87188261ef8dda0ec94de38985aa233800200ca4ee2cb8b922fc8a1a5fd8ede3f98ce22aa948e31188da3398d92) (ReplayFast.packedGroup 6 0x51b8636536459f18b859d31ce63a09d4c5700c9ea9313c32616f925d30ecbe618e939d30bcbe64e7863a4f94beb19186492f9cbe618a86464fe4be74e886324ee4bc750d942e39d943917cd60a3a2960d173c326173961216f9581173c5f217395552e7c1d60729a612dfd3b22ed942d2d7d85a4de4b4f61692f50c9c03203b431f4de85f24c6420b17c820909dc2760c9831e4bc469b1a6937109dc2764e64b4750c943a39f942d2d0d43250d8e8a50b467752f86765314b0791d97f514aceb614a4afb339a6660ed84fd021c08602084fd1cecfca15c470b1ce870a85c4af72858a222fc96652bbceda00d4abb0d6834e13d4ab701286aa91382492acc2d60b69a792aadcda3398d2a0eca4091cec88a1ce447b3ea84792a9c5ea00c4aa325ea0b914ec02e17d85c657b446f11b8539286db223569b9927ec4a27b949e3171803115bc5f600c451f15b851d26ccc1a3f6497f0498a19206c1b63d2480f206a0551abc8fa20342731ab8271248c4b254e48bf28f8f3922dce7643848a322f93f121cc7ca37848673af8aa1182c486182482f00e9075208e58620a481b5e18865204ceba2be480f2388d91043c9020434803394a2591ffc2be17194f900cce6e00c47fb271814238ba1c60f4a4b204f87e227f801a56f86e91e2d33250c47874ce90a24fb471f099a3f51b9c98a2f746df567802e4f642a74f682a651b46d777a829a66e46d309984d2883829d19ac1a206980c216a465f5d591b60f446075b493ed16ae12e91285410f5de860f5454b33c893a44644af82a979a465423307d823212b824d13ac81254140d727ea35d016c05a035446b26c86ba2488cba8c688a1119d36e50a43d749c802e48243af0eb83d5117cda6612445b21387f9110c6d21ff442b26a8fa1108c9aa93e43af0eb83ee0fa9b8d086c21a69781d270843d77999aee1019cc90ebdd3e0fe9a99086c1c606d9b7905dc1da7d840eb121858100dc44a000c44600d803268283aa7dc817608680027e1845a352400300c80022cb8c4e89c80ba03a9f628388d46074a6c22e48e5e6d080ca048a20e8b2421b00c800205d930678980360e79d220ea9f720869f8611684dd086c17600c80367b983aa7dc9a0a0008b2e313a27202e9f62838872a9b08b9236184a229e875a4a6417700c9a0a0009c1205d81c606d9f6241a9b4105dc03270480360e79d220ea9f7200081767e183ae0869e250ebc03210a83ae117924d05dc03270480360ea839e74880022cb8ab202e8bf61199e260eb817649295d6108839a1979f390ebc032000906a1374037111803501bd2aa15c403700c9d9e682806e00080364c183ae7dc83d67e1a0ee1169b420538b5e110845f3069f61116c032000905605b444300c9a0a01b8002258815a98b87ae49143d700c9a0a00d83ae7dc800201b802e0f59f6205d87827b983c2076829a13aa5fa8a69b423c39f520b48fca8309c9612198ae12885810f5e1a2843881298e963627d43af00c80024c19e2676780ae63583b67b99d220eb9f8683ba4860fa8f826d08f12048816e88387ca1ef9c967d49f621c7a6b10ebca669af8bd62a78c46271a63a36a89f64349f1e864403700c9d9e682800270480367d881c6492841a110417700c9f6268280029af816e29e9b427d4875a1e2403700d80327049d9e68280020eb9f721169f8610d83d605d8b99116c0326829d9e00d83ae7dc9c1200088021e087ae38b9f5222d9e250ebc03270480ae0008a660ed9ee6748805e04e9f862d3843692187be1eb8f763e09b427d48f623c481b6298836249480dd04eca669af8a9e95c89f500dc0327049d9e68280367d881c604e9f72573872a4a4413b00c9c12635800204e8aee1ab8afe2cba6be3118bd627d8daa98e86de2c190d200f8c8100dc0022bf80327b99c127679a0a00d9f720f08d8662b9c960a583ae7e18b4e10d83d71e087ae57f43af00c9f7268280029af8d421e087ae6d09f5206da29900dc0327b980ae00083b62c69d22220a6ce1ed87ae6d09f5206d8a6292b9c9600d813b1179f8500dcaee2cb8c462f5872e2c18fb291395ad00cc0320e980020f58c5231b966611a83ae00d8032030835204e8baa2d088ce931a08e0e689fa2ae854904ec3d600c800231b846a0eb813a00d93060ea8afe31c845a152cc6e31495f695da1fa2e7446b0f5800231b83ae04e80364c19472116cc860c3845a5ea43d711283af11183ae19f813a00c803603080020f58c9a58d839a958865e3518b2e313a6c22fd881a3978976541812288384fe03243d70ac8b9a4c183aa0308d4e3618afe31c90de9b08a0e0e6850234d8d9224e8d16121854a1e08c8629a844e0c38c162a4857611a8fd241989e22b2872a29297aa1eb9d090ebc44604e8036000930600c83aa03083d683880ba0eb85aa979a4c516ac30e29a844e3578c165b043af83880ba4c183aa8b18d362bf8c720eb888205b8b965ea8b36208928d0f5c03204e803600093060ea80c289c839a)) (q (ReplayFast.packedGroup 6 0x242c0262424ae30098ae133ec02633e4e9f009a1093a6c0268894e97009a02d2bcc0262bc4e93009a1bd333c0263334e8b00990cd3a1c0268214e8300990b1089c0260894e7f009a0e939ec02682a4e77009a00128dc02628d404f009804d137c4de7899af20ff9ccd359d5de67d4d4302183b2411988d34ed9fe2f4c29a7b64b8f17d8325282ca0a945439739b839600d4b4f2d185c63204b432d18b072788c812becafa74e83e67964afb10083f67304af717d967512ac4aa4d84ab77d5840a6dc43972d085c60e544ab12a84021029a8d2aad3da171959128cd62e00c4043121804117bc5ee174940928bc4021029a85133c48634e44b346084ce12e84b274b4a2b71d927d289c94a363490723e89064164a23298807a1c6a2c298f4a17587802e5034a071ca8a3e5bd49678ca85ba8c8488717185ca2d347671a7803214684de38ba295151c69e15145f373283fe6bb454715184df17c83e613745f374883f26a7451b1469d226a7840a751451b407840214645471a79af273383fe8a5451b0ff9b9512add320ff9b750a4c2920a69931123d266480418f2a5818d0e5c5f2584435b10f93b10d4c3525a4835a21096890d6d2c20d4c8860d4884e4a84353221967d008c02229542c335183520d6866609f8545068cc6e5e4404738a9569008d17606883560d6848e12a8a260d38a0a00c80222598a060b09cd60fb87667774023009835a28b8a260d38046008803e0d48a0a28591820e5917e1418519123c1a245d869e12384ab17b85ea45441a345d84aa06885ba1a7848d068c4aa45d83560d3835a1a7848e28881a212c848a7394a232a99141123c34e0d680327489eaa123926112ac4aa4634a170d5835a0d49e967759d72105915d12ad1760d5834e0d685ba2598a0673583ee77780320b08dfa12a4a07259917616e834e1649181259d17616e83560d3835a7759cb61239de5255c0328a5488f3498d411cbc0260d5a2f91acc0327ce46ab55784af00b93c50e8c3a24f143af0ff9cc10e8c2860c9431303b82871719555068dd0249883e6781404b2d0a63a2d14027009914d010c5ea03b4027010802639f89c245c872e4758d1e0a191921ff9169010c04a471402745381a247385f601291c63598a2a2818d060098042058912e0539b3d068c28601281a21aa80261ac80422858a0645c8162453912e05383127fe8792464886217197ba2c79b310c4c14e2888a0646a91921719b423b091be2e583110a1d14e2789191012c04a2aa828644d802e44c42870128286447802e44842870ca804a0cd9145012caaa1aa8a220108a162818286111916a0f68bf22bd804a259a44e2e388822c6a24e0ec83ad012caaa009804a281823e0e883722be8a061118a222e483a228880420f6802605883b22aa804a08f8286111916a475919218e83ca909869e00d85c60a391310e8c2861118a222858bf201083da45a8aaa28183a22e483af0eb91d50e8caaa009804a08f824e0a184462c18a1601081620e89cfa39e43af009804205883ae2ed98090a1ca2a28c8a060a18bd225586629c442870688d2e2aa89d6223804a01084ae98e8daa83882ce7f4a306988828512bceb234b8aaa12ba37609d44af3ac80420f480260588a222818b9239d83b234b83b6000948e1aa983612ba24e24aa35912bca2228a8a322858a0649684ae17291d92aad17239f97a225281a2275975e009a2527fb8aaa2ad4e7f4739172111914e5e78a222818b9217d912e46f814e2d89b3539ed12e453917a053a5c939dca2201083da5e44e737b29cee0f99de9063c2ea0634e5f09b932246b8541133dcee1339ef9067ceba2e1987104cdd1e04c9d460fd9ccd04cc3e61009e6d043dbe67008d5a70340c70438132031819d395d62600b941116fd55e16f95e5394c58e20f4e4717a85ba17493e9379c3f66e74adb2b69a421029ba52b6c4020ff9a590e8c65a84b827e2778ebe2b683a299a8c225248f5a379803a01282c65119a260f4979238187f510fcbb60f2a21e18e843d19ac92a5ea44eb0a399860fda4610e3c63a782425b09f865a096a1ca81999c20c2899a1b486a25d584463b28d460cba6820e3839e19aa00a13a9791352c9be94a4c2f35692192f9cc2e2f993c926bc9be9aa463718d85ce26b4cdb36d8cd924acd4a4a4892a4b0447797fa0d211d4e2b73c892212d848a70b418346881820619395389dbea6f7850a6ed417f05f951519dc81e2d1831619d4c83320960d379cebe36183aa52246374bc933a18d9319378e0d29024c4f4848c4e49b4ddb0c5942d371dec691d8e9d352d65e59b88565a24d431918ff932eccba50d4d3b12aa0921484cef33b8d9134ad92663b889e5f44ce303ea43509ac0f209a4cdf47b92cd26bd3da50e89ae4fb464b13f81ea13d431f0c7832518cc64a18c863a536459f167948216794ee19095912fac64a2fa863253b4cc7626a4de5314cbb4f794c1326c8ea43e4c838d0961518dc5be0c9462f00c9f71167c59e) (ReplayFast.packedGroup 6 0x5838cae32c96064629555283c69e05c809a0d38a0e3a5a23a909863228bcbea5644a0f167869e05c816e90946431388f79123d8ca11741731a78172469839e1f983b28a7827505cc3b22838172639839e1a791a628b848e1909b026aa9b2644c850e2d995b5190d8662d9869e4a8814e07393aa4f5939219099ed123d9fe6cd9d927cb9eda073850e1234a2f3428bfe1a791a60ec8a0e05c98e60e78a2e10291166ab9a4664e91320ba81c22d99229445c69e0e78a0e63981720ec91a63428bfe28b840a0ec83b61a7913209d8b660a7a25656d98ae289878a44d850e4459b5944ddb066509a4e10b82ea070922528bd1364509b167bc9bee0b68a2e44e5143450995a6d49a5a143842e0709235450c2da28b921144ddabe0b69141342c69e46983b20ed8a0e05c98e60e7913234282760a7a25662b8a261e2914e457915244d515f6e08d5a6e451530b6921205581ce4ea9a3610c9a11453df0e6799b1675f9ef27c48ac607384322584d0b1a7839e28381720ed913246983b21028b66453915209d840a0a7a25662b8a2656d850a1439afa6d69b4e6d584e212e8d09454db123029b19453daba3029ac1283e3661a783b20ed834e8718b4a0f494b2469813e18982760a78a4289598ae2838e6a2898ec9452c8360d4a02224a4bb32138bb24b351470ec8759450dda26ee81ba44ec2ea47e425b0968b6232e513776f8d5a77040d323f88f622580d144cc25a6024fbb3ee94e1379dbce5008402379512f546912e0fd840272f512f79383e674c512366283f66664de73799bcd447db760fc9e4d33accea43550d307282ea48b45e705b81621f381267fa8df21794a6b29a9ae61029e5929ac3f60fc9b810ebca6a0eb83f243450ff72c9ad20ff9de543ede667dd83e674f50f36e39f760ff9d3d438d8c25dc83fe5fc50d76929a420f99a51434c3e66a450cf2e68b361698a762e54afb2be959528bc1ba0739975286ca1a6e19b123559b89286ca1a3549b1d097c25e14685263578a2e6c583fe73d425f14685269068d5e09749fb6b483e66a144a327e84a27b58d527b850cb2e6816e47a8fae6cd50c70508b4a57083d140dd63694044af12b93c10ebc3ae6b94adb2b694853eecfba0fd83e67494fbb72e840278d452b14a8d3f8fe925d2b8c07e023829d255c9e2555452b14a86aa55293c62b894ce5f8826655595027ae89e217189567904ae31aa8eb63b08ae114ac6aa14a83a12b8d3c62e3958122ce0c20ec83b60e789f1186cd5a7ca44431de888a24da3721868d3e1108ae222c438b40d8389136cc1a1364a0f27f8a0d331caba3ee4aeb1218ae92fac5022fa45ef1408cc5114c062114449317a85ed016c4920164c130248c112aecaba0084cdb8d2802116ac26e16a413b3148139095ccda095482f225882d18fc63e08c50c31f490b30258161428c02e17d85ea559509331a9791421d30e0df420b1218209420d4aa508507765b83f665a40d3034804d41cdd7e7c3868e7c0506367983f666c505f5a9905e72c840277e505f0f983f673d43ef99d837663083ee5f94fd7263898a3f5931262f505701884d940bd6e25b989a13f5d90263f89a136fd58e13245673918fd617185ae4f0455315985525674c9f3278dbd409c7261c699e1407c0c28f14bef00b96312a7ca9e4778bed404c7b668b4fff49f885b21682313fad62a213927d3f9c1da8a64223088804d10ac9aa81084293f6c9aa6834fd74ef802e5544baf28f8bad1a6dffe957940514ec53a1a64fbf0ec8035234ca7e3bf45bf08c88d250189e2579432700b85be0c94a0f28387723a64f5b00b96450ccc3323ef856e591469b1a693ea1729409376c5f6247c5c6584469b17885ae4fd463b00c98d5136ca461c68a9295b445329187265bd42c700c9ee508cd42e60282be5b182c652e856e08c438f264898626781265c9a15a0a742bf43c960a50b85c627882be114838e1a6a63a091865a5b2946a572438f58290f250b89e211485c690396ca1a6952a46983ca0e3445350b82323d6425b09682c737692c1096ce6e50b94ba08cc26643c960a17182325b2952a540863a0f28956782423343c960a17192c205391ba277a0ae6ef866290396c226782ca0b1825a5b195ca26e8d2208c957a11c855211484da43a9af65aa891e408423308c8f1d3f4d4ea0134fbb3cd8d8d3ead6ce172960d2d1cb4617a990511fd2ae11f92cd3e8da0a67483f26594f9f6599b6e6b2868e6e24b4f2d380013e6d60e17194313e5deda3569f65117d3724df92f24ce845e4c54f5f14c87e61389a293d6d85e4b04f577e89e320fd9f293d2c08e01f8f470a782751c2c0327df402700987093d0c0268f545ab00985a91c7c0261c74443009844107ec02607e4e630098e61064c026064428300982813cec02651445d700985d5066c026066486700988652e0c0262e0481300988113cdc02682c4f230098fe53c7c0264324ee70099139382c02638241b300981b13b8c0268774d6b0098d69)))) (q (q (q (ReplayFast.packedGroup 6 0x15c85769188d5a62b9a0501dc0ea0028a7e06383b21a7811201d97065c281ae65141132a5867e83087ca121994a14384160df8f7e3f2857215d8292356815d01dc0ea0028a7e06383b20d7869e01d8112665871a5c6994e5c581ad044ca9619f87be652850e16284160df8f7e3e18fca3fc8ff6195865238882e60ba992e89181aa868a3321fa995e121a0122b1857501dca9603a800a06387820ec869e04487be652850e105837e3dd8f8640290666538a461af8ad201d8d5a64c815f62b9961044c00a29f83b20ed869e1d68112652970e5c481ad044c58a10594e503ac00a29f83b205c970267799b25bf83f206b9941002c18e1e081721a7800a03a8112073815e77982da0ad9dee1c9a1127a091590adddea02b8a9619f87ae8309df2121872a8ef89623c18f0a69f8a4e3fb9dfe0e188d218a8dc217e415f1e083f27b284161a389627b3872a1eb9ed1044c0ea002818e0ec83b61a782b6044815e6c042b70028a7e05c837660f9ad206bc092179415f1e081126c1858a105868e6c287ae6c3811b0769239044c7821ef87ca8ec875a189811a04481da7bf861a7ba411b1ca90267bf41130248a7e490841662485e503ac00a29f839e05c9ca675e9d4e604980e0d983f21799aa5002c18e1e0839e05c867e0a681ae00281ce015a29a03a81127619d521eba0c20469d8a121a5fa3c28f0e3be8fca05785820b48d5a71198ae76641131e0829a073a29a015867e0b683f275587ae830879e756848697e872a3c28f0e2068efa2378fca6eb815e0ce858204482e6356a5e23129d6903ac18e1e0829a06b800a073a29a01583b605c869e19f8a9602b80de3c18f0e2938fca332838680d850a0d1a0c203a8d4e35684260fc841e0ad8c4a7cc442778f9dda37e8ddd0d1df220fc9e2906bc29a06387821a7867e1ef87ca8ec848606b80ae01b84261608d4e3568345109cfc63f3900a3c4a11297e9f8d01bc50e01b8cc90d1c18e1f287be1e0869e0d18c4a7e58fe67e7434706387ca1ef87821a783467e59f9e13e9fad0d1e3b2189809229f86d506be3b2189848606387ca02487be0a68a7e1e0839e19f81ae10985823538d5a0d186d73bd85e5109cfc63f3900a3c4a11297e9da50d1ddca76b84fa76d41af06387be1e980922cb88d23aa8bfa2fc87068aa8825002c29a06387820e781721a7867e0028b2e2348c4a3aa8bf22a381ae6aa9ac612e8d5a1608fc63f3900a3c4a11297e9ab21eb9ab506bc29a19f83466c99b5a6b684ba35685823f08fce2938f1206ba5fa695a1a26d2434702b867e1438cca3dd8f7e4028fca844857215f8486356a0c26da400b0a6818e1e0839e05c869e0029ada6bb9aa210ca0361a38f7e3e09ade3f28f121eba5fa1b5400b0a6818e1e0839e1a7867e0d1800a6aa9b2602b841e332850e22c8f7e1218739002c18e0e7869e0028ebe37e87e66ab9ac6162842635694f11f9c29a1e0867e107a0361a38f7e3e08fca3c4a5fa1b587ae6d19b6a14384ba15c434719f9ac26d580ae332850e1058f7e1a38fca6d98572121a0c1002cef22c882b20a687821f99aae16284260029ab21eb9ab60768c1a493400b1c9a11201890064068f8a3c5834600280e51f9c29a1e0867e107a0361a38f7e3e08fca3c4a5fa1b587ae6d1850e15c857e12184b612e8d4e932a3ce69d46d719f9b5e6d2a0c2143848615c461b105868d13ecc1a41540c7484884e507402700980c508ec6ea863823d063c18e2e68ebe8db8a7e8928dfa0e783b20ed81721a7823a08c84fa14c829e228809a93286429508f5e5eca58e24a9d8a7a69f265349e1114cc16e18686d635699fa14c9b311b5c16e4869eb66b5461b05b9a066cf85330a691e913ec16e75e9ed66779de67b79b0248681ce2b18ca10addf361869ec908ec18e2e68ebe37e83b605c869e08e816e0ad83f26c19b5a6d38d5a3e642b705b9ada78f9e3230b9de908ec18e2e68eaa8db839e0ec81721a78e6e08e89ca0ad8be61718a2d0adc34e14c87e63ce86420a3845d08ec3f2162869e0ec818e2e6816e3aa8a7e892839e0ed834e08c87860a788a2026a4ca950821e3d797b2593a58e24a8e963d0864e6de418f0e783b20ed81721a7823a13a98ae026818e0ad83f610286d6466867e0a699ce671993e66784ba356a23a143857665a8fc2293a6850adc2b677983fa67a42b70a699b60fe816e651418f1238d3a06382b60a69a39123def20a69a110adc67e063829a0ad99ca10599a9063dd7e77e99e67c383f26c5a23a0639bed0adc29a12e9a3266a8d5a1438a96421423b0ec817208e829e0ad848e29c84f9123c2b60ec823a0a78172123851613ec69e39b84fa3aa845d13ed1ea05b8fae4329dde69c82d64b9448f0d982b60ec823a0a7834e13e869e39b82768e88e963d0848e12042b70ec823a0a7839e39b82760cb845d063c1c2063423b0e783b21a7809a0ad85321f984e207aa29e08e42b762b839e0ec81721a7a196283a40e3ac827a77782b64ce9612) (ReplayFast.packedGroup 6 0x1b8b9a3aa818e37e8df23808ebe8dba4c2002869e39b867e044815e21e81728e88aea08c82e68d3976a05e8f420bc81067a187860ad83aa11781ae09682da0a6979601d42e726688060c142b708ca3a28d3976a05e8f420bc81067a1878611781ae09682b60b6c9fa6c042b714c829a5e5425b6a1829a64d41af11f85b20d641731a7800a111806e2e68e023aa818e044815e20d8dfa05c415f05783525ea41134698111057cd0227586fa8a8899a2cd8b96942a312057418f93ba24905cce2e8db8d022e697aa21e89d605c815d01dc0766ce417309d80f604289468c2829e0e6a40a0f08e0e1cfa6fd057c27603d810a8c28a420e687f64bb83c1046e58e19a411334081422ce93067f999824bb8a7a2b7875a042827501bc00a5e4869e469806d01dd9466aa9b26019c432019406f01d806e0029792050949a1118276044811a271815e21f810a29090c5057cb4a21887f9046c4460029792050806e01d827604491321a78cba2d890e2046887e05781722728b4a39a417323b890e09a8dce20c415f7499b520ff9f2d046c00a5e4949a1a7810a89590c625d87aa39a97b22c68ec9044c8822b780f637340eb420925648c4077002a3665e4406f00297928d9800a12a979205084461a791325d5806e2d8914a5fa8a6e0c1825a2d7406f00297921a7975611184aa44c806e14983be43c914a9608cc25fa830609d864e8958e6901bcc2630690f1002c446002400f7b683fa6c0400b05c83b2002806e0039062677400f1a781720638782002800e0ec839e01b80762a5867e03a99b667299ba102850e64f8112046837e3df8fca15c857613a8d5a62b99cd046c1720ec869e063800a01b839e01d80ea67299ba66d840a64f809210ba2aa41d411312184ba4e299cd03ac78200383b20e780762a580ea67f99ee0fe850e10599460df8f7e3f281121218b0a4e28a0268184c6125997e3de99d503ac0762a5867e0fd83f2684995a143841616280920df8f7e3fc86520baa2aa65d407766a99a20fd999d01bc69e05c818e1e0800a003839e0ec83b601d806e0fd83f204680ea7689abe0a680920579daa8a681c28aa9bb9057c29a19fa0c21ec848676ca5fa3c38fca1608572356850677084e675d40eb0fc83f61e080ae05781ae10580ea1a3848612e9b624e29fb906bc48e0b49f91057c0ae830848603a848e057a5fa90987b27e6415f2a5867e3c18f0e2938fca0e18582140850a3569eae1459fa903ac67e03a411b0fc83f61e09d7e7bc9b16105858a41c87b20469f0501bc0761a781720638782002800e0e7806e7b69eca75e83fa1059b020d2a0367b38f861ec906697c9ed101bc00a05c80761a7818e1e0800e0e783b20ed829a01b9d920fe9aaa024815e761a29a070a2aa6ec415f0e7800a76481721a7818e1e0800e1ec81ae762406f0a6878219f80ae0b4815e830848601ba4267cb87b20ad9f25057c67e7d19f220fe850e105806e33289f21218f7e4e28fca7d38d5a15f40771a781720638782002800e0e7867e01d9de67549e0a0a680ae01b8cca1218f76830900a8449e0d01dc00a05c869e0638782003839e01d9dfa753840a6b4815e06b9df1057ddea1ec9dee0d29a7e10b9dfe63d9bc101dc00a05c869e0638782003829a05780ae01da42678d82b678b87b278a82d31c9a112018a6990ade5f28e4a5f9057c00a05c829a1a7818e1e0800e0e79d621029aa20579d561ec9d5a06bcc2644c415f1c9a1128a6901607681c24229d5a6eb88be63d9d6501dc67e2a580ae143a47a01b8f7612184b612e900a830a11271498ae791400f0e783b20ed867e3d5800e01d9e167579df629a8092057806610ba2aa6f2415f12184ba4e29e5d01dc67e01d9f667b59d8e0fe829a14380ae1059b320de80660248f763df84864028fca83083724e2857e7d08a3a7db806232d86c501dc67e0fd8a6a7c39dbe105806612184ba4e29fd5003da3267e83f6671400b0ec83b605c8a7e002800e67e99c65cc972e0fc81ae655400f003800a0ed81721a780ae01d81ce015815e0fc9ed67ca829a143841692d80dd057c05607380ae19f9e1678c9df60b6829a14380de3c18f0e29388de3f2a6860ce85726f282e6121a2468cc40770028a7e0ed817201d83766b9986206b4077003800a0ed869e19f8076932a3b269b9b126cc9b4e12d80eb105806501dc00a29f83b61a786260d980766d398de17940770d98626121800e0028a7e0ed867e10580666c4989e179406702b829a14385724aa8379003c00a29f839e0ed81727639d5e60798220fc81ae6ae400b29f839e0ec8172002800e5bb99a266796f20fc81ae64e400f03a800a29f83b205c869e01d837666e96fa00381ae64f400f14399b619f82da057848600398ae13899ce66b8d5a1618512118400f143828e65e806e15c80660038f2d057d9b6932829e0a3997a12d92dd01dca9603a800a0ec869e01d83f267b850e105837e3df8fca0448486932829e918997e0b492d9044c67e)) (q (ReplayFast.packedGroup 6 0x39b8b560ac963627d807639a8d9a2678b32032830643784fe90281f609d82560938cba60a878901dc16e2458e3e241830a25f406f072922d019c69e00980661d191a63d2406701980262cf94464558ec22fe800a1a78e6e01b82763a5a4460239cfa11c97e24d98e2a03b863d01bc69e00980664558ae2058812e2cf8e9605b89c60e38ec208c8bfa3af800a1e289ca3ee8df224288e67a182ae0ef864e7e980b9019c4460198026002869e2fe8eca44c808a2b8894a09aa3aa45587463b980762d8806d022d1565118b3e92c8fba09d8e96911807e0238be613a9cfa0c7406f3ee8de643e82ea10e9461019c026002869e39b8c6a3e38b9a28287be3b28b3e44c80668e88ee63a5a4460239cfa18d40672fe864e019806e021922e8e99249021c17e5158186529407720580ea702806f6ea83e66f440677029f5e4349f31009c02601d806e111800a1a78e6e0198eaa37c8dfa2ae80860228e7609d809e09f8615022cb7a08c8b562848ede959864e38b844e1e1962e17197e2484941e50e8cfa30e87f1021c232042a30a8668e2e0a985ee0218ede959864e78e9b560fa9d29021c9460428b7a39d8af286387ae98a4067009806e111800a1a78a0a0ac963601980f6042a30a895839a0f08bd62c68af29278ec9019c06e111802601d800a1a78276021806600586ce022a446819a06a069899a752408b01b869e002844601d802602183e21e1888627b806600582768e882b202786323ac80a5019c06e1a7800a111807600980860f882768e896360ac8a0a19f808a0138e963b889f603e80c20c083c21e1899e2c68af23b2a2061209a82027a482121888627b844e094859243f8066754409f133a40a5f8408709d89de58d8a0a00a801a0b299c23a088f223f89120e680862cc901238787560ef8751021c91623ca09e2e490de0f08d4a1338d8e35097e1009c09e009800a044806e2d584461a78e6e44c808632e82760368eca04382a617b89ee17d939a50ea0f22df9cdd043c69e39783a687040db0218446002811244c809e01b8eb240d878a0eb8ac602ed40e4a48316527408701b844602796360ac8a0a002811200997aa21f869e8e8814602280160218eb240d80a62ba80ba902839a5f880fe0f040bb911a2f69a040a72828c4a4379562920a6820899cf9021c69e111800a04480265ea887e01b809e282808a8e891320ac80761eb87b62d58e6e3b28ee60218c4a35d8d6e1e180a696a96625f885ce43b936616e82ee0b880ba32140a71e18ca633c824e2d793563688dea07d9cfa029827e91640873b980862d7878617289ee321845e33781ce0a682d9027c446002811200997aa21f806e01d87ae1ed869e39b8eaa37e8aba027815e26b88c602280821e182365f884b216e8cde03b8c8611780bb036940d027c69e002844601d8112009806e5ea87961ed87ae3af8eaa37c8dfa2de8b8a0278aba21f80ba022878a04689ca39c810e0eb8d5a6d69e3e0fa9d2d043c9d61e583be0ea8b1e2a78a423268a1220c901216aa40902eceaa111800a04480265ea887e01d806e03f951e326810e891a25e31180ba0f0410f3aa800a1a78e6e099830a8bd810e010962e50e8b7e113410f39b810d027caba5ea887e275894e09d976a02280860298242027830a91189129028ede897409f2648aba0bca33e0f0901e0e48e9d021c016021a1f2300408b8e88f423a54027002811201d806e111869e20d80263aa8dfa05c817a09d89c620d823206b87d6886808a027829d06bc76e2fe80c606b883d05ec9c64038aba8e8817a8728f1e26687d6027a21905ec17a13f8c0105ee42a411809e1e4899a1db81a60c1417301b8dfa2ae8eaa20d800a01d84461a79132057a3a205c878605e84fe08d8e963d08bfa03181af171864e113417b2ae81728e889c68f297e223c85220c088ae266879105cc93e1c7415f01d806e37e89c609da132046c06e37e8eaa002869e39b89ca12c810f0c493c5009c06e1118a0a20d800a044807644c811a04389be057844e30683ae0ef903635fa09e2338eb235ca09a2cc8bb21b692b226fa5820098d19057d6362cb89f61db9505043c446002811244c811a01b810e312956235c83ae306844d043c1121a7800a111913204689ee01b8a0a20d810e0eb83be40d88ce3ac89ca3b98cde1e1411b05c885e2bd940d043c446002811244c88361a789ee04388ce075885e0e99ad66aa8416543410f044869e00289ee043844644c806e28292921ca88462b18c864ac92c64b292123ac8b8e272864a0218f41043c446002811244c8c1a2b0806e58d80761a7817a05c89ee0578eb204692c629e8ac60438efe544924105ec1ca07590d505cd2ca17d9211057c44601b82b2002869e27b895a272a4469028c4d046c24e046895a4b18ac64a4411b306883605787d6266876e0c189f6046415f25e830632e878a32b85ca17d8b9e481411b031878a32e8cae17d9f81044ce2e01b407701b8446002807638b811901dc446) (ReplayFast.packedGroup 6 0x1a0813a1f88992263817a05f818e62b850a386814610298b263397061e3849656a95ba55187269bc8fd5051c88a03a86825d9814656e86ba56c415b0ec898a25b888a03a868204e87e20a888fa23f853e264898e262896e05e817e063850a05696be102973a0a5902d056c88a03a86824b8932a42d815a5d9418f5d4840a622417f620840a5d3417b605840a5d1413b0ed888a03a868223e88e205e837604e98ae363817e0fd98b262f98ce06383ca0ec97060d2839e605418f05e83760fd988a0ed98be356888a03a868262c95fa1c983b25c1417f23e88e20ed8d8e263896e386817a0dd888a621934a6309912163961a1788dca07f800a646413b05e83760ed888a03a86820ec82a205f98ea62897ca62198fe5cd87260a5813a163933505fc3f604e417b024834e034c39e04a97560ec80d104ec3b622280ea1a088fa23f988a62c988262f83b20e782a25c196be14f98161c9850a4c9411b1f8813903ac11a222a25a23d88e203a83b60ec876221b8449058c16263083fa5d640eb04680ea370888a2a2889223d88fa23888020ec83b600284461b0948e00d83963418172374991905cd77a102991103ac3b623d88e203a83b21d840eb03a888a0468a8a22488fa23f88e21d081723458d0613b8d920aa817905cc88a046a25a1d087ae26388fe84f817213b904205ec00a4ae4173830811903ac17203a83b623e88e2363817a263896e386811a222a25a23d88fa23f88e283084e205f83760ec839e1b08762150816221b806e2bb417f046888a896898a25b84c21f7874221b84c223e88fe0e78542112806e0e580262ac943505ec8f622288e2200811903ac3b605ca59e138811a22288f623e88fe2388d8e943817a03a98a662792ba200802611198a268698a905ec11a222898e23d896e238880238640eb22280ea11996ce05e82024de417b5f38d5a5f14173046898e22288f623e88fe25b88e205ca0c242e88029bc839e38698a2621934a14f817a609417305c988a046a0c2102a6f20ec86c25d44173263896e2d58e1a04688f623e88fe238a0c242ea6f20ec839e1b0876214f8172102863a002a6a505cd77a5d3976e05c974505ec50a57641731428d5a57641630fd83f25dc415f5dc98c20b797c9051d75a374977904ec98e25b8e1a04e81462f2944a057840a5de4147222968650a8dd62da85e2630413b263896e386888a04e815e09381465a1415f2f2944a102973a2279765051c88a00b815a58e85f65d6413b5f3977a0b798cd046c3b623d88e20ec875d044c3b6364410f371813903ec2da0fc90fd03dc3e65cf40ef009803200083b213740eb51093e215792f5036c15636040c35ff9802268407738b807502ec10a863409f17285f64fb4077111809e01d8d029308b9a05b80261378a7e0ec8e8a0ed8f3e09da2560a797b223698ae24a888244f8789027c0762e68e6e0278a7e89280ba82f88ee24583b20ab827502ec09e39b80760ec83b609da2562368675027c03201d8b9a05b80c2892809e036823202e8c1e0eb97aa1d38e6e09da256220a66e19d40db39ba0be09d89167a1888219a40c305b80768db8b9a2998a760eb80ba838a40a2ba8d3d02ec16e00c8232305818e02740772e6816e98e802601d8b9629f84de2bf80b9027c5f20fc809d02ecb06012409f0f99a9901dcb2e0098b9a8db816e1a8865a01d8e0601b809e151a40a2ba80a725593c5027c0261a882462e6a63a08ca36e05b83b20ed839e3618b4e3e8809e1e183ca1719af279c81ce0bb409f1a8865a866829e24a88822aa86427c29eb21429db901dc0261a882462e6a63a277816e01b80760bd82fa1fd83760fc83e60f2977e5cf8c821e183b2805407705b8b9a00986a24338b3201b8e12091a63a01d408b193823101dcb2e2cc914a2b788225ea83b262b829e1e183ca171863e794406f0098fbe1d9406713f852214a4027009a4b211180261a5806693181221b4a20e9a8806e39b8786117828e91883ca66340671a7800a009806605b806e01d8fba272830a911826618c878501dc76e31a906a209a5822ab871501bc066009816e1db944645589d60028eb201b906a1f38076209a58223a88f63128e4240897267fa944e3c78c0101dc0263ad869e90382b23ac8696511800a048a4c688386d20298aea13f97e101bceb21a7a40e019802605b876e1a59446002905e01b8122931a2aa9a8a20e1b4809613a8786221807673e932e11c97e264789227354077819a68263d87d101bceb600291321a78fba3aca40e009816e4558066809806e2b88e961e2859e02e8e5e2b183aa2be406f379816e809a40e1db869645582761e182ba3a5a446221808e93a956e918952607091e1019c026002869e0198eb69038eb2455816e5118b3e92c80763ee8de60ba806e0c28e9691188f2099808e22e9cfa11e8d0e24c406f0fb816e45589da09d806e2b8912e05887ba21fa6b67fa810a36d8dba2bc97b101dc69e00280260198eb69038eb22cf9156))) (q (q (ReplayFast.packedGroup 6 0xc7953e1c240130139756004404f745806a7228072336801201799fe7b680aa7d68ba65e4807e01381de0ef9f661cc8a4a2a4a63e0a38f663db84fe3cc90662b387121c6a22e7d1828a2a086ea226821101ac06a7d9805e0ef99fd01ac01201799fe7b680aa7d69d162b08a4a2a48c1a01a8f6e4198aca2b38f9601e9f7901add160d8806a9a89b3502ac0b674584861d284be0089c8a02081ea1cb804e5e4407b1c4871a1669f45017df5a004807a5d59d160ea9d920179e1a2f4841e9218f823c48b2a02b80e6037884a217820d01edd167d68ba67d987322928a921ca8ace4228f120ce40132e980aa67f801201f9c0601e83a60ef9f5a1cc9d921da8b2a1d19e1901ec0aa67f80127019d1605ba6b61e09f460e99eda01e8a62764a46e21d8f7612184be1d2900a72285962268bcd02ac0127019d1602a805e0c7944605b878204580e29ad9f667d18a4a2a487260b4a1124058f6a422a63e0d18ad1038c3aa764a46e3dd8f624028bda0389f467228a622f3808e0d8889a39941177018ba67d6a58207187ee49e802e48340e30ea8bda7b69d927d184be55640137019d166cd834a00480e267f831e06d83aa764843630a40e30ef80130049f467d98a927458a4a6cd80e267f872697d8f16419831e2b98acd038c3a62e99d9291b8f86419831e54f9d167d98a4a7df825e5ac92bd004dd167d98a4a6cd806a0459eda0d499fe06d80aa44a8372722801203887120d6859a7de40137459b3601a833e3c18f0a0048f62077a63e1218d96613437301a84be0a5910298f435b7b68a5e0e08f690d4deda74587420e99d9221d84be613859a722434b7019b360459f5a06f834a67f80b20e99d910d2dc067d69b3606f81160d49f667d69c0602c83490d4ca4a2a48c1a1ca8f010d2c3aa76440b302c84363c9434715a9ed90cecbd297e431f00987090c4cc5231a8e590c3c90227598ba973928d0c1d7fe0f998d50c0dd367d883e679542ff00ca40e027891e90394350bdc15e0518d5e0fd9031016c29614281e23ca8fc2016802e15c42f33b184ca3ae82f650d82f60bc8cf235d8ec63ab8ca639b92ba8948266134a07207d98ae42483561c785fe501942610a94390bdc2f233c8d763b18eba3ab8ca639b802e2fb8f5a49f8a565928fda26a832a43990f64d1a05a41482661c7a07217f81f687688ca22a42f33b18eba14e413f111813601984ca04f8c7631f8afa44b92ba09984d2092872a07683d504fc4460198cbe0b68131019c06604dd7920f484465e4813e04d8dbe4ae42ef4388402102973d0bac62600842e70b99e6e1029af10b9c3f20fd9b9504ec726798412368f9fbe7f69b96771813a095404f01f812201342e323ba2a5036c0da3d442830a080820f042530088cee3648c2234c82510b7c3ba447840a0fd9ae10b6c53a00c42d73348cf628d42cb0f4945a871423b1eb82390aecae20e3a2aa56342b7138861d09ac3ca1e14223088893e09a42b320d87da452425729182550abce328d895f257b42ab3fa82310a9c60e53f82fe57942a3018872602b8f729a742932e1807508bc88a344422308b82210a3c52a55e425b428849212b42571c98a960588ad1094ce8a39d8e15093d0fa04a83f61009cc9092d56e44884020f999c908dcc7e31a84a902fc0be395422774d83fe6df420318e97fe100991907fc03249d8c0e95741af28683f240c418f7c6840a6c8412b59c90f9019c12a883806503ec0fa0c341730a792b9003c00e05c417f009953d003c00e0fe840a779400f6b483f6003417b3e190663dd900a1c9a1122d98bad05cddfa6c583f27b641631c9907e422900a3c4a1120559159057c4a205183f640c9e5e3559e61056c97e416414704ea57a7c58d527c3413b04e9fde3569fd904ecd5e3559fd5011c04673c411b00986a1013c0b601340d30348e22111881d034c94a48480d2449811a2a9925d046d87e2198075034d2ca15b9211002c88a002824e051400b03483b2046813a02483b60e7815e056800a111a2aa23888fa36482a229f888a03a868226288f620981622348c722fe4163263889222288f623e8abe39681fa2d38d0634a415f29f80ea26288f61ef8c1231ba6be135415b04e80920ec811a0a8899223fa2aa5fe413b04680d20ec82a222280ea1a08146002863a38b837604e83f22e897525ce974e0a482d616392e5051c11a0ec82a24ae413b2f283f25d9815e5ce411b02683b22228896290823d034c88a225813a051813a22280ea1a0898a25b8162139811a22280ea1a0813a05884e62f2815a0d380920fd80d20dd41635248139057c89e5de415b04e888a03a8682225815a51284e6598415b2228896051c09a138824904ec14662198a222280ea1a098ea262896e04e87e223e88fe63081620dd839e14f9826142815a057a53a4f4415b0e79826628888a03a868263a86a662b81722968c8e142a3665d5990e5eb8a9a10d80b20e28b2287141470e783b205688fa23f853e262896e22280ea) (ReplayFast.packedGroup 6 0x793ee00c809e247808e2d0a63a153408f00c809e00793ee24785ea61f80a5010c0762dea1c6010406f20a941d012c9c65888045007c44600c85c6007804a0278bc61988cb9012c2fe1118bc5007c04a01d8b7a871804a01d8b7a0a4803217185ba39b8042007834e3088f2233993c5012c03217185ba012987e4f1404b39b803216e808e11185c62d0804a838a3864f6806e0f497560b2897292ca1c68d9801a00e89fe287947690e848224382b220c8ade389818a06091f9023ce6e32f89c692f80a633984462d0401f0a48076011801d01bc01e2d0a40e1988e6e32f806e13b83b23d1406f36aa13e01b401f007801601d806f05b9791007c06e9038662008803239b9742006801e024809a0b3808e0ed800e29a8d5e3c7a315023ce6e5d0836e01ba40e1988daa008803201d89c62de8e1239f822e396a3062fd80d62288965021cd5a79d4047010811a0ec8026271804636a866238484ee3d14047010811a0eda666111836a0098fbe0e783b20d9834e27182322d3824601188a20a7a25632682b613b821e2698cbe2a885a62c08e0a08e867a2de80de2af82ba563a2f68864047011878617183ca50e99d227a843d011c26a78140432718016011802604080429538b867a38132455880e2cf8de602194460469cfa19e82ba9494087009a5e603180860348275010c016011802604081220438b4204c87be1e98b8a045823218989c6046808e2b8838e455a2aa4168e9a0108df62fe8de213d852e091864e7739e721069c29023c11a18989c60398cd637d905a7fa808e13c882e3259479023c08e02c40e700989c60398de1048c9c661f8ce61f28de213fa44e4d492fd043c01627180460098daa3848cd6040a3861efa40e198a0e21898696511827605681fa931848223f837618e80427a183e65fb8e525f74103011802600589c65e484de2e2810236aa40e1988fb23848cd603e82761e28d5e0eb810e0efa25682f41035e48b86011802613780162718b42339811a3788102039e5e609d40c758589e250e40b71e69641011c44a004cb860fb9792301801618989c61e08dc2011813231f8c5a31d824e2be869a0048a3e2c98b6e4258f1a04f84ca37b812a7fa87a222fa15a0334047067a54e07f40431dba595005c04200580e6815804616f801603989c684f80c601080b5045c3060dd40b713787a602d8e4663597264168e4e07b8609039cdae00580c60108e4600c813237d8ae9005c0162e18115014cc860718ce9005c0c627180163868dae2ba401701080162be8c7601189c637ba31d005c04213280220398116316813e37b8b52048824e010912e0fb9792271878204a87a204d801601490be13685661708d7a37941375e489c60fb811604f8dee277972104ac9de7fa90c1048c76e2f782d617741170108449039cc7e01089c603980f74ae82ba13240e701080463b580225e48b7a2e28dfa3cd92ba132894a4138a25038c37626583f203d404301080c701183a1010c02628c80e22e182322e2802213787be1e9830201093ee16e800263698d6856a6a2031812696088262ab8e99010ca320118041038c02604c803203880a502dc9861a180c101bcb4600c404736a80b63aa89c692f8b7a0089ace39f8e5a8388476384a40e198a54e276804601b815a238888a08b8456094406f6a0a3fa82d404701180e603e806e1229a81039d446056808e98140e32a985ba4fb40df251810a1bf8af21d740b7953844902cc1e608f8cfe97540630ed839e02a818e02c80b61029a3e7ef9fda7718122018872602b98ae0b480e672781563c181e20a89ec2140851502ddb6e6e59b8a6599aca294872601880ae2a5a69502cc0b2102829a65940b368f81220a598ae72740ab01d878238b8fa26bc9e4a7819d6e01ea11202b825640182d2293855e9a7407f0fc83ca3e7407b79883f26e24073180802e56785c218a860501ac51a92c8131017c13692c8446017813600c8e22301800604c8c5a3a98eae9a98c7604a912e2be8b262a4806a092872a22f907a41b8bc21fb8b3e379406b0018b260e9a636379876a517405f04d805e962816d017c1362f887ea00c8e2230180065d5812a04c8b2631f8c7644b8afa2a48bc24278f1a22f872a9a88249013daaa0fe9d51001c70a00980067dd870a013805e7cb8e4a3168ed62fe866e9be86724ae827e7a2a2ba252a1c281883a603f83be0ec819a07a8281017c68a7b6404f49f831e013805e67f404f01381ce6cd405f0179c0601380067dd806a3e983b25e4406b0139b360759f59017c04e06e9b35004c0060049f75013c0067dd804e70181ca7d68c5e112404f0019f7663d9f5a076a6a267f40133168709001c0060e78011001dd9201a805e67f804e7d680120ed9f66553872a01c9c061da80b227980065bd40730139f5a01799fe00483b67d9872a01a80726cd8ca25d59e1901cc01201a805e67f804e7d683b65539f661149f46028a2a901ac05e67f804e098405f0ec8013004804f)) (q (ReplayFast.packedGroup 6 0x39417363181b1032cb6203240ef05c80ed077c1268098111000c00225a40b700080b5004c00200441c300082a506ec0020ab41b3000927d06bc00256741a300084ad067c002159419300097a5062c0020c941730008ffd049c0020aa41130008a2903ec0026fc40f7000a6f903ac0025c740e30009c31030c0023b640bb00095e5021c002501407b0008ecd017c0023b440570008ed5011c00219b4043000949500ecb3a0f69306006803a3ed401f0108056000801e02180425fa886e54f97da06780025f68986264897a83086820118baa4318061007c00201780861f28b762e18c6631aa1c602ea0c20ec801e2ea8002057817201e401f60e801d02ee1c60008332137405f000834e0d580ba1f28c6a01740bb0d383564559791021c0022958042267808629e8b7639f8311021c002010899e261899225e80f65fa953e31790c65e48a8a064405704990b1010c04231a804203d805602e80860d582ea0388e1d02ee0c203a8626387408701080562e18b7629e80f63198c5203086ae3cd8e1e8a089de09d405f137803203e86924674057000804203d80562e18e2e0b684dd015c04229e87ae03d80561a080022dd834e3988b161c48b860e783b2314805e2e08e7a38b8baa3e88086324807a3ea40876d09d9e18ba0ee7d881d2258407b28684a20fc81ae0218079017d6ea40e405783080421f083b202e800205c4043010a0c2015886e1a087aa01780bb000a1324ae405f00080420ec8171015c04201780568308b1260ea27a0448cf20ec82e21a0405703d805e0108c06057839e0ed83b202e849a00c9d9e682862e0019f6201581d228140bb000805e03d8cc28158539017c00213280f6330804283080a20d3805e84d8a6e84a98ae1dd86823b8a50e02c405f000805e3b3800a2c580ba02c405f00080422a2a0c203d8b1260e82f20628d8e1dc890e1f789be1a094b64ae404300080f65e4806605080421f78a6e26f819e029805e3b382f2505a1c5067c0020b68519010c00203d979252687aa54f804200c82ee43140c300080c22768baa5e098020ff98d9030c0021e780c238791862ea40c314687c238780c218e83fe5df418f250895d062cb123314017000815e005817362b817103dc0021f180f503ac88a03a8681060c032184416b06897a9056c002318414f0008a55051c002127410f000964903bc00258940cb1788005027ce86446407304280e5002c0020328102051811a039800a1aa825a0278032057892e154807202f959e34890ea26e940501cc00200286aa0328102027815e051811a01bc00200b943623086dd002c002051853a0328102051811a01c85fe04583ca03b800a01b810d002c00202f927e3689406002814e3f88f92104840e2d5835e017406f00083ca00c802e1b792121569ee66f99de6392953e061814201b40ef000810204680725d582fa00c814603983ca78992ba3aba27654f8c6a8459e16784805e1ca83b21a08d65035c0021b7407300080ca035826601c80ca04086b27b28eae03b815d035c0ca035811903bc00214740d700080721979e0a0f285c1032c102051827e0b0866603b815e02980ca0568169032c14604082c203b80ca035416b35186660b0827e0cb86163bb839e39e805e29d8c6a128415f0008341056c46e17541572f8a681051c002112813700080e6046a54e3a98a5606ca4ce04d940631885c604a41370008a5606ca54e3958ea600b94261ae85ae04ac0327d4411f000811e4ff41230009345046c002181411700085c1043d8c6000816a00b8a560cd92f20348103000844903bc09e1998e91039c00228540df0008aed035c0025caa30e88c40d3333809d031c00253f40bf0008f5a50240b300092b9027c0220278eae34b8d6a36440ab00080bd027c002027852a174894a3ab832299185560b1409f000894a24e8eae14a82420818e4600c9c95026c002395409300084a501fc002132407700c804b0008699011ccf289e4043050851a080a2ea1ee8ee9007cd863648d323a1401712882f605180160078d5a057402706382c5007c3f679d40170bda579000c026000400b17185a1000c042000809e011800a37695320f293ed002c042005801e00280620249742012816d011c042005801e0028062024816e01d80465d04077007800a01083b2674801601880928aa9bd6000809e37681c248740030ec8001018c2e65f5400b010a4b252c86260f1800a00790c60d9836a11183b23ef8062027a43a0264043005801e01a40170098e2e007804258b98d66368002121807603ba15a0ec87ce00581267fa87f6032a48a3279111010c01e010802638b807e029c09e026cdda50d408f79583f26df407f01d878200098da63580ee85683b21f287be1f381267489f520c087f6288862e319a09d010c02601d82921e0801e02380420e783b20ed8fbe012a0c28ec807e02a408f01093ee01d82923ef804a0a1401f00c809e00793ee247808e01d8b7a17a95568718045023c446) (ReplayFast.packedGroup 6 0x35808e0578d2201d8c0600b810e01598f22ed910a443908e42b806202580e601480b624b8c323588b5609e8ca632f409700b807e018809a26d8076035810e63c910e42b91062b5808e0578bb630180b20998946042818a0f3a50e03b8c4207d8c3e24986b6229406301d80d601f802e04398f2442908e023815e0258d8a04895a232986ca310904a0184097035802e043808e0578646039984205c408f035807600b808e04398f2441a04e02540a30ca8121025c02e043800e22d8059023c07e002a17a02c406717d8005018c00e01640270ca8171005c02205740137f69a3e1c99fbd003c02604080120ed83b200384c205b83de2e1801e04b80221f48c7e005400f04080120ec8006019800e01882de31a80760234063003810231f8c6e01d8061003c1020098b4a0038c7e31b8e15003cb4a050801201980260258e1a29b8a86003a0c20288cfe322400f0ed80aa0ec800602e80ae039840a0034097019810200483b20858b4a0ed8b8631a93063cf80d9004c10201980260048b4a025823638b8e15025c10205080263e3874658f816e0258c7e1f44013004816e05a40eb0678005036c17202e80ae03981b665c40c723f90a502acab67f0406702a80660398172212885e00982be2e1801e807811d02ac06603980be05c406701988360408b860078b1681f87da1d68776856406701980aa021809a05c8842047822a27340ab019817200b80aa08a80b1019c1722168099009c9c22718066896802620d817202f80ba03940bf2158099019c02601d89c60198e0205c816e137930607281d6699406701d89c605b851a5e48dfe0198101014c0e62148099009c076009814a02f8052031817e14640c700983b2001840a01480760318dfe05d9a3d031c0be014817e32f405301480bf009814a01d89c227180be3809f62089808e89683b229f8b3a0e793067ed82169af92ee76e9c267f3875a16c80d902fc02605284aa0ec89c2271802605284aa8968006085840a7ec80be1d681e27f040bf009814a0ed84a902ec3b6451402701f80be0098076031810203a802204d815e0438d1e1ff80b903acd8a02c40bf0218027271816e01d802638080526df4027271816e01d8026146817e12a4027271816e01d89c289683b20e783b602b802605f9965009c02e00185d206889c605b807605f9b6e6e280766e598720099aca057817a2a5855a91e40af6d799526dc875a078405b50d802e02f40230088eba8988ce601d8b12016851a0ec98ae0c680b1016d38a58f8131008e2622dc8ce6008881202c404f25180e500cc83a047400f6889fb1001c0060038032033810205f813e05b40330768101001c102001804e0168c7e00c405b001804e00380ce31d803300c8519013c00e01340070038006040804f31b8c660334007040800e0ed80ce3178c7e001839e013803207f812a18b9b427679f8605888bd013c04e321978a00383b6033805331b8101013ce2e6518006013800e01480ce31f99fa016a366680405b3028231014c4060ed9991013c032682400f06380ea00180ae5e4978a830839e0148486013800e06098ae13998060169dd60fe9af502bc032063817203a80060408142014851a08d80ae10181be3a340af6a281d266440530e783b601480ad06fc1726d08c7631f8c5a0149b326cb872a2d680e69b69679063c16e007810102bc0ae0b1418300d80ea0638182030418f32f80a22a283b690e8e1a36a8db2015818e33141830ed983a00d80c24a7805e00d40eb03a810105dc1ce05c40eb03a8c6e31a80326d09f6268281d205c40eb29e87ca21c86ee06080ea31b8c666f840eb24d8b9a340a4c205d8e8a41a803603a9749060c6ee22288721f2809629e89021c086fe1be87360608b9a93081763a2a201060cc6a8ea80327049f6268281c605c411f047802e50740eb0c380e905dce0200d416721b80e504fc86e06080e5014cc7e033801e01480e61c8813e00680960598c6a0f8803215e416700184aa149872a4be413f1c8a2be875813d014c0ce0078172014a3d22334053033801e05c816605ba25a014817612a8ada07181be65141773f7a541014c05205a41671c4817290c8936338816600c817631a9a0a7d881c67044177033801e02b800605d8c5a0b1417705c80ce30181ee08081fa0864167033801e05b40af30181da05c80ae03381763168c6a001801e0f0a25a1c8a43224d87123388202081816607b81fa0719c09081c8ce05c420367d9d8a7d79f5622f8a3e41ea6ae2939e1291b8f4e6ff417705c803205d9a0902bc0320768c0631f8c6e317862e6829d9e0019f8602b8a9628f83c207f88be9ab907a4229e262938f1291ea6b21429c9631584e287341ff1c48182007872107ec17207181d26ec9c026948a3e26c80969089bc507bd9a268099f632a996d076cc7600c9a0a31d803231e9f62076817107ac26607940cf1d680ce03941e76388fd1078c72603940e325280e224641df03b81263d081dd06cc6fa))))) (q (q (ReplayFast.packedGroup 5 0x6402b894807d006c03e006802a02c81ea01f40630188231023c08e50940a302392f1027c08e50e4097212811d021c07202c40030458002021405f0178231015c05608c401701d9c1a9668015024c0d208c405301481b2019403b0d58039023c002064408b0038b99019c762039406321a80e5017cb1603940572c380e5014c942039402f1788005009d09215e4003000807d002cc060304003003802e009805a0008232002815e014810e2eda182441a04e22d4053030a645002c02e0008232014811e01d89de0098d3601580a6002810e01781c22ed863a7ce9f8620280e202c400b34d827e00286661be8942869886226080c68e2a231015c0a60098d3600b80020538052047827e01586fa250a1a6973889662d8106077405701d802e00281120179f61000c05a014811e009802e055810e367811a070a4020168076014811e0098156082852a01880a6070805600b810e44181ba2e9808a000809a8b98d1a06588ea5d58026828806685683b242440031e0802e05c80022c481521529b2e05686e27cf408b34d802e05c8b120ca812231f88d9018c0520478026055815e016802e0438d9e018910683d811a070a2d5018cd9e055807602240570168076014811e0098156082852a00b810e367814e09f84420159106018815e022c1c2274406321a877a34d89422c3809e1b9a1a5015c05a36789ba81380620298055018e04e00b8c42016807605780a6108405734d90d9014c05200b810e2ef807604681c2369a46a8d8405301f80521c38025014c0261fa802e04980620228bfa05c823202380f60158052061807602c810e062845a3398a2642a9099023c0767f3887e8c280b1018c05205c802636a80625ca8316051406308c8026351805205c80761fa8ea20578c36039806206a827e19998d26708992069900225180b1018c02602c807e09b8e39014c07e1fa8026277827e08c8bba0298052351a646002866663480c2670830a264894282281a5014c0762fe805e7e140432c680e5009c1720108076023802e009810e1918092443903e014806222386f202680e621b810a2c5801e1d64027025802605140970c58171024cbbe38d40530148231010c05208c8042039809204740170058059024c22a018408f00b81ad010c08e1c4809600b8092010409700b800a043408f00b81ae34980761ff8119018c06205c4027002802e0098d8a048405301f805202380b20028c0600380a604280dd018c02e0284053) (ReplayFast.packedGroup 4 0x5c8836009806204780172ef8ffa2358015009c0b200180261588023001815e008805a026814e007809e01d807e099a2ba00a85da11a808e088a07100ac07e099815e252814e007828e805a072731871e020804634d8199009c01e02780261df8119009c00620d809a441902a813807605c800e2548059007c0b2007815e0538091007c07e007a68202aa645007c00e016807e04680b2099800201b80d60a38d221568536845808d006c006026811e00c86f62ef801780a8015004c272079400b003802e016400702c800e02981720308076007800a00180ce0ec807200487da009803e02b803a0259f61004c006007800a033801a856400b000811a0ef80b2003805a16d8006002801201d9f6202e8029002c00e016811a16d817200483be2178036010800901ac336028401301d801202d83b601a40170058231009c02608c40c33018101008c02208c401f0078231022cc060224037301803502ecc0603e40b731d823102bcc6a08c40ab316823100fcc5208c40133198231001c10231b8c7e01d806a0408076007816631e8c7e31b83b200180120fd840a00f80aa0d980e902ac0aa02b87261d19b6d02bc74665940ab1d19b8900fde4a04e99d1006e6a2)) (ReplayFast.packedGroup 3 0x2003805a001800a02280c9002c00202c8006002817200580be00980760049f6202b83b205b84a9004c19e002800605c801602f8026007807600480d60068d4e156802a7c2401b0058116007809e1888022006401303f80f2009801601f8116007809e188801a05381f23d08011005c006009809a05c8016210811e06c802e02c805e01c806500bc1720138069005c01e0098076005802a0129f6100ac00e01e4017005811e00980560218051005c006045801e027862202680760058171009c006045801e02786220268076)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H1_R1_H3_R1_H1_R1_H4_R1.H1 := by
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
  have Z159:=zu 3 0 [7,11,35] (by decide)
  have Z162:=zl 3 0 [2,1,7,11,19] (by decide)
  have Z164:=zl 3 0 [2,1,7,19,35] (by decide)
  have Z165:=zl 3 0 [2,1,11,19,35] (by decide)
  have Z166:=zl 3 0 [2,7,11,19,35] (by decide)
  have Z167:=zl 3 0 [1,7,11,19,35] (by decide)
  have Z175:=zu 3 1 [2,11,19] (by decide)
  have Z176:=zu 3 1 [2,11,35] (by decide)
  have Z177:=zu 3 1 [2,19,35] (by decide)
  have Z181:=zu 3 1 [1,11,19] (by decide)
  have Z182:=zu 3 1 [1,11,35] (by decide)
  have Z183:=zu 3 1 [1,19,35] (by decide)
  have Z187:=zu 3 1 [11,19,35] (by decide)
  have Z189:=zl 3 1 [2,1,7,11,35] (by decide)
  have Z194:=m.sepC 4 (by decide)
  have Z244:=zl 4 1 [5,6,12,20,36] (by decide)
  have Z247:=m.sepC 5 (by decide)
  have Z261:=zu 5 0 [7,13,21] (by decide)
  have Z262:=zu 5 0 [7,13,37] (by decide)
  have Z263:=zu 5 0 [7,21,37] (by decide)
  have Z267:=zu 5 0 [13,21,37] (by decide)
  have Z269:=zl 5 0 [4,7,1,13,37] (by decide)
  have Z294:=zl 5 1 [4,7,1,13,21] (by decide)
  have Z295:=zl 5 1 [4,7,1,13,37] (by decide)
  have Z296:=zl 5 1 [4,7,1,21,37] (by decide)
  have Z297:=zl 5 1 [4,7,13,21,37] (by decide)
  have Z298:=zl 5 1 [4,1,13,21,37] (by decide)
  have Z299:=zl 5 1 [7,1,13,21,37] (by decide)
  have Z300:=m.sepC 6 (by decide)
  have Z308:=zu 6 0 [7,14,22] (by decide)
  have Z309:=zu 6 0 [7,14,38] (by decide)
  have Z310:=zu 6 0 [7,22,38] (by decide)
  have Z320:=zu 6 0 [14,22,38] (by decide)
  have Z321:=zl 6 0 [7,4,2,14,22] (by decide)
  have Z323:=zl 6 0 [7,4,2,22,38] (by decide)
  have Z341:=zu 6 1 [4,14,38] (by decide)
  have Z344:=zu 6 1 [2,14,38] (by decide)
  have Z347:=zl 6 1 [7,4,2,14,22] (by decide)
  have Z348:=zl 6 1 [7,4,2,14,38] (by decide)
  have Z349:=zl 6 1 [7,4,2,22,38] (by decide)
  have Z350:=zl 6 1 [7,4,14,22,38] (by decide)
  have Z351:=zl 6 1 [7,2,14,22,38] (by decide)
  have Z352:=zl 6 1 [4,2,14,22,38] (by decide)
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
  have Z406:=m.sepC 8 (by decide)
  have Z455:=zl 8 1 [9,10,12,24,40] (by decide)
  have Z459:=m.sepC 9 (by decide)
  have Z469:=zu 9 0 [8,25,41] (by decide)
  have Z471:=zu 9 0 [11,13,25] (by decide)
  have Z472:=zu 9 0 [11,13,41] (by decide)
  have Z475:=zu 9 0 [11,25,41] (by decide)
  have Z478:=zu 9 0 [13,25,41] (by decide)
  have Z480:=zl 9 0 [8,11,13,1,25] (by decide)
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
  have Z506:=zl 9 1 [8,11,13,1,25] (by decide)
  have Z507:=zl 9 1 [8,11,13,1,41] (by decide)
  have Z508:=zl 9 1 [8,11,13,25,41] (by decide)
  have Z509:=zl 9 1 [8,11,1,25,41] (by decide)
  have Z510:=zl 9 1 [8,13,1,25,41] (by decide)
  have Z511:=zl 9 1 [11,13,1,25,41] (by decide)
  have Z512:=m.sepC 10 (by decide)
  have Z559:=zl 10 1 [11,8,14,2,26] (by decide)
  have Z565:=m.sepC 11 (by decide)
  have Z576:=zu 11 0 [9,15,3] (by decide)
  have Z577:=zu 11 0 [9,15,27] (by decide)
  have Z579:=zu 11 0 [9,3,27] (by decide)
  have Z582:=zu 11 0 [15,3,27] (by decide)
  have Z612:=zl 11 1 [10,9,15,3,27] (by decide)
  have Z613:=zl 11 1 [10,9,15,3,43] (by decide)
  have Z614:=zl 11 1 [10,9,15,27,43] (by decide)
  have Z615:=zl 11 1 [10,9,3,27,43] (by decide)
  have Z616:=zl 11 1 [10,15,3,27,43] (by decide)
  have Z617:=zl 11 1 [9,15,3,27,43] (by decide)
  have Z618:=m.sepC 12 (by decide)
  have Z665:=zl 12 1 [13,14,8,4,28] (by decide)
  have Z682:=zu 13 0 [15,9,5] (by decide)
  have Z683:=zu 13 0 [15,9,29] (by decide)
  have Z685:=zu 13 0 [15,5,29] (by decide)
  have Z688:=zu 13 0 [9,5,29] (by decide)
  have Z696:=zl 13 0 [12,9,5,29,45] (by decide)
  have Z724:=m.sepC 14 (by decide)
  have Z732:=zu 14 0 [15,6,30] (by decide)
  have Z750:=zl 14 0 [12,10,6,30,46] (by decide)
  have Z761:=zu 14 1 [12,10,6] (by decide)
  have Z764:=zu 14 1 [12,6,30] (by decide)
  have Z767:=zu 14 1 [10,6,30] (by decide)
  have Z772:=zl 14 1 [15,12,10,6,46] (by decide)
  have Z773:=zl 14 1 [15,12,10,30,46] (by decide)
  have Z774:=zl 14 1 [15,12,6,30,46] (by decide)
  have Z775:=zl 14 1 [15,10,6,30,46] (by decide)
  have Z776:=zl 14 1 [12,10,6,30,46] (by decide)
  have Z778:=zu 15 0 [14,13,11] (by decide)
  have Z779:=zu 15 0 [14,13,7] (by decide)
  have Z780:=zu 15 0 [14,13,31] (by decide)
  have Z782:=zu 15 0 [14,11,7] (by decide)
  have Z783:=zu 15 0 [14,11,31] (by decide)
  have Z785:=zu 15 0 [14,7,31] (by decide)
  have Z788:=zu 15 0 [13,11,7] (by decide)
  have Z789:=zu 15 0 [13,11,31] (by decide)
  have Z791:=zu 15 0 [13,7,31] (by decide)
  have Z794:=zu 15 0 [11,7,31] (by decide)
  have Z798:=zl 15 0 [14,13,11,7,31] (by decide)
  have Z883:=m.sepC 17 (by decide)
  have Z907:=zl 17 0 [16,19,25,1,49] (by decide)
  have Z923:=zu 17 1 [19,25,1] (by decide)
  have Z924:=zu 17 1 [19,25,49] (by decide)
  have Z925:=zu 17 1 [19,1,49] (by decide)
  have Z934:=zl 17 1 [16,21,25,1,49] (by decide)
  have Z936:=m.sepC 18 (by decide)
  have Z957:=zl 18 0 [19,16,22,26,2] (by decide)
  have Z958:=zl 18 0 [19,16,22,26,50] (by decide)
  have Z959:=zl 18 0 [19,16,22,2,50] (by decide)
  have Z960:=zl 18 0 [19,16,26,2,50] (by decide)
  have Z962:=zl 18 0 [16,22,26,2,50] (by decide)
  have Z970:=zu 18 1 [19,26,2] (by decide)
  have Z971:=zu 18 1 [19,26,50] (by decide)
  have Z982:=zu 18 1 [26,2,50] (by decide)
  have Z988:=zl 18 1 [16,22,26,2,50] (by decide)
  have Z1016:=zu 19 1 [18,17,23] (by decide)
  have Z1019:=zu 19 1 [18,17,51] (by decide)
  have Z1021:=zu 19 1 [18,23,3] (by decide)
  have Z1022:=zu 19 1 [18,23,51] (by decide)
  have Z1025:=zu 19 1 [18,3,51] (by decide)
  have Z1027:=zu 19 1 [17,23,3] (by decide)
  have Z1028:=zu 19 1 [17,23,51] (by decide)
  have Z1031:=zu 19 1 [17,3,51] (by decide)
  have Z1034:=zu 19 1 [23,3,51] (by decide)
  have Z1039:=zl 19 1 [18,17,27,3,51] (by decide)
  have Z1042:=m.sepC 20 (by decide)
  have Z1044:=zu 20 0 [21,22,28] (by decide)
  have Z1068:=zl 20 0 [22,16,28,4,52] (by decide)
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
  have Z1116:=zl 21 0 [20,23,17,29,5] (by decide)
  have Z1119:=zl 21 0 [20,23,29,5,53] (by decide)
  have Z1159:=zu 22 0 [20,18,30] (by decide)
  have Z1160:=zu 22 0 [20,18,6] (by decide)
  have Z1161:=zu 22 0 [20,18,54] (by decide)
  have Z1162:=zu 22 0 [20,30,6] (by decide)
  have Z1163:=zu 22 0 [20,30,54] (by decide)
  have Z1164:=zu 22 0 [20,6,54] (by decide)
  have Z1165:=zu 22 0 [18,30,6] (by decide)
  have Z1166:=zu 22 0 [18,30,54] (by decide)
  have Z1167:=zu 22 0 [18,6,54] (by decide)
  have Z1168:=zu 22 0 [30,6,54] (by decide)
  have Z1172:=zl 22 0 [23,20,30,6,54] (by decide)
  have Z1173:=zl 22 0 [23,18,30,6,54] (by decide)
  have Z1245:=zu 23 1 [19,31,55] (by decide)
  have Z1251:=zl 23 1 [22,21,31,7,55] (by decide)
  have Z1254:=m.sepC 24 (by decide)
  have Z1255:=zu 24 0 [25,26,28] (by decide)
  have Z1267:=zu 24 0 [26,28,56] (by decide)
  have Z1273:=zu 24 0 [28,8,56] (by decide)
  have Z1275:=zl 24 0 [25,26,28,16,8] (by decide)
  have Z1276:=zl 24 0 [25,26,28,16,56] (by decide)
  have Z1278:=zl 24 0 [25,26,16,8,56] (by decide)
  have Z1283:=zu 24 1 [25,26,8] (by decide)
  have Z1284:=zu 24 1 [25,26,56] (by decide)
  have Z1301:=zl 24 1 [25,26,28,16,8] (by decide)
  have Z1302:=zl 24 1 [25,26,28,16,56] (by decide)
  have Z1304:=zl 24 1 [25,26,16,8,56] (by decide)
  have Z1305:=zl 24 1 [25,28,16,8,56] (by decide)
  have Z1306:=zl 24 1 [26,28,16,8,56] (by decide)
  have Z1307:=m.sepC 25 (by decide)
  have Z1308:=zu 25 0 [24,27,29] (by decide)
  have Z1309:=zu 25 0 [24,27,17] (by decide)
  have Z1310:=zu 25 0 [24,27,9] (by decide)
  have Z1311:=zu 25 0 [24,27,57] (by decide)
  have Z1312:=zu 25 0 [24,29,17] (by decide)
  have Z1313:=zu 25 0 [24,29,9] (by decide)
  have Z1314:=zu 25 0 [24,29,57] (by decide)
  have Z1315:=zu 25 0 [24,17,9] (by decide)
  have Z1316:=zu 25 0 [24,17,57] (by decide)
  have Z1317:=zu 25 0 [24,9,57] (by decide)
  have Z1318:=zu 25 0 [27,29,17] (by decide)
  have Z1319:=zu 25 0 [27,29,9] (by decide)
  have Z1320:=zu 25 0 [27,29,57] (by decide)
  have Z1321:=zu 25 0 [27,17,9] (by decide)
  have Z1322:=zu 25 0 [27,17,57] (by decide)
  have Z1323:=zu 25 0 [27,9,57] (by decide)
  have Z1324:=zu 25 0 [29,17,9] (by decide)
  have Z1325:=zu 25 0 [29,17,57] (by decide)
  have Z1326:=zu 25 0 [29,9,57] (by decide)
  have Z1327:=zu 25 0 [17,9,57] (by decide)
  have Z1330:=zl 25 0 [24,27,29,9,57] (by decide)
  have Z1332:=zl 25 0 [24,29,17,9,57] (by decide)
  have Z1341:=zu 25 1 [24,17,9] (by decide)
  have Z1342:=zu 25 1 [24,17,57] (by decide)
  have Z1343:=zu 25 1 [24,9,57] (by decide)
  have Z1353:=zu 25 1 [17,9,57] (by decide)
  have Z1354:=zl 25 1 [24,27,29,17,9] (by decide)
  have Z1355:=zl 25 1 [24,27,29,17,57] (by decide)
  have Z1356:=zl 25 1 [24,27,29,9,57] (by decide)
  have Z1359:=zl 25 1 [27,29,17,9,57] (by decide)
  have Z1360:=m.sepC 26 (by decide)
  have Z1361:=zu 26 0 [27,24,30] (by decide)
  have Z1362:=zu 26 0 [27,24,18] (by decide)
  have Z1365:=zu 26 0 [27,30,18] (by decide)
  have Z1368:=zu 26 0 [27,18,10] (by decide)
  have Z1369:=zu 26 0 [27,18,58] (by decide)
  have Z1371:=zu 26 0 [24,30,18] (by decide)
  have Z1381:=zl 26 0 [27,24,30,18,10] (by decide)
  have Z1382:=zl 26 0 [27,24,30,18,58] (by decide)
  have Z1383:=zl 26 0 [27,24,30,10,58] (by decide)
  have Z1386:=zl 26 0 [24,30,18,10,58] (by decide)
  have Z1397:=zu 26 1 [24,30,18] (by decide)
  have Z1407:=zl 26 1 [27,24,30,18,10] (by decide)
  have Z1408:=zl 26 1 [27,24,30,18,58] (by decide)
  have Z1409:=zl 26 1 [27,24,30,10,58] (by decide)
  have Z1410:=zl 26 1 [27,24,18,10,58] (by decide)
  have Z1411:=zl 26 1 [27,30,18,10,58] (by decide)
  have Z1412:=zl 26 1 [24,30,18,10,58] (by decide)
  have Z1414:=zu 27 0 [26,25,31] (by decide)
  have Z1416:=zu 27 0 [26,25,11] (by decide)
  have Z1417:=zu 27 0 [26,25,59] (by decide)
  have Z1419:=zu 27 0 [26,31,11] (by decide)
  have Z1420:=zu 27 0 [26,31,59] (by decide)
  have Z1423:=zu 27 0 [26,11,59] (by decide)
  have Z1425:=zu 27 0 [25,31,11] (by decide)
  have Z1426:=zu 27 0 [25,31,59] (by decide)
  have Z1429:=zu 27 0 [25,11,59] (by decide)
  have Z1432:=zu 27 0 [31,11,59] (by decide)
  have Z1434:=zl 27 0 [26,25,31,19,11] (by decide)
  have Z1435:=zl 27 0 [26,25,31,19,59] (by decide)
  have Z1437:=zl 27 0 [26,25,19,11,59] (by decide)
  have Z1438:=zl 27 0 [26,31,19,11,59] (by decide)
  have Z1439:=zl 27 0 [25,31,19,11,59] (by decide)
  have Z1467:=zu 28 0 [29,30,24] (by decide)
  have Z1468:=zu 28 0 [29,30,20] (by decide)
  have Z1471:=zu 28 0 [29,24,20] (by decide)
  have Z1477:=zu 28 0 [30,24,20] (by decide)
  have Z1487:=zl 28 0 [29,30,24,20,12] (by decide)
  have Z1488:=zl 28 0 [29,30,24,20,60] (by decide)
  have Z1489:=zl 28 0 [29,30,24,12,60] (by decide)
  have Z1490:=zl 28 0 [29,30,20,12,60] (by decide)
  have Z1491:=zl 28 0 [29,24,20,12,60] (by decide)
  have Z1520:=zu 29 0 [28,31,25] (by decide)
  have Z1521:=zu 29 0 [28,31,21] (by decide)
  have Z1522:=zu 29 0 [28,31,13] (by decide)
  have Z1523:=zu 29 0 [28,31,61] (by decide)
  have Z1524:=zu 29 0 [28,25,21] (by decide)
  have Z1525:=zu 29 0 [28,25,13] (by decide)
  have Z1526:=zu 29 0 [28,25,61] (by decide)
  have Z1527:=zu 29 0 [28,21,13] (by decide)
  have Z1528:=zu 29 0 [28,21,61] (by decide)
  have Z1529:=zu 29 0 [28,13,61] (by decide)
  have Z1530:=zu 29 0 [31,25,21] (by decide)
  have Z1531:=zu 29 0 [31,25,13] (by decide)
  have Z1532:=zu 29 0 [31,25,61] (by decide)
  have Z1533:=zu 29 0 [31,21,13] (by decide)
  have Z1534:=zu 29 0 [31,21,61] (by decide)
  have Z1535:=zu 29 0 [31,13,61] (by decide)
  have Z1536:=zu 29 0 [25,21,13] (by decide)
  have Z1537:=zu 29 0 [25,21,61] (by decide)
  have Z1538:=zu 29 0 [25,13,61] (by decide)
  have Z1539:=zu 29 0 [21,13,61] (by decide)
  have Z1542:=zl 29 0 [28,31,25,13,61] (by decide)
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
  have Z1593:=zl 30 0 [31,28,26,22,14] (by decide)
  have Z1594:=zl 30 0 [31,28,26,22,62] (by decide)
  have Z1604:=zu 30 1 [31,26,14] (by decide)
  have Z1605:=zu 30 1 [31,26,62] (by decide)
  have Z1608:=zu 30 1 [31,14,62] (by decide)
  have Z1617:=zu 30 1 [26,14,62] (by decide)
  have Z1619:=zl 30 1 [31,28,26,22,14] (by decide)
  have Z1620:=zl 30 1 [31,28,26,22,62] (by decide)
  have Z1622:=zl 30 1 [31,28,22,14,62] (by decide)
  have Z1623:=zl 30 1 [31,26,22,14,62] (by decide)
  have Z1624:=zl 30 1 [28,26,22,14,62] (by decide)
  have Z1625:=m.sepC 31 (by decide)
  have Z1626:=zu 31 0 [30,29,27] (by decide)
  have Z1628:=zu 31 0 [30,29,15] (by decide)
  have Z1631:=zu 31 0 [30,27,15] (by decide)
  have Z1637:=zu 31 0 [29,27,15] (by decide)
  have Z1638:=zu 31 0 [29,27,63] (by decide)
  have Z1644:=zu 31 0 [27,15,63] (by decide)
  have Z1647:=zl 31 0 [30,29,27,23,63] (by decide)
  have Z1660:=zu 31 1 [30,23,63] (by decide)
  have Z1674:=zl 31 1 [30,29,27,15,63] (by decide)
  have Z1731:=m.sepC 33 (by decide)
  have Z1742:=zu 33 0 [35,37,41] (by decide)
  have Z1754:=zl 33 0 [32,35,37,49,1] (by decide)
  have Z1755:=zl 33 0 [32,35,41,49,1] (by decide)
  have Z1756:=zl 33 0 [32,37,41,49,1] (by decide)
  have Z1768:=zu 33 1 [35,37,41] (by decide)
  have Z1770:=zu 33 1 [35,37,1] (by decide)
  have Z1771:=zu 33 1 [35,41,49] (by decide)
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
  have Z1840:=zu 35 0 [34,33,51] (by decide)
  have Z1849:=zu 35 0 [33,39,51] (by decide)
  have Z1850:=zu 35 0 [33,39,3] (by decide)
  have Z1851:=zu 35 0 [33,43,51] (by decide)
  have Z1853:=zu 35 0 [33,51,3] (by decide)
  have Z1856:=zu 35 0 [39,51,3] (by decide)
  have Z1862:=zl 35 0 [34,39,43,51,3] (by decide)
  have Z1863:=zl 35 0 [33,39,43,51,3] (by decide)
  have Z1864:=zu 35 1 [34,33,39] (by decide)
  have Z1866:=zu 35 1 [34,33,51] (by decide)
  have Z1875:=zu 35 1 [33,39,51] (by decide)
  have Z1876:=zu 35 1 [33,39,3] (by decide)
  have Z1877:=zu 35 1 [33,43,51] (by decide)
  have Z1879:=zu 35 1 [33,51,3] (by decide)
  have Z1882:=zu 35 1 [39,51,3] (by decide)
  have Z1884:=zl 35 1 [34,33,39,43,51] (by decide)
  have Z1885:=zl 35 1 [34,33,39,43,3] (by decide)
  have Z1886:=zl 35 1 [34,33,39,51,3] (by decide)
  have Z1887:=zl 35 1 [34,33,43,51,3] (by decide)
  have Z1888:=zl 35 1 [34,39,43,51,3] (by decide)
  have Z1889:=zl 35 1 [33,39,43,51,3] (by decide)
  have Z1943:=m.sepC 37 (by decide)
  have Z1955:=zu 37 0 [39,33,53] (by decide)
  have Z1956:=zu 37 0 [39,33,5] (by decide)
  have Z1962:=zu 37 0 [33,53,5] (by decide)
  have Z1967:=zl 37 0 [36,39,45,53,5] (by decide)
  have Z1972:=zu 37 1 [36,39,53] (by decide)
  have Z1973:=zu 37 1 [36,39,5] (by decide)
  have Z1975:=zu 37 1 [36,33,53] (by decide)
  have Z1976:=zu 37 1 [36,33,5] (by decide)
  have Z1979:=zu 37 1 [36,53,5] (by decide)
  have Z1980:=zu 37 1 [39,33,45] (by decide)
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
  have Z2017:=zl 38 0 [39,36,34,46,54] (by decide)
  have Z2018:=zl 38 0 [39,36,34,46,6] (by decide)
  have Z2020:=zl 38 0 [39,36,46,54,6] (by decide)
  have Z2021:=zl 38 0 [39,34,46,54,6] (by decide)
  have Z2022:=zl 38 0 [36,34,46,54,6] (by decide)
  have Z2026:=zu 38 1 [39,36,6] (by decide)
  have Z2028:=zu 38 1 [39,34,54] (by decide)
  have Z2029:=zu 38 1 [39,34,6] (by decide)
  have Z2032:=zu 38 1 [39,54,6] (by decide)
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
  have Z2052:=zu 39 0 [38,37,55] (by decide)
  have Z2053:=zu 39 0 [38,37,7] (by decide)
  have Z2055:=zu 39 0 [38,35,55] (by decide)
  have Z2056:=zu 39 0 [38,35,7] (by decide)
  have Z2059:=zu 39 0 [38,55,7] (by decide)
  have Z2061:=zu 39 0 [37,35,55] (by decide)
  have Z2062:=zu 39 0 [37,35,7] (by decide)
  have Z2065:=zu 39 0 [37,55,7] (by decide)
  have Z2068:=zu 39 0 [35,55,7] (by decide)
  have Z2076:=zu 39 1 [38,37,35] (by decide)
  have Z2078:=zu 39 1 [38,37,55] (by decide)
  have Z2081:=zu 39 1 [38,35,55] (by decide)
  have Z2087:=zu 39 1 [37,35,55] (by decide)
  have Z2097:=zl 39 1 [38,37,35,47,7] (by decide)
  have Z2098:=zl 39 1 [38,37,35,55,7] (by decide)
  have Z2099:=zl 39 1 [38,37,47,55,7] (by decide)
  have Z2100:=zl 39 1 [38,35,47,55,7] (by decide)
  have Z2101:=zl 39 1 [37,35,47,55,7] (by decide)
  have Z2155:=m.sepC 41 (by decide)
  have Z2175:=zu 41 0 [33,57,9] (by decide)
  have Z2176:=zl 41 0 [40,43,45,33,57] (by decide)
  have Z2177:=zl 41 0 [40,43,45,33,9] (by decide)
  have Z2178:=zl 41 0 [40,43,45,57,9] (by decide)
  have Z2196:=zu 41 1 [43,33,9] (by decide)
  have Z2201:=zu 41 1 [33,57,9] (by decide)
  have Z2202:=zl 41 1 [40,43,45,33,57] (by decide)
  have Z2203:=zl 41 1 [40,43,45,33,9] (by decide)
  have Z2204:=zl 41 1 [40,43,45,57,9] (by decide)
  have Z2205:=zl 41 1 [40,43,33,57,9] (by decide)
  have Z2206:=zl 41 1 [40,45,33,57,9] (by decide)
  have Z2225:=zl 42 0 [43,40,46,34,58,10] (by decide)
  have Z2241:=zl 42 1 [43,40,46,34,58,10] (by decide)
  have Z2242:=m.sepC 43 (by decide)
  have Z2294:=zl 43 1 [41,47,35,59,11] (by decide)
  have Z2312:=zl 44 0 [45,46,40,36,60,12] (by decide)
  have Z2328:=zl 44 1 [45,46,40,36,60,12] (by decide)
  have Z2505:=zl 48 0 [49,50,52,56,32,16] (by decide)
  have Z2521:=zl 48 1 [49,50,52,56,32,16] (by decide)
  have Z2522:=m.sepC 49 (by decide)
  have Z2575:=m.sepC 50 (by decide)
  have Z2626:=zl 50 1 [51,54,58,34,18] (by decide)
  have Z2628:=m.sepC 51 (by decide)
  have Z2645:=zu 51 0 [55,59,35] (by decide)
  have Z2650:=zl 51 0 [50,49,55,59,19] (by decide)
  have Z2651:=zl 51 0 [50,49,55,35,19] (by decide)
  have Z2652:=zl 51 0 [50,49,59,35,19] (by decide)
  have Z2653:=zl 51 0 [50,55,59,35,19] (by decide)
  have Z2654:=zl 51 0 [49,55,59,35,19] (by decide)
  have Z2659:=zu 51 1 [50,55,59] (by decide)
  have Z2660:=zu 51 1 [50,55,35] (by decide)
  have Z2661:=zu 51 1 [50,55,19] (by decide)
  have Z2662:=zu 51 1 [50,59,35] (by decide)
  have Z2663:=zu 51 1 [50,59,19] (by decide)
  have Z2664:=zu 51 1 [50,35,19] (by decide)
  have Z2665:=zu 51 1 [49,55,59] (by decide)
  have Z2666:=zu 51 1 [49,55,35] (by decide)
  have Z2667:=zu 51 1 [49,55,19] (by decide)
  have Z2668:=zu 51 1 [49,59,35] (by decide)
  have Z2669:=zu 51 1 [49,59,19] (by decide)
  have Z2670:=zu 51 1 [49,35,19] (by decide)
  have Z2671:=zu 51 1 [55,59,35] (by decide)
  have Z2672:=zu 51 1 [55,59,19] (by decide)
  have Z2673:=zu 51 1 [55,35,19] (by decide)
  have Z2674:=zu 51 1 [59,35,19] (by decide)
  have Z2675:=zl 51 1 [50,49,55,59,35] (by decide)
  have Z2681:=m.sepC 52 (by decide)
  have Z2731:=zl 52 1 [53,54,60,36,20] (by decide)
  have Z2734:=m.sepC 53 (by decide)
  have Z2747:=zu 53 0 [55,49,21] (by decide)
  have Z2748:=zu 53 0 [55,61,37] (by decide)
  have Z2749:=zu 53 0 [55,61,21] (by decide)
  have Z2750:=zu 53 0 [55,37,21] (by decide)
  have Z2754:=zu 53 0 [61,37,21] (by decide)
  have Z2755:=zl 53 0 [52,55,49,61,37] (by decide)
  have Z2762:=zu 53 1 [52,55,61] (by decide)
  have Z2763:=zu 53 1 [52,55,37] (by decide)
  have Z2768:=zu 53 1 [52,61,37] (by decide)
  have Z2771:=zu 53 1 [55,49,61] (by decide)
  have Z2772:=zu 53 1 [55,49,37] (by decide)
  have Z2774:=zu 53 1 [55,61,37] (by decide)
  have Z2777:=zu 53 1 [49,61,37] (by decide)
  have Z2781:=zl 53 1 [52,55,49,61,37] (by decide)
  have Z2782:=zl 53 1 [52,55,49,61,21] (by decide)
  have Z2783:=zl 53 1 [52,55,49,37,21] (by decide)
  have Z2784:=zl 53 1 [52,55,61,37,21] (by decide)
  have Z2785:=zl 53 1 [52,49,61,37,21] (by decide)
  have Z2786:=zl 53 1 [55,49,61,37,21] (by decide)
  have Z2787:=m.sepC 54 (by decide)
  have Z2790:=zu 54 0 [55,52,38] (by decide)
  have Z2791:=zu 54 0 [55,52,22] (by decide)
  have Z2795:=zu 54 0 [55,62,38] (by decide)
  have Z2796:=zu 54 0 [55,62,22] (by decide)
  have Z2797:=zu 54 0 [55,38,22] (by decide)
  have Z2807:=zu 54 0 [62,38,22] (by decide)
  have Z2808:=zl 54 0 [55,52,50,62,38] (by decide)
  have Z2809:=zl 54 0 [55,52,50,62,22] (by decide)
  have Z2810:=zl 54 0 [55,52,50,38,22] (by decide)
  have Z2813:=zl 54 0 [52,50,62,38,22] (by decide)
  have Z2815:=zu 54 1 [55,52,62] (by decide)
  have Z2816:=zu 54 1 [55,52,38] (by decide)
  have Z2818:=zu 54 1 [55,50,62] (by decide)
  have Z2819:=zu 54 1 [55,50,38] (by decide)
  have Z2821:=zu 54 1 [55,62,38] (by decide)
  have Z2827:=zu 54 1 [52,62,38] (by decide)
  have Z2830:=zu 54 1 [50,62,38] (by decide)
  have Z2834:=zl 54 1 [55,52,50,62,38] (by decide)
  have Z2835:=zl 54 1 [55,52,50,62,22] (by decide)
  have Z2836:=zl 54 1 [55,52,50,38,22] (by decide)
  have Z2837:=zl 54 1 [55,52,62,38,22] (by decide)
  have Z2838:=zl 54 1 [55,50,62,38,22] (by decide)
  have Z2839:=zl 54 1 [52,50,62,38,22] (by decide)
  have Z2840:=m.sepC 55 (by decide)
  have Z2841:=zu 55 0 [54,53,51] (by decide)
  have Z2842:=zu 55 0 [54,53,63] (by decide)
  have Z2843:=zu 55 0 [54,53,39] (by decide)
  have Z2845:=zu 55 0 [54,51,63] (by decide)
  have Z2846:=zu 55 0 [54,51,39] (by decide)
  have Z2848:=zu 55 0 [54,63,39] (by decide)
  have Z2851:=zu 55 0 [53,51,63] (by decide)
  have Z2852:=zu 55 0 [53,51,39] (by decide)
  have Z2854:=zu 55 0 [53,63,39] (by decide)
  have Z2857:=zu 55 0 [51,63,39] (by decide)
  have Z2861:=zl 55 0 [54,53,51,63,39] (by decide)
  have Z2863:=zl 55 0 [54,53,51,39,23] (by decide)
  have Z2864:=zl 55 0 [54,53,63,39,23] (by decide)
  have Z2865:=zl 55 0 [54,51,63,39,23] (by decide)
  have Z2866:=zl 55 0 [53,51,63,39,23] (by decide)
  have Z2867:=zu 55 1 [54,53,51] (by decide)
  have Z2868:=zu 55 1 [54,53,63] (by decide)
  have Z2869:=zu 55 1 [54,53,39] (by decide)
  have Z2870:=zu 55 1 [54,53,23] (by decide)
  have Z2873:=zu 55 1 [54,51,23] (by decide)
  have Z2875:=zu 55 1 [54,63,23] (by decide)
  have Z2876:=zu 55 1 [54,39,23] (by decide)
  have Z2877:=zu 55 1 [53,51,63] (by decide)
  have Z2879:=zu 55 1 [53,51,23] (by decide)
  have Z2881:=zu 55 1 [53,63,23] (by decide)
  have Z2882:=zu 55 1 [53,39,23] (by decide)
  have Z2883:=zu 55 1 [51,63,39] (by decide)
  have Z2884:=zu 55 1 [51,63,23] (by decide)
  have Z2885:=zu 55 1 [51,39,23] (by decide)
  have Z2886:=zu 55 1 [63,39,23] (by decide)
  have Z2887:=zl 55 1 [54,53,51,63,39] (by decide)
  have Z2893:=m.sepC 56 (by decide)
  have Z2942:=zl 56 1 [57,58,60,40,24] (by decide)
  have Z2946:=m.sepC 57 (by decide)
  have Z2956:=zu 57 0 [56,41,25] (by decide)
  have Z2958:=zu 57 0 [59,61,41] (by decide)
  have Z2959:=zu 57 0 [59,61,25] (by decide)
  have Z2962:=zu 57 0 [59,41,25] (by decide)
  have Z2965:=zu 57 0 [61,41,25] (by decide)
  have Z2968:=zl 57 0 [56,59,61,49,25] (by decide)
  have Z2972:=zl 57 0 [59,61,49,41,25] (by decide)
  have Z2973:=zu 57 1 [56,59,61] (by decide)
  have Z2975:=zu 57 1 [56,59,41] (by decide)
  have Z2976:=zu 57 1 [56,59,25] (by decide)
  have Z2978:=zu 57 1 [56,61,41] (by decide)
  have Z2979:=zu 57 1 [56,61,25] (by decide)
  have Z2982:=zu 57 1 [56,41,25] (by decide)
  have Z2983:=zu 57 1 [59,61,49] (by decide)
  have Z2984:=zu 57 1 [59,61,41] (by decide)
  have Z2985:=zu 57 1 [59,61,25] (by decide)
  have Z2986:=zu 57 1 [59,49,41] (by decide)
  have Z2987:=zu 57 1 [59,49,25] (by decide)
  have Z2988:=zu 57 1 [59,41,25] (by decide)
  have Z2989:=zu 57 1 [61,49,41] (by decide)
  have Z2990:=zu 57 1 [61,49,25] (by decide)
  have Z2991:=zu 57 1 [61,41,25] (by decide)
  have Z2992:=zu 57 1 [49,41,25] (by decide)
  have Z2993:=zl 57 1 [56,59,61,49,41] (by decide)
  have Z2994:=zl 57 1 [56,59,61,49,25] (by decide)
  have Z2995:=zl 57 1 [56,59,61,41,25] (by decide)
  have Z2996:=zl 57 1 [56,59,49,41,25] (by decide)
  have Z2997:=zl 57 1 [56,61,49,41,25] (by decide)
  have Z2998:=zl 57 1 [59,61,49,41,25] (by decide)
  have Z3052:=m.sepC 59 (by decide)
  have Z3063:=zu 59 0 [57,63,51] (by decide)
  have Z3065:=zu 59 0 [57,63,27] (by decide)
  have Z3067:=zu 59 0 [57,51,27] (by decide)
  have Z3070:=zu 59 0 [63,51,27] (by decide)
  have Z3073:=zl 59 0 [58,57,63,51,43] (by decide)
  have Z3075:=zl 59 0 [58,57,63,43,27] (by decide)
  have Z3077:=zl 59 0 [58,63,51,43,27] (by decide)
  have Z3079:=zu 59 1 [58,57,63] (by decide)
  have Z3089:=zu 59 1 [57,63,51] (by decide)
  have Z3090:=zu 59 1 [57,63,43] (by decide)
  have Z3092:=zu 59 1 [57,51,43] (by decide)
  have Z3095:=zu 59 1 [63,51,43] (by decide)
  have Z3099:=zl 59 1 [58,57,63,51,43] (by decide)
  have Z3100:=zl 59 1 [58,57,63,51,27] (by decide)
  have Z3101:=zl 59 1 [58,57,63,43,27] (by decide)
  have Z3102:=zl 59 1 [58,57,51,43,27] (by decide)
  have Z3103:=zl 59 1 [58,63,51,43,27] (by decide)
  have Z3104:=zl 59 1 [57,63,51,43,27] (by decide)
  have Z3105:=m.sepC 60 (by decide)
  have Z3153:=zl 60 1 [61,62,56,52,28] (by decide)
  have Z3158:=m.sepC 61 (by decide)
  have Z3169:=zu 61 0 [63,57,53] (by decide)
  have Z3171:=zu 61 0 [63,57,29] (by decide)
  have Z3173:=zu 61 0 [63,53,29] (by decide)
  have Z3176:=zu 61 0 [57,53,29] (by decide)
  have Z3179:=zl 61 0 [60,63,57,53,45] (by decide)
  have Z3180:=zl 61 0 [60,63,57,53,29] (by decide)
  have Z3181:=zl 61 0 [60,63,57,45,29] (by decide)
  have Z3182:=zl 61 0 [60,63,53,45,29] (by decide)
  have Z3183:=zl 61 0 [60,57,53,45,29] (by decide)
  have Z3184:=zl 61 0 [63,57,53,45,29] (by decide)
  have Z3185:=zu 61 1 [60,63,57] (by decide)
  have Z3186:=zu 61 1 [60,63,53] (by decide)
  have Z3189:=zu 61 1 [60,57,53] (by decide)
  have Z3195:=zu 61 1 [63,57,53] (by decide)
  have Z3196:=zu 61 1 [63,57,45] (by decide)
  have Z3198:=zu 61 1 [63,53,45] (by decide)
  have Z3201:=zu 61 1 [57,53,45] (by decide)
  have Z3205:=zl 61 1 [60,63,57,53,45] (by decide)
  have Z3206:=zl 61 1 [60,63,57,53,29] (by decide)
  have Z3207:=zl 61 1 [60,63,57,45,29] (by decide)
  have Z3208:=zl 61 1 [60,63,53,45,29] (by decide)
  have Z3209:=zl 61 1 [60,57,53,45,29] (by decide)
  have Z3210:=zl 61 1 [63,57,53,45,29] (by decide)
  have Z3211:=m.sepC 62 (by decide)
  have Z3220:=zu 62 0 [63,54,30] (by decide)
  have Z3232:=zl 62 0 [63,60,58,54,46] (by decide)
  have Z3234:=zl 62 0 [63,60,58,46,30] (by decide)
  have Z3235:=zl 62 0 [63,60,54,46,30] (by decide)
  have Z3236:=zl 62 0 [63,58,54,46,30] (by decide)
  have Z3237:=zl 62 0 [60,58,54,46,30] (by decide)
  have Z3238:=zu 62 1 [63,60,58] (by decide)
  have Z3239:=zu 62 1 [63,60,54] (by decide)
  have Z3241:=zu 62 1 [63,60,30] (by decide)
  have Z3246:=zu 62 1 [63,54,30] (by decide)
  have Z3250:=zu 62 1 [60,58,30] (by decide)
  have Z3252:=zu 62 1 [60,54,30] (by decide)
  have Z3255:=zu 62 1 [58,54,30] (by decide)
  have Z3258:=zl 62 1 [63,60,58,54,46] (by decide)
  have Z3260:=zl 62 1 [63,60,58,46,30] (by decide)
  have Z3261:=zl 62 1 [63,60,54,46,30] (by decide)
  have Z3262:=zl 62 1 [63,58,54,46,30] (by decide)
  have Z3263:=zl 62 1 [60,58,54,46,30] (by decide)
  have Z3264:=m.sepC 63 (by decide)
  have Z3265:=zu 63 0 [62,61,59] (by decide)
  have Z3266:=zu 63 0 [62,61,55] (by decide)
  have Z3268:=zu 63 0 [62,61,31] (by decide)
  have Z3269:=zu 63 0 [62,59,55] (by decide)
  have Z3271:=zu 63 0 [62,59,31] (by decide)
  have Z3273:=zu 63 0 [62,55,31] (by decide)
  have Z3275:=zu 63 0 [61,59,55] (by decide)
  have Z3277:=zu 63 0 [61,59,31] (by decide)
  have Z3279:=zu 63 0 [61,55,31] (by decide)
  have Z3282:=zu 63 0 [59,55,31] (by decide)
  have Z3286:=zl 63 0 [62,61,59,55,31] (by decide)
  have Z3290:=zl 63 0 [61,59,55,47,31] (by decide)
  have Z3291:=zu 63 1 [62,61,59] (by decide)
  have Z3292:=zu 63 1 [62,61,55] (by decide)
  have Z3294:=zu 63 1 [62,61,31] (by decide)
  have Z3295:=zu 63 1 [62,59,55] (by decide)
  have Z3297:=zu 63 1 [62,59,31] (by decide)
  have Z3299:=zu 63 1 [62,55,31] (by decide)
  have Z3301:=zu 63 1 [61,59,55] (by decide)
  have Z3303:=zu 63 1 [61,59,31] (by decide)
  have Z3305:=zu 63 1 [61,55,31] (by decide)
  have Z3308:=zu 63 1 [59,55,31] (by decide)
  have Z3311:=zl 63 1 [62,61,59,55,47] (by decide)
  have Z3313:=zl 63 1 [62,61,59,47,31] (by decide)
  have Z3314:=zl 63 1 [62,61,55,47,31] (by decide)
  have Z3315:=zl 63 1 [62,59,55,47,31] (by decide)
  have Z3316:=zl 63 1 [61,59,55,47,31] (by decide)
  have Z3317:=zb 0 0 (by decide)
  have Z3318:=m.conC 0 (by decide)
  have Z3319:=zb 0 1 (by decide)
  have Z3320:=m.conC 1 (by decide)
  have Z3322:=m.conC 2 (by decide)
  have Z3324:=m.conC 3 (by decide)
  have Z3326:=m.conC 4 (by decide)
  have Z3328:=m.conC 5 (by decide)
  have Z3333:=m.conC 8 (by decide)
  have Z3337:=m.conC 10 (by decide)
  have Z3351:=zb 3 0 (by decide)
  have Z3352:=zb 3 1 (by decide)
  have Z3355:=zb 3 3 (by decide)
  have Z3357:=zb 3 4 (by decide)
  have Z3359:=zb 3 5 (by decide)
  have Z3373:=zb 5 1 (by decide)
  have Z3375:=zb 5 2 (by decide)
  have Z3382:=zb 6 0 (by decide)
  have Z3388:=zb 6 4 (by decide)
  have Z3412:=zb 9 0 (by decide)
  have Z3413:=zb 9 1 (by decide)
  have Z3417:=zb 9 3 (by decide)
  have Z3418:=zb 9 4 (by decide)
  have Z3452:=zb 13 1 (by decide)
  have Z3454:=zb 13 2 (by decide)
  have Z3455:=zb 13 3 (by decide)
  have Z3456:=zb 13 4 (by decide)
  have Z3458:=zb 13 5 (by decide)
  have Z3462:=zb 14 1 (by decide)
  have Z3464:=zb 14 3 (by decide)
  have Z3465:=zb 14 4 (by decide)
  have Z3472:=zb 15 3 (by decide)
  have Z3488:=zb 17 0 (by decide)
  have Z3489:=zb 17 1 (by decide)
  have Z3493:=zb 17 3 (by decide)
  have Z3495:=zb 17 4 (by decide)
  have Z3496:=zb 17 5 (by decide)
  have Z3498:=zb 18 0 (by decide)
  have Z3500:=zb 18 1 (by decide)
  have Z3501:=zb 18 2 (by decide)
  have Z3503:=zb 18 3 (by decide)
  have Z3505:=zb 18 4 (by decide)
  have Z3506:=zb 18 5 (by decide)
  have Z3517:=zb 20 0 (by decide)
  have Z3519:=zb 20 1 (by decide)
  have Z3531:=zb 21 3 (by decide)
  have Z3540:=zb 22 3 (by decide)
  have Z3553:=zb 24 0 (by decide)
  have Z3555:=zb 24 1 (by decide)
  have Z3563:=zb 25 0 (by decide)
  have Z3566:=zb 25 2 (by decide)
  have Z3569:=zb 25 4 (by decide)
  have Z3570:=zb 25 5 (by decide)
  have Z3572:=zb 26 0 (by decide)
  have Z3574:=zb 26 1 (by decide)
  have Z3575:=zb 26 2 (by decide)
  have Z3579:=zb 26 5 (by decide)
  have Z3581:=zb 27 0 (by decide)
  have Z3582:=zb 27 1 (by decide)
  have Z3585:=zb 27 3 (by decide)
  have Z3586:=zb 27 4 (by decide)
  have Z3587:=zb 27 5 (by decide)
  have Z3589:=zb 28 0 (by decide)
  have Z3591:=zb 28 1 (by decide)
  have Z3593:=zb 28 2 (by decide)
  intro h16 h22 h48 h72 h78 h84 h87 h88 h92 h93 h94 h112
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u72 := negOk (f:=f) (i:=72) (fun eq => h72 ((cell (p:=z) (x:=7) (s:=1) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := posOk (f:=f) (i:=84) ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mpr h84)
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u88 := posOk (f:=f) (i:=88) ((cell (p:=z) (x:=23) (s:=1) (by decide) (by decide)).mpr h88)
  have u92 := negOk (f:=f) (i:=92) (fun eq => h92 ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mp eq))
  have u93 := negOk (f:=f) (i:=93) (fun eq => h93 ((cell (p:=z) (x:=28) (s:=1) (by decide) (by decide)).mp eq))
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := (m.pinC 0 0 (by decide))
  have u65 := (m.pinC 0 1 (by decide))
  have u80 := (R u16 (m.sepC 15 (by decide)) 16)
  have u20 := (R u84 (m.sepC 19 (by decide)) 84)
  have u86 := (R u22 (m.sepC 21 (by decide)) 22)
  have u24 := (R u88 (m.sepC 23 (by decide)) 88)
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
  have good : Claims4 f s29784 := ⟨⟨⟨⟨⟨⟨bk1.1.1.1.1.2.1,(m.conC 11 (by decide)),bk1.1.1.1.1.2.1,bk1.1.1.1.1.2.1⟩,⟨(R u22 Z1113 22),(R (zp true [13,31,41] [] 0 0 (by decide)) u78 78),(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z2022,(zp false [17,63] [46] 0 1 (by decide)),Z2022,Z2022⟩,⟨(R Z2839 u87 87),(R (zp false [6,29,51] [] 0 0 (by decide)) u94 94),(R Z2839 u87 87),(R Z2839 u87 87)⟩⟩,⟨⟨Z182,(m.conC 6 (by decide)),Z182,Z182⟩,⟨Z1360,(R (zp true [22,31,61] [] 0 0 (by decide)) u87 87),Z1360,Z1360⟩,⟨bk107.2.1.1.1.2.2,(zp false [51,53] [46] 0 1 (by decide)),bk107.2.1.1.1.2.2,bk107.2.1.1.1.2.2⟩,⟨Z2992,(R (zp false [17,27,63] [] 0 0 (by decide)) u92 92),Z2992,Z2992⟩⟩,⟨⟨Z472,(R (R (zp true [7,13,26] [] 0 0 (by decide)) u72 72) u78 78),Z472,Z472⟩,⟨Z1573,(R (R (R (zp true [28,38,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1573,Z1573⟩,⟨bk113.1.1.1.2.2.2,(R (zp false [3,29,54] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.2,bk113.1.1.1.2.2.2⟩,⟨Z3198,(R (zp false [20,27,57] [] 0 0 (by decide)) u92 92),Z3198,Z3198⟩⟩,⟨⟨(R Z773 u80 80),(R (R (zp true [11,14,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨bk107.1.1.2.2.1.1,(R (zp false [3,27] [46] 0 1 (by decide)) u92 92),bk107.1.1.2.2.1.1,bk107.1.1.2.2.1.1⟩,⟨Z2668,(R (R (zp false [5,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2668,Z2668⟩,⟨Z3337,(R (zp false [27,33,53] [] 0 0 (by decide)) u92 92),Z3337,Z3337⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.1.2,(zb 38 4 (by decide)),bk65.1.1.2.2.1.2,bk65.1.1.2.2.1.2⟩,⟨(R Z1173 u24 24),(R (zp true [13,59,61] [] 0 0 (by decide)) u78 78),(R Z1173 u24 24),(R Z1173 u24 24)⟩,⟨Z2053,(R (zp false [20,29] [40] 1 0 (by decide)) u94 94),Z2053,Z2053⟩,⟨(R Z2866 u24 24),(zp false [9,17,63] [] 0 0 (by decide)),(R Z2866 u24 24),(R Z2866 u24 24)⟩⟩,⟨⟨bk65.2.2.1.1.1,(R (R (zp true [13,28] [16] 1 0 (by decide)) u78 78) u93 93),bk65.2.2.1.1.1,bk65.2.2.1.1.1⟩,⟨(R Z1411 u92 92),(R (zp true [22,61,62] [] 0 0 (by decide)) u87 87),(R Z1411 u92 92),(R Z1411 u92 92)⟩,⟨bk107.2.1.1.2.2.2,(R (zp false [3,5,27] [] 0 0 (by decide)) u92 92),bk107.2.1.1.2.2.2,bk107.2.1.1.2.2.2⟩,⟨bk107.2.2.2.2.2.2,(zp false [17,53,57] [] 0 0 (by decide)),bk107.2.2.2.2.2.2,bk107.2.2.2.2.2.2⟩⟩,⟨⟨(R Z508 u78 78),(R (R (zp true [7,22,35] [] 0 0 (by decide)) u72 72) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1589,(R (R (zp true [31,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1589,Z1589⟩,⟨bk49.1.2.2.1.1,(zp false [5,6,17] [] 0 0 (by decide)),bk49.1.2.2.1.1,bk49.1.2.2.1.1⟩,⟨Z3239,(zp false [20,30,63] [] 0 0 (by decide)),Z3239,Z3239⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.1 49),(zp true [11,31,41] [] 0 0 (by decide)),(R u49 bk1.1.2.2.2.2.1 49),(R u49 bk1.1.2.2.2.2.1 49)⟩,⟨Z1876,(zp false [5,17] [46] 0 1 (by decide)),Z1876,Z1876⟩,⟨bk113.2.2.1.2.2.2,(R (zp false [5,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.2.2,bk113.2.2.1.2.2.2⟩,⟨Z3455,(R (zp false [29,33,51] [] 0 0 (by decide)) u94 94),Z3455,Z3455⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.1,(zb 51 2 (by decide)),bk65.1.2.1.2.2.1,bk65.1.2.1.2.2.1⟩,⟨(R Z1306 u93 93),(R (R (R (zp true [14,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R Z1306 u93 93),(R Z1306 u93 93)⟩,⟨(R (R Z2101 u72 72) u112 112),(R (zp false [24,29] [40] 1 0 (by decide)) u94 94),(R (R Z2101 u72 72) u112 112),(R (R Z2101 u72 72) u112 112)⟩,⟨Z2887,(R (zp false [9,29,33] [] 0 0 (by decide)) u94 94),Z2887,Z2887⟩⟩,⟨⟨Z309,(zp true [26,31] [16] 1 0 (by decide)),Z309,Z309⟩,⟨(R Z1439 u20 20),(R (R (zp true [25,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z1439 u20 20),(R Z1439 u20 20)⟩,⟨bk109.2.1.1.2.2.2,(zp false [3,9,39] [] 0 0 (by decide)),bk109.2.1.1.2.2.2,bk109.2.1.1.2.2.2⟩,⟨Z3099,(R (zp false [18,29,30] [] 0 0 (by decide)) u94 94),Z3099,Z3099⟩⟩,⟨⟨bk107.1.1.1.2.2.2,(R (zp true [7,31,55] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.2.2,bk107.1.1.1.2.2.2⟩,⟨Z1626,(zp true [37,38,55] [] 0 0 (by decide)),Z1626,Z1626⟩,⟨bk113.2.1.1.1.1,(zp false [5,17,24] [] 0 0 (by decide)),bk113.2.1.1.1.1,bk113.2.1.1.1.1⟩,⟨Z3271,(R (zp false [24,27,39] [] 0 0 (by decide)) u92 92),Z3271,Z3271⟩⟩,⟨⟨(R Z959 u20 20),(zp true [11,55,61] [] 0 0 (by decide)),(R Z959 u20 20),(R Z959 u20 20)⟩,⟨Z1943,(zp false [5,63] [46] 0 1 (by decide)),Z1943,Z1943⟩,⟨Z2772,(zp false [5,51,53] [] 0 0 (by decide)),Z2772,Z2772⟩,⟨Z3505,(R (zp false [29,54,57] [] 0 0 (by decide)) u94 94),Z3505,Z3505⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.2,(zb 57 3 (by decide)),bk65.2.1.1.2.1.2,bk65.2.1.1.2.1.2⟩,⟨Z1322,(R (R (zp true [14,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1322,Z1322⟩,⟨Z2205,(R (zp false [29,53] [40] 1 0 (by decide)) u94 94),Z2205,Z2205⟩,⟨Z2972,(zp false [17,20,51] [] 0 0 (by decide)),Z2972,Z2972⟩⟩,⟨⟨(R u16 Z358 16),(R (R (zp true [47,59] [16] 1 0 (by decide)) u48 48) u112 112),(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1526,(zp true [26,38,59] [] 0 0 (by decide)),Z1526,Z1526⟩,⟨bk109.2.1.2.2.2.1,(zp false [3,20,39] [] 0 0 (by decide)),bk109.2.1.2.2.2.1,bk109.2.1.2.2.2.1⟩,⟨Z3158,(zp false [18,53,57] [] 0 0 (by decide)),Z3158,Z3158⟩⟩,⟨⟨bk45.1.1.1.2.2.1,(R (R (R (zp true [7,47,55] [] 0 0 (by decide)) u48 48) u72 72) u112 112),bk45.1.1.1.2.2.1,bk45.1.1.1.2.2.1⟩,⟨Z1755,(R (R (zp true [47,55,59] [] 0 0 (by decide)) u48 48) u112 112),Z1755,Z1755⟩,⟨Z2628,(zp false [5,18,54] [] 0 0 (by decide)),Z2628,Z2628⟩,⟨Z3305,(zp false [24,53,63] [] 0 0 (by decide)),Z3305,Z3305⟩⟩,⟨⟨(R (R u84 Z1039 84) u92 92),(R (zp true [13,25,31] [] 0 0 (by decide)) u78 78),(R (R u84 Z1039 84) u92 92),(R (R u84 Z1039 84) u92 92)⟩,⟨Z1986,(R (zp false [9,29] [40] 1 0 (by decide)) u94 94),Z1986,Z1986⟩,⟨Z2808,(R (zp false [6,20,27] [] 0 0 (by decide)) u92 92),Z2808,Z2808⟩,⟨Z3581,(zp false [39,51,53] [] 0 0 (by decide)),Z3581,Z3581⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),(zb 33 3 (by decide)),(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R (R u22 Z1119 22) u24 24),(R (R (R (zp true [13,37,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R (R u22 Z1119 22) u24 24),(R (R u22 Z1119 22) u24 24)⟩,⟨Z2032,(R (zp false [18,27] [46] 0 1 (by decide)) u92 92),Z2032,Z2032⟩,⟨Z2843,(R (zp false [6,29,63] [] 0 0 (by decide)) u94 94),Z2843,Z2843⟩⟩,⟨⟨Z194,(zb 62 5 (by decide)),Z194,Z194⟩,⟨Z1368,(R (R (R (zp true [22,37,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1368,Z1368⟩,⟨bk107.1.2.1.2.2.1,(zp false [53,57] [40] 1 0 (by decide)),bk107.1.2.1.2.2.1,bk107.1.2.1.2.2.1⟩,⟨Z2996,(R (zp false [17,29,51] [] 0 0 (by decide)) u94 94),Z2996,Z2996⟩⟩,⟨⟨Z483,(R (R (R (R (zp true [7,13,47] [] 0 0 (by decide)) u48 48) u72 72) u78 78) u112 112),Z483,Z483⟩,⟨Z1577,(R (R (R (zp true [28,47,61] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1577,Z1577⟩,⟨bk113.1.1.2.2.1,(zp false [3,30,53] [] 0 0 (by decide)),bk113.1.1.2.2.1,bk113.1.1.2.2.1⟩,⟨(R Z3207 u94 94),(R (zp false [20,29,39] [] 0 0 (by decide)) u94 94),(R Z3207 u94 94),(R Z3207 u94 94)⟩⟩,⟨⟨(R u16 Z778 16),(R (zp true [11,22,31] [] 0 0 (by decide)) u87 87),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1837,(zp false [3,30] [46] 0 1 (by decide)),Z1837,Z1837⟩,⟨(R u84 Z2672 84),(R (zp false [5,27,51] [] 0 0 (by decide)) u92 92),(R u84 Z2672 84),(R u84 Z2672 84)⟩,⟨Z3357,(R (zp false [27,53,54] [] 0 0 (by decide)) u92 92),Z3357,Z3357⟩⟩⟩,⟨⟨⟨Z35,(zb 41 4 (by decide)),Z35,Z35⟩,⟨Z1255,(R (zp true [14,22,38] [] 0 0 (by decide)) u87 87),Z1255,Z1255⟩,⟨Z2061,(zp false [20,33] [40] 1 0 (by decide)),Z2061,Z2061⟩,⟨(R u88 Z2870 88),(zp false [9,20,33] [] 0 0 (by decide)),(R u88 Z2870 88),(R u88 Z2870 88)⟩⟩,⟨⟨Z262,(R (zp true [13,61] [16] 1 0 (by decide)) u78 78),Z262,Z262⟩,⟨Z1417,(R (zp true [25,28,31] [] 0 0 (by decide)) u93 93),Z1417,Z1417⟩,⟨bk45.2.1.1.1.1,(zp false [3,5,39] [] 0 0 (by decide)),bk45.2.1.1.1.1,bk45.2.1.1.1.1⟩,⟨Z3063,(R (zp false [18,20,29] [] 0 0 (by decide)) u94 94),Z3063,Z3063⟩⟩,⟨⟨Z512,(R (R (zp true [7,22,59] [] 0 0 (by decide)) u72 72) u87 87),Z512,Z512⟩,⟨Z1593,(zp true [31,59,61] [] 0 0 (by decide)),Z1593,Z1593⟩,⟨bk49.1.2.2.1.2.2,(R (zp false [5,6,29] [] 0 0 (by decide)) u94 94),bk49.1.2.2.1.2.2,bk49.1.2.2.1.2.2⟩,⟨Z3252,(zp false [20,39,54] [] 0 0 (by decide)),Z3252,Z3252⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.1 113),(zp true [11,35,38] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.2.1 113),(R u113 bk65.1.2.2.2.2.1 113)⟩,⟨Z1884,(R (zp false [5,27] [40] 1 0 (by decide)) u92 92),Z1884,Z1884⟩,⟨Z2731,(zp false [5,30,53] [] 0 0 (by decide)),Z2731,Z2731⟩,⟨Z3464,(R (zp false [29,33,63] [] 0 0 (by decide)) u94 94),Z3464,Z3464⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.2.2,(zb 53 1 (by decide)),bk65.1.2.1.2.2.2,bk65.1.2.1.2.2.2⟩,⟨Z1310,(zp true [14,31,38] [] 0 0 (by decide)),Z1310,Z1310⟩,⟨(R u109 bk107.1.2.1.2.1.1 109),(R (zp false [27,30] [40] 1 0 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.1 109),(R u109 bk107.1.2.1.2.1.1 109)⟩,⟨bk113.2.2.2.2.1.1,(R (zp false [9,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.2.1.1,bk113.2.2.2.2.1.1⟩⟩,⟨⟨Z323,(R (R (R (zp true [28,47] [32] 0 1 (by decide)) u48 48) u93 93) u112 112),Z323,Z323⟩,⟨Z1477,(R (R (R (zp true [26,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1477,Z1477⟩,⟨bk109.1.2.1.2.2.1,(R (zp false [3,17,29] [] 0 0 (by decide)) u94 94),bk109.1.2.1.2.2.1,bk109.1.2.1.2.2.1⟩,⟨(R Z3103 u92 92),(R (zp false [18,29,53] [] 0 0 (by decide)) u94 94),(R Z3103 u92 92),(R Z3103 u92 92)⟩⟩,⟨⟨(R u16 Z577 16),(R (R (R (zp true [7,35,47] [] 0 0 (by decide)) u48 48) u72 72) u112 112),(R u16 Z577 16),(R u16 Z577 16)⟩,⟨Z1638,(R (R (zp true [38,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1638,Z1638⟩,⟨bk49.2.1.2.1.2.1,(zp false [5,17,51] [] 0 0 (by decide)),bk49.2.1.2.1.2.1,bk49.2.1.2.1.2.1⟩,⟨Z3279,(R (zp false [24,27,63] [] 0 0 (by decide)) u92 92),Z3279,Z3279⟩⟩,⟨⟨(R u84 Z971 84),(R (zp true [13,14,37] [] 0 0 (by decide)) u78 78),(R u84 Z971 84),(R u84 Z971 84)⟩,⟨Z1967,(zp false [6,20] [46] 0 1 (by decide)),Z1967,Z1967⟩,⟨(R Z2782 u86 86),(zp false [5,53,57] [] 0 0 (by decide)),(R Z2782 u86 86),(R Z2782 u86 86)⟩,⟨Z3531,(zp false [30,33,53] [] 0 0 (by decide)),Z3531,Z3531⟩⟩⟩,⟨⟨⟨Z139,(zb 59 1 (by decide)),Z139,Z139⟩,⟨Z1326,(R (R (zp true [22,26,28] [] 0 0 (by decide)) u87 87) u93 93),Z1326,Z1326⟩,⟨bk43.1.2.2.1.2.1,(R (zp false [29,57] [46] 0 1 (by decide)) u94 94),bk43.1.2.2.1.2.1,bk43.1.2.2.1.2.1⟩,⟨Z2978,(R (zp false [17,24,27] [] 0 0 (by decide)) u92 92),Z2978,Z2978⟩⟩,⟨⟨Z366,(R (R (zp true [47,62] [16] 1 0 (by decide)) u48 48) u112 112),Z366,Z366⟩,⟨(R u22 Z1530 22),(R (R (zp true [26,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 bk43.2.2.1.1.2.1 45),(zp false [3,20,63] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.1 45),(R u45 bk43.2.2.1.1.2.1 45)⟩,⟨Z3176,(R (zp false [20,24,27] [] 0 0 (by decide)) u92 92),Z3176,Z3176⟩⟩,⟨⟨(R u16 Z682 16),(R (zp true [7,55,59] [] 0 0 (by decide)) u72 72),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1771,(R (R (zp true [47,59,62] [] 0 0 (by decide)) u48 48) u112 112),Z1771,Z1771⟩,⟨(R Z2652 u20 20),(R (zp false [5,20,27] [] 0 0 (by decide)) u92 92),(R Z2652 u20 20),(R Z2652 u20 20)⟩,⟨(R Z3314 u112 112),(R (R (zp false [27,29,39] [] 0 0 (by decide)) u92 92) u94 94),(R Z3314 u112 112),(R Z3314 u112 112)⟩⟩,⟨⟨(R (R (R Z1089 u86 86) u87 87) u93 93),(R (zp true [13,26,35] [] 0 0 (by decide)) u78 78),(R (R (R Z1089 u86 86) u87 87) u93 93),(R (R (R Z1089 u86 86) u87 87) u93 93)⟩,⟨Z1990,(zp false [9,63] [40] 1 0 (by decide)),Z1990,Z1990⟩,⟨Z2815,(zp false [6,20,54] [] 0 0 (by decide)),Z2815,Z2815⟩,⟨Z3587,(zp false [39,57,63] [] 0 0 (by decide)),Z3587,Z3587⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.1,(zb 35 2 (by decide)),bk65.1.1.1.1.1,bk65.1.1.1.1.1⟩,⟨Z1162,(R (zp true [13,38,62] [] 0 0 (by decide)) u78 78),Z1162,Z1162⟩,⟨Z2043,(zp false [18,51] [46] 0 1 (by decide)),Z2043,Z2043⟩,⟨Z2851,(zp false [6,39,54] [] 0 0 (by decide)),Z2851,Z2851⟩⟩,⟨⟨bk65.2.2.1.2.1.2,(R (zp true [7,31] [32] 0 1 (by decide)) u72 72),bk65.2.2.1.2.1.2,bk65.2.2.1.2.1.2⟩,⟨Z1382,(R (zp true [22,38,62] [] 0 0 (by decide)) u87 87),Z1382,Z1382⟩,⟨bk43.2.1.2.1.2.1,(zp false [54,63] [46] 0 1 (by decide)),bk43.2.1.2.1.2.1,bk43.2.1.2.1.2.1⟩,⟨bk43.2.2.2.1.2.1,(R (zp false [17,29,63] [] 0 0 (by decide)) u94 94),bk43.2.2.2.1.2.1,bk43.2.2.2.1.2.1⟩⟩,⟨⟨Z489,(R (R (zp true [7,13,62] [] 0 0 (by decide)) u72 72) u78 78),Z489,Z489⟩,⟨Z1581,(zp true [31,35,59] [] 0 0 (by decide)),Z1581,Z1581⟩,⟨bk113.1.1.2.2.2.2,(zp false [3,39,53] [] 0 0 (by decide)),bk113.1.1.2.2.2.2,bk113.1.1.2.2.2.2⟩,⟨Z3211,(R (zp false [20,29,57] [] 0 0 (by decide)) u94 94),Z3211,Z3211⟩⟩,⟨⟨(R u16 Z783 16),(R (zp true [11,26,28] [] 0 0 (by decide)) u93 93),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1851,(zp false [3,39] [40] 1 0 (by decide)),Z1851,Z1851⟩,⟨Z2681,(R (zp false [5,27,63] [] 0 0 (by decide)) u92 92),Z2681,Z2681⟩,⟨Z3382,(R (zp false [29,30,33] [] 0 0 (by decide)) u94 94),Z3382,Z3382⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.1,(zb 44 1 (by decide)),bk1.1.2.1.2.1.1,bk1.1.2.1.2.1.1⟩,⟨Z1276,(R (zp true [14,22,62] [] 0 0 (by decide)) u87 87),Z1276,Z1276⟩,⟨Z2076,(zp false [20,51] [46] 0 1 (by decide)),Z2076,Z2076⟩,⟨Z2877,(zp false [9,24,57] [] 0 0 (by decide)),Z2877,Z2877⟩⟩,⟨⟨(R (R (R Z294 u72 72) u78 78) u86 86),(R (zp true [22,31] [32] 0 0 (by decide)) u87 87),(R (R (R Z294 u72 72) u78 78) u86 86),(R (R (R Z294 u72 72) u78 78) u86 86)⟩,⟨Z1425,(zp true [25,31,59] [] 0 0 (by decide)),Z1425,Z1425⟩,⟨bk45.2.1.1.2.2.2,(zp false [3,5,57] [] 0 0 (by decide)),bk45.2.1.1.2.2.2,bk45.2.1.1.2.2.2⟩,⟨Z3073,(zp false [18,20,53] [] 0 0 (by decide)),Z3073,Z3073⟩⟩,⟨⟨bk107.1.1.1.2.1.1,(R (R (zp true [7,26,28] [] 0 0 (by decide)) u72 72) u93 93),bk107.1.1.1.2.1.1,bk107.1.1.1.2.1.1⟩,⟨Z1608,(zp true [35,37,55] [] 0 0 (by decide)),Z1608,Z1608⟩,⟨bk49.1.2.1.1.2.2,(zp false [5,6,57] [] 0 0 (by decide)),bk49.1.2.1.1.2.2,bk49.1.2.1.1.2.2⟩,⟨Z3261,(zp false [20,51,63] [] 0 0 (by decide)),Z3261,Z3261⟩⟩,⟨⟨(R Z907 u20 20),(zp true [11,37,61] [] 0 0 (by decide)),(R Z907 u20 20),(R Z907 u20 20)⟩,⟨Z1888,(zp false [5,30] [46] 0 1 (by decide)),Z1888,Z1888⟩,⟨(R u22 Z2749 22),(zp false [5,33,53] [] 0 0 (by decide)),(R u22 Z2749 22),(R u22 Z2749 22)⟩,⟨Z3489,(R (zp false [29,39,63] [] 0 0 (by decide)) u94 94),Z3489,Z3489⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.1,(m.conC 3 (by decide)),bk65.1.2.1.1.2.1,bk65.1.2.1.1.2.1⟩,⟨Z1314,(R (R (zp true [14,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1314,Z1314⟩,⟨Z2176,(R (zp false [27,53] [40] 1 0 (by decide)) u92 92),Z2176,Z2176⟩,⟨Z2942,(zp false [17,18,20] [] 0 0 (by decide)),Z2942,Z2942⟩⟩,⟨⟨(R Z348 u72 72),(R (R (zp true [31,47] [32] 0 1 (by decide)) u48 48) u112 112),(R Z348 u72 72),(R Z348 u72 72)⟩,⟨Z1490,(zp true [26,31,59] [] 0 0 (by decide)),Z1490,Z1490⟩,⟨(R u109 Z2328 109),(R (zp false [3,18,29] [] 0 0 (by decide)) u94 94),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨bk45.2.2.2.1.1,(zp false [18,30,53] [] 0 0 (by decide)),bk45.2.2.2.1.1,bk45.2.2.2.1.1⟩⟩,⟨⟨(R Z613 u80 80),(R (R (R (zp true [7,37,47] [] 0 0 (by decide)) u48 48) u72 72) u112 112),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨(R (R (R Z1674 u80 80) u92 92) u94 94),(zp true [38,55,59] [] 0 0 (by decide)),(R (R (R Z1674 u80 80) u92 92) u94 94),(R (R (R Z1674 u80 80) u92 92) u94 94)⟩,⟨bk113.2.1.2.2.1,(zp false [5,18,20] [] 0 0 (by decide)),bk113.2.1.2.2.1,bk113.2.1.2.2.1⟩,⟨Z3291,(R (zp false [24,29,54] [] 0 0 (by decide)) u94 94),Z3291,Z3291⟩⟩,⟨⟨(R u84 Z1019 84),(R (R (R (zp true [13,22,28] [] 0 0 (by decide)) u78 78) u87 87) u93 93),(R u84 Z1019 84),(R u84 Z1019 84)⟩,⟨Z1976,(zp false [6,30] [46] 0 1 (by decide)),Z1976,Z1976⟩,⟨(R Z2786 u86 86),(R (zp false [6,17,29] [] 0 0 (by decide)) u94 94),(R Z2786 u86 86),(R Z2786 u86 86)⟩,⟨Z3563,(zp false [30,51,53] [] 0 0 (by decide)),Z3563,Z3563⟩⟩⟩,⟨⟨⟨(R Z164 u20 20),(m.conC 1 (by decide)),(R Z164 u20 20),(R Z164 u20 20)⟩,⟨Z1341,(R (R (zp true [22,28,31] [] 0 0 (by decide)) u87 87) u93 93),Z1341,Z1341⟩,⟨bk107.1.2.2.2.2.1,(zp false [30,53] [46] 0 1 (by decide)),bk107.1.2.2.2.2.1,bk107.1.2.2.2.2.1⟩,⟨Z2984,(zp false [17,24,57] [] 0 0 (by decide)),Z2984,Z2984⟩⟩,⟨⟨bk1.2.2.2.2.1.2,(R (R (zp true [7,11,22] [] 0 0 (by decide)) u72 72) u87 87),bk1.2.2.2.2.1.2,bk1.2.2.2.2.1.2⟩,⟨(R u22 Z1534 22),(R (zp true [28,31,41] [] 0 0 (by decide)) u93 93),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨bk49.1.1.1.1.2.2,(R (zp false [3,27,39] [] 0 0 (by decide)) u92 92),bk49.1.1.1.1.2.2,bk49.1.1.1.1.2.2⟩,⟨Z3182,(zp false [20,24,63] [] 0 0 (by decide)),Z3182,Z3182⟩⟩,⟨⟨Z696,(R (zp true [11,13,26] [] 0 0 (by decide)) u78 78),Z696,Z696⟩,⟨Z1779,(zp false [3,5] [40] 1 0 (by decide)),Z1779,Z1779⟩,⟨Z2660,(zp false [5,20,39] [] 0 0 (by decide)),Z2660,Z2660⟩,⟨Z3318,(R (R (zp false [27,29,57] [] 0 0 (by decide)) u92 92) u94 94),Z3318,Z3318⟩⟩,⟨⟨(R (R Z1094 u87 87) u93 93),(R (zp true [13,26,61] [] 0 0 (by decide)) u78 78),(R (R Z1094 u87 87) u93 93),(R (R Z1094 u87 87) u93 93)⟩,⟨Z1994,(R (zp false [17,27] [46] 0 1 (by decide)) u92 92),Z1994,Z1994⟩,⟨Z2821,(zp false [6,24,54] [] 0 0 (by decide)),Z2821,Z2821⟩,(zb 28 3 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.2,(zb 37 4 (by decide)),bk65.1.1.1.2.2.2,bk65.1.1.1.2.2.2⟩,⟨Z1166,(R (R (R (zp true [13,47,59] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1166,Z1166⟩,⟨Z2048,(zp false [18,63] [46] 0 1 (by decide)),Z2048,Z2048⟩,⟨Z2861,(R (zp false [9,17,27] [] 0 0 (by decide)) u92 92),Z2861,Z2861⟩⟩,⟨⟨bk65.2.2.1.2.2.1,(R (zp true [11,13] [32] 0 1 (by decide)) u78 78),bk65.2.2.1.2.2.1,bk65.2.2.1.2.2.1⟩,⟨(R Z1407 u92 92),(R (R (R (zp true [22,47,61] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R Z1407 u92 92),(R Z1407 u92 92)⟩,⟨bk43.2.2.1.1.1,(zp false [3,5,9] [] 0 0 (by decide)),bk43.2.2.1.1.1,bk43.2.2.1.1.1⟩,⟨bk107.2.2.2.1.2.2,(zp false [17,39,53] [] 0 0 (by decide)),bk107.2.2.2.1.2.2,bk107.2.2.2.1.2.2⟩⟩,⟨⟨Z501,(R (zp true [7,14,61] [] 0 0 (by decide)) u72 72),Z501,Z501⟩,⟨Z1585,(R (R (zp true [31,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1585,Z1585⟩,⟨bk113.1.1.1.1.1,(zp false [3,51,53] [] 0 0 (by decide)),bk113.1.1.1.1.1,bk113.1.1.1.1.1⟩,⟨Z3235,(zp false [20,30,51] [] 0 0 (by decide)),Z3235,Z3235⟩⟩,⟨⟨(R u16 Z791 16),(zp true [11,26,59] [] 0 0 (by decide)),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1863,(zp false [3,51] [46] 0 1 (by decide)),Z1863,Z1863⟩,⟨bk113.2.2.1.1.2.2,(R (zp false [5,29,51] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.2,bk113.2.2.1.1.2.2⟩,⟨Z3417,(R (zp false [29,30,54] [] 0 0 (by decide)) u94 94),Z3417,Z3417⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.2,(zb 48 1 (by decide)),bk1.1.2.2.1.2.2,bk1.1.2.2.1.2.2⟩,⟨(R Z1301 u93 93),(zp true [14,26,62] [] 0 0 (by decide)),(R Z1301 u93 93),(R Z1301 u93 93)⟩,⟨(R (R Z2097 u72 72) u112 112),(zp false [20,54] [46] 0 1 (by decide)),(R (R Z2097 u72 72) u112 112),(R (R Z2097 u72 72) u112 112)⟩,⟨Z2883,(R (zp false [9,27,53] [] 0 0 (by decide)) u92 92),Z2883,Z2883⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (zp true [22,62] [32] 0 1 (by decide)) u87 87),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R Z1434 u20 20),(R (R (zp true [25,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R Z1434 u20 20),(R Z1434 u20 20)⟩,⟨bk109.1.2.2.2.1,(zp false [3,6,39] [] 0 0 (by decide)),bk109.1.2.2.2.1,bk109.1.2.2.2.1⟩,⟨Z3089,(R (zp false [18,24,29] [] 0 0 (by decide)) u94 94),Z3089,Z3089⟩⟩,⟨⟨bk107.1.1.2.1.1,(R (zp true [7,31,35] [] 0 0 (by decide)) u72 72),bk107.1.1.2.1.1,bk107.1.1.2.1.1⟩,⟨(R (R Z1622 u87 87) u93 93),(R (R (zp true [35,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1622 u87 87) u93 93),(R (R Z1622 u87 87) u93 93)⟩,⟨bk113.1.2.1.2.2.1,(zp false [5,9,53] [] 0 0 (by decide)),bk113.1.2.1.2.2.1,bk113.1.2.1.2.2.1⟩,⟨Z3265,(zp false [20,54,63] [] 0 0 (by decide)),Z3265,Z3265⟩⟩,⟨⟨(R Z934 u86 86),(R (R (zp true [11,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z934 u86 86),(R Z934 u86 86)⟩,⟨bk109.1.1.2.2.1,(zp false [5,53] [40] 1 0 (by decide)),bk109.1.1.2.2.1,bk109.1.1.2.2.1⟩,⟨Z2762,(zp false [5,39,51] [] 0 0 (by decide)),Z2762,Z2762⟩,⟨Z3498,(R (zp false [29,51,63] [] 0 0 (by decide)) u94 94),Z3498,Z3498⟩⟩⟩,⟨⟨⟨bk1.2.1.1.2.1.2,(m.conC 9 (by decide)),bk1.2.1.1.2.1.2,bk1.2.1.1.2.1.2⟩,⟨Z1318,(zp true [14,41,59] [] 0 0 (by decide)),Z1318,Z1318⟩,⟨Z2201,(R (zp false [29,33] [40] 1 0 (by decide)) u94 94),Z2201,Z2201⟩,⟨Z2959,(R (zp false [17,20,27] [] 0 0 (by decide)) u92 92),Z2959,Z2959⟩⟩,⟨⟨(R Z352 u87 87),(R (R (zp true [41,47] [16] 1 0 (by decide)) u48 48) u112 112),(R Z352 u87 87),(R Z352 u87 87)⟩,⟨Z1522,(zp true [26,35,61] [] 0 0 (by decide)),Z1522,Z1522⟩,⟨bk45.2.1.2.1.2.1,(R (zp false [3,20,27] [] 0 0 (by decide)) u92 92),bk45.2.1.2.1.2.1,bk45.2.1.2.1.2.1⟩,⟨bk109.2.2.2.1.1,(zp false [18,39,53] [] 0 0 (by decide)),bk109.2.2.2.1.1,bk109.2.2.2.1.1⟩⟩,⟨⟨(R (R Z617 u80 80) u92 92),(R (R (R (zp true [7,38,47] [] 0 0 (by decide)) u48 48) u72 72) u112 112),(R (R Z617 u80 80) u92 92),(R (R Z617 u80 80) u92 92)⟩,⟨(R u113 bk65.2.1.2.2.2.1 113),(R (R (zp true [41,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.2.2.2.1 113),(R u113 bk65.2.1.2.2.2.1 113)⟩,⟨bk113.2.1.1.1.2.2,(zp false [5,18,33] [] 0 0 (by decide)),bk113.2.1.1.1.2.2,bk113.2.1.1.1.2.2⟩,⟨Z3297,(zp false [24,39,63] [] 0 0 (by decide)),Z3297,Z3297⟩⟩,⟨⟨(R u88 (R u84 Z1027 84) 88),(R (R (R (R (zp true [13,22,47] [] 0 0 (by decide)) u48 48) u78 78) u87 87) u112 112),(R u88 (R u84 Z1027 84) 88),(R u88 (R u84 Z1027 84) 88)⟩,⟨Z1982,(zp false [6,53] [46] 0 1 (by decide)),Z1982,Z1982⟩,⟨Z2795,(R (zp false [6,18,29] [] 0 0 (by decide)) u94 94),Z2795,Z2795⟩,⟨Z3572,(zp false [33,39,53] [] 0 0 (by decide)),Z3572,Z3572⟩⟩⟩,⟨⟨⟨(R u84 Z175 84),(zb 61 2 (by decide)),(R u84 Z175 84),(R u84 Z175 84)⟩,⟨(R (R Z1354 u92 92) u94 94),(R (R (zp true [22,28,59] [] 0 0 (by decide)) u87 87) u93 93),(R (R Z1354 u92 92) u94 94),(R (R Z1354 u92 92) u94 94)⟩,⟨bk107.1.2.2.2.1.1,(zp false [39,51] [46] 0 1 (by decide)),bk107.1.2.2.2.1.1,bk107.1.2.2.2.1.1⟩,⟨Z2988,(R (zp false [17,27,39] [] 0 0 (by decide)) u92 92),Z2988,Z2988⟩⟩,⟨⟨Z455,(R (R (R (zp true [7,11,47] [] 0 0 (by decide)) u48 48) u72 72) u112 112),Z455,Z455⟩,⟨Z1538,(R (zp true [28,31,62] [] 0 0 (by decide)) u93 93),Z1538,Z1538⟩,⟨bk49.1.2.1.1.2.1,(R (zp false [3,29,33] [] 0 0 (by decide)) u94 94),bk49.1.2.1.1.2.1,bk49.1.2.1.1.2.1⟩,⟨Z3186,(R (zp false [20,27,39] [] 0 0 (by decide)) u92 92),Z3186,Z3186⟩⟩,⟨⟨Z761,(R (R (R (zp true [11,13,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z761,Z761⟩,⟨Z1784,(zp false [3,18] [46] 0 1 (by decide)),Z1784,Z1784⟩,⟨(R u84 Z2664 84),(zp false [5,20,63] [] 0 0 (by decide)),(R u84 Z2664 84),(R u84 Z2664 84)⟩,⟨Z3324,(R (zp false [27,30,53] [] 0 0 (by decide)) u92 92),Z3324,Z3324⟩⟩,⟨⟨(R u22 Z1103 22),(R (R (zp true [13,28,59] [] 0 0 (by decide)) u78 78) u93 93),(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z2017,(zp false [17,53] [40] 1 0 (by decide)),Z2017,Z2017⟩,⟨(R Z2835 u87 87),(R (zp false [6,27,54] [] 0 0 (by decide)) u92 92),(R Z2835 u87 87),(R Z2835 u87 87)⟩,(zb 30 3 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.1.2.1,(zb 33 0 (by decide)),bk1.1.1.1.2.1,bk1.1.1.1.2.1⟩,⟨(R u22 Z1114 22),(R (R (R (zp true [13,31,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z2026,(zp false [18,20] [40] 1 0 (by decide)),Z2026,Z2026⟩,⟨Z2840,(R (zp false [6,29,53] [] 0 0 (by decide)) u94 94),Z2840,Z2840⟩⟩,⟨⟨(R u84 Z183 84),(zb 62 1 (by decide)),(R u84 Z183 84),(R u84 Z183 84)⟩,⟨Z1361,(R (zp true [22,31,62] [] 0 0 (by decide)) u87 87),Z1361,Z1361⟩,⟨bk107.2.1.1.2.1.1,(zp false [51,54] [46] 0 1 (by decide)),bk107.2.1.1.2.1.1,bk107.2.1.1.2.1.1⟩,⟨Z2993,(R (zp false [17,29,30] [] 0 0 (by decide)) u94 94),Z2993,Z2993⟩⟩,⟨⟨Z475,(R (R (R (zp true [7,13,28] [] 0 0 (by decide)) u72 72) u78 78) u93 93),Z475,Z475⟩,⟨Z1574,(R (R (R (zp true [28,41,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1574,Z1574⟩,⟨bk113.1.1.1.1.2.2,(R (zp false [3,29,57] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.2,bk113.1.1.1.1.2.2⟩,⟨Z3201,(R (zp false [20,27,63] [] 0 0 (by decide)) u92 92),Z3201,Z3201⟩⟩,⟨⟨(R Z774 u80 80),(zp true [11,14,55] [] 0 0 (by decide)),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨bk107.1.1.2.2.2.2,(R (zp false [3,29] [40] 1 0 (by decide)) u94 94),bk107.1.1.2.2.2.2,bk107.1.1.2.2.2.2⟩,⟨(R u84 Z2669 84),(R (zp false [5,27,30] [] 0 0 (by decide)) u92 92),(R u84 Z2669 84),(R u84 Z2669 84)⟩,⟨Z3351,(R (zp false [27,39,53] [] 0 0 (by decide)) u92 92),Z3351,Z3351⟩⟩⟩,⟨⟨⟨bk65.1.1.2.2.2.2,(zb 41 0 (by decide)),bk65.1.1.2.2.2.2,bk65.1.1.2.2.2.2⟩,⟨(R u88 (R u84 Z1245 84) 88),(R (zp true [14,22,26] [] 0 0 (by decide)) u87 87),(R u88 (R u84 Z1245 84) 88),(R u88 (R u84 Z1245 84) 88)⟩,⟨Z2055,(R (zp false [20,29] [46] 0 1 (by decide)) u94 94),Z2055,Z2055⟩,⟨Z2867,(R (zp false [9,18,29] [] 0 0 (by decide)) u94 94),Z2867,Z2867⟩⟩,⟨⟨Z244,(R (zp true [13,31] [32] 0 1 (by decide)) u78 78),Z244,Z244⟩,⟨Z1412,(zp true [25,26,37] [] 0 0 (by decide)),Z1412,Z1412⟩,⟨bk107.2.1.1.2.2.1,(R (zp false [3,5,29] [] 0 0 (by decide)) u94 94),bk107.2.1.1.2.2.1,bk107.2.1.1.2.2.1⟩,⟨bk107.2.2.2.2.2.1,(zp false [17,53,63] [] 0 0 (by decide)),bk107.2.2.2.2.2.1,bk107.2.2.2.2.2.1⟩⟩,⟨⟨Z509,(R (R (zp true [7,22,37] [] 0 0 (by decide)) u72 72) u87 87),Z509,Z509⟩,⟨Z1590,(R (R (zp true [31,47,61] [] 0 0 (by decide)) u48 48) u112 112),Z1590,Z1590⟩,⟨bk49.1.2.1.2.2.1,(zp false [5,6,18] [] 0 0 (by decide)),bk49.1.2.1.2.2.1,bk49.1.2.1.2.2.1⟩,⟨Z3241,(zp false [20,33,57] [] 0 0 (by decide)),Z3241,Z3241⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.2.2 49),(R (R (zp true [11,31,47] [] 0 0 (by decide)) u48 48) u112 112),(R u49 bk1.1.2.2.2.2.2 49),(R u49 bk1.1.2.2.2.2.2 49)⟩,⟨Z1877,(zp false [5,18] [40] 1 0 (by decide)),Z1877,Z1877⟩,⟨bk113.2.2.1.2.2.1,(zp false [5,30,33] [] 0 0 (by decide)),bk113.2.2.1.2.2.1,bk113.2.2.1.2.2.1⟩,⟨Z3456,(R (zp false [29,33,53] [] 0 0 (by decide)) u94 94),Z3456,Z3456⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.2.2,(zb 51 3 (by decide)),bk65.1.2.1.1.2.2,bk65.1.2.1.1.2.2⟩,⟨Z1307,(R (zp true [14,28,55] [] 0 0 (by decide)) u93 93),Z1307,Z1307⟩,⟨(R u45 bk43.1.2.1.1.2.1 45),(zp false [24,53] [40] 1 0 (by decide)),(R u45 bk43.1.2.1.1.2.1 45),(R u45 bk43.1.2.1.1.2.1 45)⟩,⟨Z2893,(R (zp false [9,29,51] [] 0 0 (by decide)) u94 94),Z2893,Z2893⟩⟩,⟨⟨Z310,(R (R (zp true [26,47] [16] 1 0 (by decide)) u48 48) u112 112),Z310,Z310⟩,⟨Z1467,(R (R (zp true [25,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1467,Z1467⟩,⟨bk109.2.1.1.1.2,(zp false [3,9,53] [] 0 0 (by decide)),bk109.2.1.1.1.2,bk109.2.1.1.1.2⟩,⟨(R Z3100 u92 92),(R (zp false [18,29,33] [] 0 0 (by decide)) u94 94),(R Z3100 u92 92),(R Z3100 u92 92)⟩⟩,⟨⟨Z559,(R (zp true [7,31,59] [] 0 0 (by decide)) u72 72),Z559,Z559⟩,⟨(R u16 Z1628 16),(R (R (zp true [37,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨bk113.1.2.2.2.2.2,(R (zp false [5,17,27] [] 0 0 (by decide)) u92 92),bk113.1.2.2.2.2.2,bk113.1.2.2.2.2.2⟩,⟨Z3273,(R (zp false [24,27,51] [] 0 0 (by decide)) u92 92),Z3273,Z3273⟩⟩,⟨⟨(R Z960 u20 20),(R (R (zp true [13,14,22] [] 0 0 (by decide)) u78 78) u87 87),(R Z960 u20 20),(R Z960 u20 20)⟩,⟨Z1955,(zp false [6,17] [46] 0 1 (by decide)),Z1955,Z1955⟩,⟨Z2774,(zp false [5,51,57] [] 0 0 (by decide)),Z2774,Z2774⟩,⟨Z3506,(R (zp false [29,54,63] [] 0 0 (by decide)) u94 94),Z3506,Z3506⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.2.1,(zb 57 4 (by decide)),bk65.2.1.1.2.2.1,bk65.2.1.1.2.2.1⟩,⟨Z1323,(R (R (zp true [14,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1323,Z1323⟩,⟨Z2206,(R (zp false [29,53] [46] 0 1 (by decide)) u94 94),Z2206,Z2206⟩,⟨Z2973,(zp false [17,20,53] [] 0 0 (by decide)),Z2973,Z2973⟩⟩,⟨⟨Z360,(R (R (zp true [47,59] [32] 0 1 (by decide)) u48 48) u112 112),Z360,Z360⟩,⟨(R u22 Z1527 22),(R (R (zp true [26,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨bk109.2.1.2.1.2,(zp false [3,20,51] [] 0 0 (by decide)),bk109.2.1.2.1.2,bk109.2.1.2.1.2⟩,⟨Z3169,(zp false [18,53,63] [] 0 0 (by decide)),Z3169,Z3169⟩⟩,⟨⟨bk109.1.1.1.2.1,(R (R (R (zp true [7,47,59] [] 0 0 (by decide)) u48 48) u72 72) u112 112),bk109.1.1.1.2.1,bk109.1.1.1.2.1⟩,⟨Z1756,(R (R (zp true [47,55,61] [] 0 0 (by decide)) u48 48) u112 112),Z1756,Z1756⟩,⟨Z2645,(zp false [5,18,57] [] 0 0 (by decide)),Z2645,Z2645⟩,⟨Z3308,(zp false [24,57,63] [] 0 0 (by decide)),Z3308,Z3308⟩⟩,⟨⟨Z1042,(R (R (R (zp true [13,25,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1042,Z1042⟩,⟨Z1987,(zp false [9,51] [40] 1 0 (by decide)),Z1987,Z1987⟩,⟨Z2809,(R (zp false [6,20,29] [] 0 0 (by decide)) u94 94),Z2809,Z2809⟩,⟨Z3582,(zp false [39,51,63] [] 0 0 (by decide)),Z3582,Z3582⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.1,(zb 33 4 (by decide)),bk65.1.1.1.1.2.1,bk65.1.1.1.1.2.1⟩,⟨Z1159,(R (zp true [13,37,59] [] 0 0 (by decide)) u78 78),Z1159,Z1159⟩,⟨Z2035,(R (zp false [18,29] [40] 1 0 (by decide)) u94 94),Z2035,Z2035⟩,⟨Z2845,(zp false [6,30,57] [] 0 0 (by decide)),Z2845,Z2845⟩⟩,⟨⟨bk1.2.2.1.2.1.2,(zb 63 2 (by decide)),bk1.2.2.1.2.1.2,bk1.2.2.1.2.1.2⟩,⟨Z1369,(R (R (R (zp true [22,38,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1369,Z1369⟩,⟨bk107.2.1.1.2.1.2,(zp false [53,57] [46] 0 1 (by decide)),bk107.2.1.1.2.1.2,bk107.2.1.1.2.1.2⟩,⟨Z2997,(R (zp false [17,29,53] [] 0 0 (by decide)) u94 94),Z2997,Z2997⟩⟩,⟨⟨Z484,(R (R (zp true [7,13,55] [] 0 0 (by decide)) u72 72) u78 78),Z484,Z484⟩,⟨Z1578,(R (R (R (zp true [28,47,62] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1578,Z1578⟩,⟨bk113.1.1.2.1.2.1,(zp false [3,33,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.1,bk113.1.1.2.1.2.1⟩,⟨(R Z3208 u94 94),(R (zp false [20,29,51] [] 0 0 (by decide)) u94 94),(R Z3208 u94 94),(R Z3208 u94 94)⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R (zp true [11,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1840,(zp false [3,33] [40] 1 0 (by decide)),Z1840,Z1840⟩,⟨(R u84 Z2673 84),(R (zp false [5,27,53] [] 0 0 (by decide)) u92 92),(R u84 Z2673 84),(R u84 Z2673 84)⟩,⟨Z3359,(R (zp false [27,53,57] [] 0 0 (by decide)) u92 92),Z3359,Z3359⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.1.2,(zb 41 5 (by decide)),bk1.1.2.1.2.1.2,bk1.1.2.1.2.1.2⟩,⟨Z1267,(R (R (R (zp true [14,22,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1267,Z1267⟩,⟨Z2062,(zp false [20,39] [40] 1 0 (by decide)),Z2062,Z2062⟩,⟨(R u88 Z2873 88),(R (zp false [9,24,27] [] 0 0 (by decide)) u92 92),(R u88 Z2873 88),(R u88 Z2873 88)⟩⟩,⟨⟨(R u22 Z263 22),(R (R (zp true [14,47] [16] 1 0 (by decide)) u48 48) u112 112),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1419,(R (R (R (zp true [25,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1419,Z1419⟩,⟨bk45.1.2.2.1.2.2,(zp false [3,5,51] [] 0 0 (by decide)),bk45.1.2.2.1.2.2,bk45.1.2.2.1.2.2⟩,⟨Z3065,(zp false [18,20,33] [] 0 0 (by decide)),Z3065,Z3065⟩⟩,⟨⟨bk43.1.1.1.1.1,(R (R (zp true [7,22,61] [] 0 0 (by decide)) u72 72) u87 87),bk43.1.1.1.1.1,bk43.1.1.1.1.1⟩,⟨Z1594,(zp true [31,59,62] [] 0 0 (by decide)),Z1594,Z1594⟩,⟨bk49.1.2.2.1.2.1,(zp false [5,6,30] [] 0 0 (by decide)),bk49.1.2.2.1.2.1,bk49.1.2.2.1.2.1⟩,⟨Z3255,(zp false [20,39,63] [] 0 0 (by decide)),Z3255,Z3255⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.2.2 113),(R (R (zp true [11,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.1.2.2.2.2.2 113),(R u113 bk65.1.2.2.2.2.2 113)⟩,⟨Z1885,(R (zp false [5,27] [46] 0 1 (by decide)) u92 92),Z1885,Z1885⟩,⟨Z2734,(zp false [5,30,54] [] 0 0 (by decide)),Z2734,Z2734⟩,⟨Z3465,(R (zp false [29,39,51] [] 0 0 (by decide)) u94 94),Z3465,Z3465⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.1,(zb 53 2 (by decide)),bk65.1.2.2.1.1,bk65.1.2.2.1.1⟩,⟨Z1311,(R (R (zp true [14,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1311,Z1311⟩,⟨(R u109 bk107.1.2.1.2.1.2 109),(R (zp false [27,30] [46] 0 1 (by decide)) u92 92),(R u109 bk107.1.2.1.2.1.2 109),(R u109 bk107.1.2.1.2.1.2 109)⟩,⟨bk113.2.2.2.1.2.1,(R (zp false [9,29,63] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.2.1,bk113.2.2.2.1.2.1⟩⟩,⟨⟨Z341,(R (zp true [28,55] [32] 0 1 (by decide)) u93 93),Z341,Z341⟩,⟨Z1487,(R (zp true [26,28,62] [] 0 0 (by decide)) u93 93),Z1487,Z1487⟩,⟨bk109.1.2.1.2.1,(zp false [3,17,39] [] 0 0 (by decide)),bk109.1.2.1.2.1,bk109.1.2.1.2.1⟩,⟨(R Z3104 u92 92),(R (zp false [18,29,54] [] 0 0 (by decide)) u94 94),(R Z3104 u92 92),(R Z3104 u92 92)⟩⟩,⟨⟨Z579,(R (zp true [7,35,55] [] 0 0 (by decide)) u72 72),Z579,Z579⟩,⟨(R u16 Z1644 16),(R (R (zp true [38,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z1644 16),(R u16 Z1644 16)⟩,⟨bk49.2.1.1.2.2.2,(zp false [5,17,53] [] 0 0 (by decide)),bk49.2.1.1.2.2.2,bk49.2.1.1.2.2.2⟩,⟨Z3282,(R (zp false [24,29,30] [] 0 0 (by decide)) u94 94),Z3282,Z3282⟩⟩,⟨⟨Z982,(R (zp true [13,14,38] [] 0 0 (by decide)) u78 78),Z982,Z982⟩,⟨Z1972,(R (zp false [6,27] [46] 0 1 (by decide)) u92 92),Z1972,Z1972⟩,⟨(R Z2783 u86 86),(zp false [5,53,63] [] 0 0 (by decide)),(R Z2783 u86 86),(R Z2783 u86 86)⟩,⟨Z3540,(zp false [30,33,57] [] 0 0 (by decide)),Z3540,Z3540⟩⟩⟩,⟨⟨⟨Z141,(zb 59 2 (by decide)),Z141,Z141⟩,⟨Z1327,(R (zp true [22,26,31] [] 0 0 (by decide)) u87 87),Z1327,Z1327⟩,⟨bk43.1.2.1.2.2.2,(R (zp false [29,63] [40] 1 0 (by decide)) u94 94),bk43.1.2.1.2.2.2,bk43.1.2.1.2.2.2⟩,⟨Z2979,(R (zp false [17,24,29] [] 0 0 (by decide)) u94 94),Z2979,Z2979⟩⟩,⟨⟨(R u16 Z368 16),(R (R (zp true [47,62] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1531,(R (R (zp true [26,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1531,Z1531⟩,⟨(R u109 bk107.2.2.1.1.2.2 109),(R (zp false [3,24,29] [] 0 0 (by decide)) u94 94),(R u109 bk107.2.2.1.1.2.2 109),(R u109 bk107.2.2.1.1.2.2 109)⟩,⟨Z3179,(R (zp false [20,24,29] [] 0 0 (by decide)) u94 94),Z3179,Z3179⟩⟩,⟨⟨(R u16 Z683 16),(R (zp true [7,55,62] [] 0 0 (by decide)) u72 72),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1774,(R (R (zp true [47,61,62] [] 0 0 (by decide)) u48 48) u112 112),Z1774,Z1774⟩,⟨(R Z2653 u20 20),(R (zp false [5,20,29] [] 0 0 (by decide)) u94 94),(R Z2653 u20 20),(R Z2653 u20 20)⟩,⟨(R Z3315 u112 112),(R (R (zp false [27,29,51] [] 0 0 (by decide)) u92 92) u94 94),(R Z3315 u112 112),(R Z3315 u112 112)⟩⟩,⟨⟨(R (R (R Z1090 u86 86) u87 87) u93 93),(R (zp true [13,26,37] [] 0 0 (by decide)) u78 78),(R (R (R Z1090 u86 86) u87 87) u93 93),(R (R (R Z1090 u86 86) u87 87) u93 93)⟩,⟨Z1991,(zp false [17,20] [40] 1 0 (by decide)),Z1991,Z1991⟩,⟨Z2816,(zp false [6,20,63] [] 0 0 (by decide)),Z2816,Z2816⟩,⟨Z3589,(zp false [51,53,57] [] 0 0 (by decide)),Z3589,Z3589⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.1.2.2,(zb 35 4 (by decide)),bk65.1.1.1.1.2.2,bk65.1.1.1.1.2.2⟩,⟨Z1163,(R (R (R (zp true [13,41,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1163,Z1163⟩,⟨Z2044,(zp false [18,53] [40] 1 0 (by decide)),Z2044,Z2044⟩,⟨Z2852,(zp false [6,39,63] [] 0 0 (by decide)),Z2852,Z2852⟩⟩,⟨⟨bk65.2.2.1.1.2.1,(R (R (R (zp true [7,47] [16] 1 0 (by decide)) u48 48) u72 72) u112 112),bk65.2.2.1.1.2.1,bk65.2.2.1.1.2.1⟩,⟨Z1383,(R (R (R (zp true [22,41,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1383,Z1383⟩,⟨bk43.2.1.2.2.1.1,(zp false [57,63] [40] 1 0 (by decide)),bk43.2.1.2.2.1.1,bk43.2.1.2.2.1.1⟩,⟨bk43.2.2.2.2.2.1,(zp false [17,30,53] [] 0 0 (by decide)),bk43.2.2.2.2.2.1,bk43.2.2.2.2.2.1⟩⟩,⟨⟨Z495,(R (R (zp true [7,14,22] [] 0 0 (by decide)) u72 72) u87 87),Z495,Z495⟩,⟨Z1582,(R (R (zp true [31,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1582,Z1582⟩,⟨bk113.1.1.2.2.2.1,(zp false [3,39,54] [] 0 0 (by decide)),bk113.1.1.2.2.2.1,bk113.1.1.2.2.2.1⟩,⟨Z3220,(R (zp false [20,29,63] [] 0 0 (by decide)) u94 94),Z3220,Z3220⟩⟩,⟨⟨(R u16 Z785 16),(zp true [11,26,35] [] 0 0 (by decide)),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1853,(zp false [3,39] [46] 0 0 (by decide)),Z1853,Z1853⟩,⟨bk49.2.2.1.1.2.2,(R (zp false [5,29,30] [] 0 0 (by decide)) u94 94),bk49.2.2.1.1.2.2,bk49.2.2.1.1.2.2⟩,⟨Z3388,(R (zp false [29,30,39] [] 0 0 (by decide)) u94 94),Z3388,Z3388⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.2.1,(m.conC 4 (by decide)),bk1.1.2.2.1.2.1,bk1.1.2.2.1.2.1⟩,⟨Z1278,(R (R (zp true [14,25,47] [] 0 0 (by decide)) u48 48) u112 112),Z1278,Z1278⟩,⟨Z2078,(zp false [20,53] [40] 1 0 (by decide)),Z2078,Z2078⟩,⟨(R u88 Z2879 88),(zp false [9,24,63] [] 0 0 (by decide)),(R u88 Z2879 88),(R u88 Z2879 88)⟩⟩,⟨⟨(R (R Z295 u72 72) u78 78),(R (R (R (zp true [22,47] [16] 1 0 (by decide)) u48 48) u87 87) u112 112),(R (R Z295 u72 72) u78 78),(R (R Z295 u72 72) u78 78)⟩,⟨Z1426,(zp true [25,31,61] [] 0 0 (by decide)),Z1426,Z1426⟩,⟨(R u45 Z2312 45),(zp false [3,5,63] [] 0 0 (by decide)),(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3075,(zp false [18,20,54] [] 0 0 (by decide)),Z3075,Z3075⟩⟩,⟨⟨bk107.1.1.1.1.1,(R (zp true [7,26,37] [] 0 0 (by decide)) u72 72),bk107.1.1.1.1.1,bk107.1.1.1.1.1⟩,⟨Z1617,(zp true [35,38,55] [] 0 0 (by decide)),Z1617,Z1617⟩,⟨bk113.1.2.2.1.1,(zp false [5,6,63] [] 0 0 (by decide)),bk113.1.2.2.1.1,bk113.1.2.2.1.1⟩,⟨Z3262,(zp false [20,53,54] [] 0 0 (by decide)),Z3262,Z3262⟩⟩,⟨⟨(R u84 Z923 84),(R (R (zp true [11,38,47] [] 0 0 (by decide)) u48 48) u112 112),(R u84 Z923 84),(R u84 Z923 84)⟩,⟨Z1889,(zp false [5,33] [40] 1 0 (by decide)),Z1889,Z1889⟩,⟨(R u22 Z2750 22),(zp false [5,33,54] [] 0 0 (by decide)),(R u22 Z2750 22),(R u22 Z2750 22)⟩,⟨Z3493,(R (zp false [29,51,53] [] 0 0 (by decide)) u94 94),Z3493,Z3493⟩⟩⟩,⟨⟨⟨Z87,(zb 54 5 (by decide)),Z87,Z87⟩,⟨Z1315,(R (R (zp true [14,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1315,Z1315⟩,⟨Z2177,(R (zp false [27,57] [40] 1 0 (by decide)) u92 92),Z2177,Z2177⟩,⟨Z2946,(R (zp false [17,18,27] [] 0 0 (by decide)) u92 92),Z2946,Z2946⟩⟩,⟨⟨(R (R Z349 u72 72) u87 87),(R (R (zp true [35,47] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z349 u72 72) u87 87),(R (R Z349 u72 72) u87 87)⟩,⟨Z1491,(zp true [26,31,61] [] 0 0 (by decide)),Z1491,Z1491⟩,⟨bk45.2.1.2.2.1,(zp false [3,18,39] [] 0 0 (by decide)),bk45.2.1.2.2.1,bk45.2.1.2.2.1⟩,⟨bk45.2.2.2.2.1.2,(zp false [18,33,39] [] 0 0 (by decide)),bk45.2.2.2.2.1.2,bk45.2.2.2.2.1.2⟩⟩,⟨⟨(R (R Z614 u80 80) u92 92),(R (zp true [7,37,55] [] 0 0 (by decide)) u72 72),(R (R Z614 u80 80) u92 92),(R (R Z614 u80 80) u92 92)⟩,⟨(R u49 bk1.2.1.2.2.1.1 49),(zp true [38,61,62] [] 0 0 (by decide)),(R u49 bk1.2.1.2.2.1.1 49),(R u49 bk1.2.1.2.2.1.1 49)⟩,⟨bk113.2.1.2.1.2.1,(R (zp false [5,18,27] [] 0 0 (by decide)) u92 92),bk113.2.1.2.1.2.1,bk113.2.1.2.1.2.1⟩,⟨Z3292,(R (zp false [24,29,57] [] 0 0 (by decide)) u94 94),Z3292,Z3292⟩⟩,⟨⟨(R u88 (R u84 Z1021 84) 88),(R (R (zp true [13,22,31] [] 0 0 (by decide)) u78 78) u87 87),(R u88 (R u84 Z1021 84) 88),(R u88 (R u84 Z1021 84) 88)⟩,⟨Z1979,(zp false [6,39] [46] 0 1 (by decide)),Z1979,Z1979⟩,⟨Z2787,(zp false [6,17,53] [] 0 0 (by decide)),Z2787,Z2787⟩,⟨Z3566,(zp false [30,51,54] [] 0 0 (by decide)),Z3566,Z3566⟩⟩⟩,⟨⟨⟨(R Z165 u20 20),(zb 61 0 (by decide)),(R Z165 u20 20),(R Z165 u20 20)⟩,⟨Z1342,(R (R (zp true [22,28,35] [] 0 0 (by decide)) u87 87) u93 93),Z1342,Z1342⟩,⟨bk107.1.2.2.2.2.2,(zp false [30,54] [46] 0 1 (by decide)),bk107.1.2.2.2.2.2,bk107.1.2.2.2.2.2⟩,⟨Z2985,(zp false [17,24,63] [] 0 0 (by decide)),Z2985,Z2985⟩⟩,⟨⟨bk65.2.2.2.2.2.2,(R (zp true [7,11,35] [] 0 0 (by decide)) u72 72),bk65.2.2.2.2.2.2,bk65.2.2.2.2.2.2⟩,⟨Z1535,(R (R (R (zp true [28,31,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1535,Z1535⟩,⟨bk49.1.1.1.2.1,(R (zp false [3,27,53] [] 0 0 (by decide)) u92 92),bk49.1.1.1.2.1,bk49.1.1.1.2.1⟩,⟨Z3183,(R (R (zp false [20,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3183,Z3183⟩⟩,⟨⟨Z724,(R (R (zp true [11,13,28] [] 0 0 (by decide)) u78 78) u93 93),Z724,Z724⟩,⟨Z1780,(zp false [3,5] [46] 0 1 (by decide)),Z1780,Z1780⟩,⟨(R u84 Z2661 84),(zp false [5,20,51] [] 0 0 (by decide)),(R u84 Z2661 84),(R u84 Z2661 84)⟩,⟨Z3319,(R (R (zp false [27,29,63] [] 0 0 (by decide)) u92 92) u94 94),Z3319,Z3319⟩⟩,⟨⟨(R u22 Z1100 22),(R (zp true [13,26,62] [] 0 0 (by decide)) u78 78),(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1995,(R (zp false [17,29] [40] 1 0 (by decide)) u94 94),Z1995,Z1995⟩,⟨Z2827,(R (R (zp false [6,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2827,Z2827⟩,(zb 28 4 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.1,(zb 38 0 (by decide)),bk65.1.1.2.1.1,bk65.1.1.2.1.1⟩,⟨Z1167,(R (R (R (zp true [13,47,61] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1167,Z1167⟩,⟨Z2049,(zp false [20,24] [40] 1 0 (by decide)),Z2049,Z2049⟩,⟨(R Z2863 u24 24),(R (zp false [9,17,29] [] 0 0 (by decide)) u94 94),(R Z2863 u24 24),(R Z2863 u24 24)⟩⟩,⟨⟨bk65.2.2.1.2.2.2,(zp true [11,31] [32] 0 1 (by decide)),bk65.2.2.1.2.2.2,bk65.2.2.1.2.2.2⟩,⟨(R Z1408 u92 92),(R (R (R (zp true [22,47,62] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R Z1408 u92 92),(R Z1408 u92 92)⟩,⟨bk107.2.1.2.1.2.1,(zp false [3,5,17] [] 0 0 (by decide)),bk107.2.1.2.1.2.1,bk107.2.1.2.1.2.1⟩,⟨bk107.2.2.2.1.2.1,(zp false [17,39,63] [] 0 0 (by decide)),bk107.2.2.2.1.2.1,bk107.2.2.2.1.2.1⟩⟩,⟨⟨Z505,(R (R (zp true [7,22,26] [] 0 0 (by decide)) u72 72) u87 87),Z505,Z505⟩,⟨Z1586,(zp true [31,41,59] [] 0 0 (by decide)),Z1586,Z1586⟩,⟨(R u113 Z2521 113),(zp false [3,53,54] [] 0 0 (by decide)),(R u113 Z2521 113),(R u113 Z2521 113)⟩,⟨Z3236,(zp false [20,30,53] [] 0 0 (by decide)),Z3236,Z3236⟩⟩,⟨⟨(R u16 Z794 16),(R (zp true [11,28,35] [] 0 0 (by decide)) u93 93),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1864,(zp false [3,53] [40] 1 0 (by decide)),Z1864,Z1864⟩,⟨bk113.2.2.1.1.2.1,(R (zp false [5,29,53] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.2.1,bk113.2.2.1.1.2.1⟩,⟨Z3418,(R (zp false [29,30,57] [] 0 0 (by decide)) u94 94),Z3418,Z3418⟩⟩⟩,⟨⟨⟨bk1.1.2.2.2.1.1,(zb 48 5 (by decide)),bk1.1.2.2.2.1.1,bk1.1.2.2.2.1.1⟩,⟨(R Z1302 u93 93),(R (zp true [14,28,31] [] 0 0 (by decide)) u93 93),(R Z1302 u93 93),(R Z1302 u93 93)⟩,⟨(R Z2098 u72 72),(zp false [20,57] [40] 1 0 (by decide)),(R Z2098 u72 72),(R Z2098 u72 72)⟩,⟨(R u88 Z2884 88),(R (zp false [9,27,57] [] 0 0 (by decide)) u92 92),(R u88 Z2884 88),(R u88 Z2884 88)⟩⟩,⟨⟨(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (zp true [25,47] [16] 1 0 (by decide)) u48 48) u112 112),(R (R (R Z299 u72 72) u78 78) u86 86),(R (R (R Z299 u72 72) u78 78) u86 86)⟩,⟨(R Z1435 u20 20),(zp true [25,41,55] [] 0 0 (by decide)),(R Z1435 u20 20),(R Z1435 u20 20)⟩,⟨bk109.2.1.1.1.1,(zp false [3,6,53] [] 0 0 (by decide)),bk109.2.1.1.1.1,bk109.2.1.1.1.1⟩,⟨Z3090,(zp false [18,24,53] [] 0 0 (by decide)),Z3090,Z3090⟩⟩,⟨⟨bk107.1.1.2.1.2.1,(R (zp true [7,31,37] [] 0 0 (by decide)) u72 72),bk107.1.1.2.1.2.1,bk107.1.1.2.1.2.1⟩,⟨(R Z1623 u87 87),(R (R (zp true [35,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z1623 u87 87),(R Z1623 u87 87)⟩,⟨bk113.1.2.2.2.2.1,(zp false [5,9,57] [] 0 0 (by decide)),bk113.1.2.2.2.2.1,bk113.1.2.2.2.2.1⟩,⟨Z3266,(zp false [20,57,63] [] 0 0 (by decide)),Z3266,Z3266⟩⟩,⟨⟨Z936,(R (R (zp true [11,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z936,Z936⟩,⟨bk109.1.1.2.1.2,(zp false [5,53] [46] 0 1 (by decide)),bk109.1.1.2.1.2,bk109.1.1.2.1.2⟩,⟨Z2763,(zp false [5,39,53] [] 0 0 (by decide)),Z2763,Z2763⟩,⟨Z3500,(R (zp false [29,53,54] [] 0 0 (by decide)) u94 94),Z3500,Z3500⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.2,(zb 55 4 (by decide)),bk65.2.1.2.1.2.2,bk65.2.1.2.1.2.2⟩,⟨Z1319,(zp true [14,41,61] [] 0 0 (by decide)),Z1319,Z1319⟩,⟨Z2202,(R (zp false [29,39] [40] 1 0 (by decide)) u94 94),Z2202,Z2202⟩,⟨Z2962,(R (zp false [17,20,29] [] 0 0 (by decide)) u94 94),Z2962,Z2962⟩⟩,⟨⟨Z354,(R (R (zp true [41,47] [32] 0 1 (by decide)) u48 48) u112 112),Z354,Z354⟩,⟨Z1523,(R (R (zp true [26,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1523,Z1523⟩,⟨bk45.2.1.2.1.1,(R (zp false [3,20,29] [] 0 0 (by decide)) u94 94),bk45.2.1.2.1.1,bk45.2.1.2.1.1⟩,⟨bk109.2.2.2.2.2.2,(zp false [18,39,57] [] 0 0 (by decide)),bk109.2.2.2.2.2.2,bk109.2.2.2.2.2.2⟩⟩,⟨⟨Z618,(R (zp true [7,38,55] [] 0 0 (by decide)) u72 72),Z618,Z618⟩,⟨Z1731,(R (R (zp true [41,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1731,Z1731⟩,⟨bk113.2.1.1.2.2.2,(zp false [5,18,39] [] 0 0 (by decide)),bk113.2.1.1.2.2.2,bk113.2.1.1.2.2.2⟩,⟨Z3299,(zp false [24,51,57] [] 0 0 (by decide)),Z3299,Z3299⟩⟩,⟨⟨(R u88 (R u84 Z1028 84) 88),(R (R (zp true [13,22,55] [] 0 0 (by decide)) u78 78) u87 87),(R u88 (R u84 Z1028 84) 88),(R u88 (R u84 Z1028 84) 88)⟩,⟨Z1983,(zp false [6,54] [46] 0 1 (by decide)),Z1983,Z1983⟩,⟨Z2796,(zp false [6,18,39] [] 0 0 (by decide)),Z2796,Z2796⟩,⟨Z3574,(zp false [33,39,63] [] 0 0 (by decide)),Z3574,Z3574⟩⟩⟩,⟨⟨⟨Z176,(zb 61 4 (by decide)),Z176,Z176⟩,⟨(R (R Z1355 u92 92) u94 94),(R (R (zp true [22,28,62] [] 0 0 (by decide)) u87 87) u93 93),(R (R Z1355 u92 92) u94 94),(R (R Z1355 u92 92) u94 94)⟩,⟨bk107.1.2.2.1.2.1,(zp false [39,54] [46] 0 1 (by decide)),bk107.1.2.2.1.2.1,bk107.1.2.2.1.2.1⟩,⟨Z2989,(R (zp false [17,27,53] [] 0 0 (by decide)) u92 92),Z2989,Z2989⟩⟩,⟨⟨Z459,(R (zp true [7,11,55] [] 0 0 (by decide)) u72 72),Z459,Z459⟩,⟨(R u22 Z1539 22),(R (R (R (zp true [28,35,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u49 Z2505 49),(R (zp false [3,29,39] [] 0 0 (by decide)) u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,⟨Z3189,(R (zp false [20,27,51] [] 0 0 (by decide)) u92 92),Z3189,Z3189⟩⟩,⟨⟨Z764,(R (zp true [11,13,61] [] 0 0 (by decide)) u78 78),Z764,Z764⟩,⟨bk43.1.1.2.1.2.2,(zp false [3,20] [40] 1 0 (by decide)),bk43.1.1.2.1.2.2,bk43.1.1.2.1.2.2⟩,⟨Z2665,(R (zp false [5,24,29] [] 0 0 (by decide)) u94 94),Z2665,Z2665⟩,⟨Z3326,(R (zp false [27,30,54] [] 0 0 (by decide)) u92 92),Z3326,Z3326⟩⟩,⟨⟨(R u22 Z1104 22),(R (R (zp true [13,28,61] [] 0 0 (by decide)) u78 78) u93 93),(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z2018,(zp false [17,53] [46] 0 1 (by decide)),Z2018,Z2018⟩,⟨(R Z2836 u87 87),(R (zp false [6,29,30] [] 0 0 (by decide)) u94 94),(R Z2836 u87 87),(R Z2836 u87 87)⟩,(m.conC 5 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.1,(zb 33 1 (by decide)),bk1.1.1.2.1.2.1,bk1.1.1.2.1.2.1⟩,⟨(R u22 Z1115 22),(R (zp true [13,31,61] [] 0 0 (by decide)) u78 78),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z2028,(zp false [18,20] [46] 0 1 (by decide)),Z2028,Z2028⟩,⟨Z2841,(R (zp false [6,29,54] [] 0 0 (by decide)) u94 94),Z2841,Z2841⟩⟩,⟨⟨(R u84 Z187 84),(zb 62 2 (by decide)),(R u84 Z187 84),(R u84 Z187 84)⟩,⟨Z1362,(R (zp true [22,35,38] [] 0 0 (by decide)) u87 87),Z1362,Z1362⟩,⟨bk107.2.1.1.1.2.1,(zp false [51,57] [40] 1 0 (by decide)),bk107.2.1.1.1.2.1,bk107.2.1.1.1.2.1⟩,⟨Z2994,(R (zp false [17,29,33] [] 0 0 (by decide)) u94 94),Z2994,Z2994⟩⟩,⟨⟨Z478,(R (R (zp true [7,13,35] [] 0 0 (by decide)) u72 72) u78 78),Z478,Z478⟩,⟨Z1575,(R (R (R (zp true [28,47,55] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1575,Z1575⟩,⟨bk113.1.1.1.1.2.1,(R (zp false [3,29,63] [] 0 0 (by decide)) u94 94),bk113.1.1.1.1.2.1,bk113.1.1.1.1.2.1⟩,⟨Z3205,(R (zp false [20,29,30] [] 0 0 (by decide)) u94 94),Z3205,Z3205⟩⟩,⟨⟨(R Z775 u80 80),(zp true [11,14,59] [] 0 0 (by decide)),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨bk107.1.1.2.2.2.1,(R (zp false [3,29] [46] 0 1 (by decide)) u94 94),bk107.1.1.2.2.2.1,bk107.1.1.2.2.2.1⟩,⟨(R u84 Z2670 84),(R (zp false [5,27,33] [] 0 0 (by decide)) u92 92),(R u84 Z2670 84),(R u84 Z2670 84)⟩,⟨Z3352,(R (zp false [27,39,63] [] 0 0 (by decide)) u92 92),Z3352,Z3352⟩⟩⟩,⟨⟨⟨bk65.1.2.1.1.1,(zb 41 1 (by decide)),bk65.1.2.1.1.1,bk65.1.2.1.1.1⟩,⟨(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88),(R (R (zp true [14,22,28] [] 0 0 (by decide)) u87 87) u93 93),(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88),(R u88 (R (R (R Z1251 u72 72) u86 86) u87 87) 88)⟩,⟨Z2056,(zp false [20,30] [40] 1 0 (by decide)),Z2056,Z2056⟩,⟨Z2868,(R (zp false [9,20,27] [] 0 0 (by decide)) u92 92),Z2868,Z2868⟩⟩,⟨⟨Z247,(R (R (R (zp true [13,47] [16] 1 0 (by decide)) u48 48) u78 78) u112 112),Z247,Z247⟩,⟨Z1414,(R (R (zp true [25,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1414,Z1414⟩,⟨bk107.2.2.1.1.1,(zp false [3,5,30] [] 0 0 (by decide)),bk107.2.2.1.1.1,bk107.2.2.1.1.1⟩,⟨bk107.2.2.1.2.2.1,(zp false [17,57,63] [] 0 0 (by decide)),bk107.2.2.1.2.2.1,bk107.2.2.1.2.2.1⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R (R (zp true [7,22,47] [] 0 0 (by decide)) u48 48) u72 72) u87 87) u112 112),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨Z1591,(R (R (zp true [31,47,62] [] 0 0 (by decide)) u48 48) u112 112),Z1591,Z1591⟩,⟨bk49.1.2.1.2.1,(zp false [5,6,20] [] 0 0 (by decide)),bk49.1.2.1.2.1,bk49.1.2.1.2.1⟩,⟨Z3246,(zp false [20,33,63] [] 0 0 (by decide)),Z3246,Z3246⟩⟩,⟨⟨(R u49 bk1.2.1.1.1.1 49),(zp true [11,31,55] [] 0 0 (by decide)),(R u49 bk1.2.1.1.1.1 49),(R u49 bk1.2.1.1.1.1 49)⟩,⟨Z1879,(zp false [5,20] [40] 1 0 (by decide)),Z1879,Z1879⟩,⟨bk113.2.1.2.2.2.2,(zp false [5,30,39] [] 0 0 (by decide)),bk113.2.1.2.2.2.2,bk113.2.1.2.2.2.2⟩,⟨Z3458,(R (zp false [29,33,54] [] 0 0 (by decide)) u94 94),Z3458,Z3458⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.1,(zb 51 4 (by decide)),bk65.1.2.1.2.1.1,bk65.1.2.1.2.1.1⟩,⟨Z1308,(R (zp true [14,28,59] [] 0 0 (by decide)) u93 93),Z1308,Z1308⟩,⟨(R u109 bk107.1.2.1.1.2.1 109),(R (R (zp false [27,29] [40] 1 0 (by decide)) u92 92) u94 94),(R u109 bk107.1.2.1.1.2.1 109),(R u109 bk107.1.2.1.1.2.1 109)⟩,⟨bk49.2.2.2.1.2.2,(R (zp false [9,29,53] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.2.2,bk49.2.2.2.1.2.2⟩⟩,⟨⟨Z320,(R (R (zp true [26,47] [32] 0 1 (by decide)) u48 48) u112 112),Z320,Z320⟩,⟨Z1468,(zp true [25,55,59] [] 0 0 (by decide)),Z1468,Z1468⟩,⟨bk109.1.2.1.2.2.2,(zp false [3,17,20] [] 0 0 (by decide)),bk109.1.2.1.2.2.2,bk109.1.2.1.2.2.2⟩,⟨(R Z3101 u92 92),(R (zp false [18,29,39] [] 0 0 (by decide)) u94 94),(R Z3101 u92 92),(R Z3101 u92 92)⟩⟩,⟨⟨Z565,(R (zp true [7,35,37] [] 0 0 (by decide)) u72 72),Z565,Z565⟩,⟨(R u16 Z1631 16),(R (R (zp true [37,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z1631 16),(R u16 Z1631 16)⟩,⟨bk113.1.2.1.2.1,(R (zp false [5,17,29] [] 0 0 (by decide)) u94 94),bk113.1.2.1.2.1,bk113.1.2.1.2.1⟩,⟨Z3275,(R (zp false [24,27,54] [] 0 0 (by decide)) u92 92),Z3275,Z3275⟩⟩,⟨⟨Z962,(R (R (zp true [13,14,28] [] 0 0 (by decide)) u78 78) u93 93),Z962,Z962⟩,⟨Z1956,(zp false [6,18] [46] 0 1 (by decide)),Z1956,Z1956⟩,⟨Z2777,(zp false [5,51,63] [] 0 0 (by decide)),Z2777,Z2777⟩,⟨Z3517,(R (zp false [29,57,63] [] 0 0 (by decide)) u94 94),Z3517,Z3517⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.1,(m.conC 2 (by decide)),bk65.2.1.1.1.2.1,bk65.2.1.1.1.2.1⟩,⟨Z1324,(zp true [14,59,61] [] 0 0 (by decide)),Z1324,Z1324⟩,⟨bk43.2.1.1.1.1,(R (zp false [29,54] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.1.1,bk43.2.1.1.1.1⟩,⟨Z2975,(zp false [17,20,54] [] 0 0 (by decide)),Z2975,Z2975⟩⟩,⟨⟨(R u16 Z362 16),(R (R (zp true [47,61] [16] 1 0 (by decide)) u48 48) u112 112),(R u16 Z362 16),(R u16 Z362 16)⟩,⟨(R u22 Z1528 22),(R (R (zp true [26,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨(R u45 bk43.2.2.1.1.2.2 45),(zp false [3,20,53] [] 0 0 (by decide)),(R u45 bk43.2.2.1.1.2.2 45),(R u45 bk43.2.2.1.1.2.2 45)⟩,⟨Z3171,(zp false [18,54,57] [] 0 0 (by decide)),Z3171,Z3171⟩⟩,⟨⟨bk109.1.1.1.1.2,(R (R (R (zp true [7,47,61] [] 0 0 (by decide)) u48 48) u72 72) u112 112),bk109.1.1.1.1.2,bk109.1.1.1.1.2⟩,⟨Z1768,(R (R (zp true [47,55,62] [] 0 0 (by decide)) u48 48) u112 112),Z1768,Z1768⟩,⟨(R Z2650 u20 20),(zp false [5,18,63] [] 0 0 (by decide)),(R Z2650 u20 20),(R Z2650 u20 20)⟩,⟨(R Z3311 u112 112),(R (R (zp false [27,29,30] [] 0 0 (by decide)) u92 92) u94 94),(R Z3311 u112 112),(R Z3311 u112 112)⟩⟩,⟨⟨(R u22 Z1044 22),(R (R (zp true [13,26,28] [] 0 0 (by decide)) u78 78) u93 93),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1988,(zp false [9,53] [40] 1 0 (by decide)),Z1988,Z1988⟩,⟨Z2810,(zp false [6,20,51] [] 0 0 (by decide)),Z2810,Z2810⟩,⟨Z3585,(zp false [39,53,63] [] 0 0 (by decide)),Z3585,Z3585⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.1,(zb 33 5 (by decide)),bk65.1.1.1.2.1,bk65.1.1.1.2.1⟩,⟨Z1160,(R (zp true [13,37,62] [] 0 0 (by decide)) u78 78),Z1160,Z1160⟩,⟨Z2038,(R (zp false [18,29] [46] 0 1 (by decide)) u94 94),Z2038,Z2038⟩,⟨Z2846,(zp false [6,33,39] [] 0 0 (by decide)),Z2846,Z2846⟩⟩,⟨⟨bk1.2.2.1.1.2.2,(zb 63 3 (by decide)),bk1.2.2.1.1.2.2,bk1.2.2.1.1.2.2⟩,⟨Z1371,(R (zp true [22,38,55] [] 0 0 (by decide)) u87 87),Z1371,Z1371⟩,⟨(R u107 Z2241 107),(zp false [53,63] [40] 1 0 (by decide)),(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨Z2998,(R (zp false [17,29,54] [] 0 0 (by decide)) u94 94),Z2998,Z2998⟩⟩,⟨⟨Z485,(R (R (zp true [7,13,59] [] 0 0 (by decide)) u72 72) u78 78),Z485,Z485⟩,⟨Z1579,(R (zp true [28,59,61] [] 0 0 (by decide)) u93 93),Z1579,Z1579⟩,⟨bk113.1.1.2.1.1,(zp false [3,33,54] [] 0 0 (by decide)),bk113.1.1.2.1.1,bk113.1.1.2.1.1⟩,⟨(R Z3209 u94 94),(R (zp false [20,29,53] [] 0 0 (by decide)) u94 94),(R Z3209 u94 94),(R Z3209 u94 94)⟩⟩,⟨⟨(R u16 Z780 16),(R (R (zp true [11,25,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1849,(zp false [3,33] [46] 0 1 (by decide)),Z1849,Z1849⟩,⟨(R u84 Z2674 84),(R (zp false [5,27,54] [] 0 0 (by decide)) u92 92),(R u84 Z2674 84),(R u84 Z2674 84)⟩,⟨Z3373,(R (zp false [27,53,63] [] 0 0 (by decide)) u92 92),Z3373,Z3373⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.1,(zb 42 2 (by decide)),bk1.1.2.1.2.2.1,bk1.1.2.1.2.2.1⟩,⟨Z1273,(R (zp true [14,22,55] [] 0 0 (by decide)) u87 87),Z1273,Z1273⟩,⟨Z2065,(zp false [20,39] [46] 0 1 (by decide)),Z2065,Z2065⟩,⟨(R u88 Z2875 88),(R (zp false [9,24,29] [] 0 0 (by decide)) u94 94),(R u88 Z2875 88),(R u88 Z2875 88)⟩⟩,⟨⟨(R u22 Z267 22),(R (R (zp true [14,47] [32] 0 1 (by decide)) u48 48) u112 112),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1420,(zp true [25,31,41] [] 0 0 (by decide)),Z1420,Z1420⟩,⟨bk45.1.2.1.2.2.1,(zp false [3,5,53] [] 0 0 (by decide)),bk45.1.2.1.2.2.1,bk45.1.2.1.2.2.1⟩,⟨Z3067,(zp false [18,20,39] [] 0 0 (by decide)),Z3067,Z3067⟩⟩,⟨⟨bk43.1.1.1.1.2.2,(R (R (zp true [7,22,62] [] 0 0 (by decide)) u72 72) u87 87),bk43.1.1.1.1.2.2,bk43.1.1.1.1.2.2⟩,⟨Z1604,(zp true [35,37,38] [] 0 0 (by decide)),Z1604,Z1604⟩,⟨bk49.1.2.2.2.2.2,(zp false [5,6,53] [] 0 0 (by decide)),bk49.1.2.2.2.2.2,bk49.1.2.2.2.2.2⟩,⟨Z3258,(zp false [20,51,53] [] 0 0 (by decide)),Z3258,Z3258⟩⟩,⟨⟨(R u113 bk65.2.1.1.1.1 113),(zp true [11,35,55] [] 0 0 (by decide)),(R u113 bk65.2.1.1.1.1 113),(R u113 bk65.2.1.1.1.1 113)⟩,⟨Z1886,(R (zp false [5,29] [40] 1 0 (by decide)) u94 94),Z1886,Z1886⟩,⟨(R u22 Z2747 22),(zp false [5,30,57] [] 0 0 (by decide)),(R u22 Z2747 22),(R u22 Z2747 22)⟩,⟨Z3472,(R (zp false [29,39,53] [] 0 0 (by decide)) u94 94),Z3472,Z3472⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.2,(zb 54 0 (by decide)),bk65.1.2.2.1.2.2,bk65.1.2.2.1.2.2⟩,⟨Z1312,(zp true [14,31,62] [] 0 0 (by decide)),Z1312,Z1312⟩,⟨Z2155,(R (zp false [27,39] [46] 0 1 (by decide)) u92 92),Z2155,Z2155⟩,⟨bk113.2.2.2.2.1.2,(zp false [9,51,63] [] 0 0 (by decide)),bk113.2.2.2.2.1.2,bk113.2.2.2.2.1.2⟩⟩,⟨⟨Z344,(zp true [31,38] [32] 0 0 (by decide)),Z344,Z344⟩,⟨Z1488,(zp true [26,31,38] [] 0 0 (by decide)),Z1488,Z1488⟩,⟨bk109.1.2.1.1.2,(zp false [3,17,53] [] 0 0 (by decide)),bk109.1.2.1.1.2,bk109.1.2.1.1.2⟩,⟨Z3105,(R (zp false [18,29,57] [] 0 0 (by decide)) u94 94),Z3105,Z3105⟩⟩,⟨⟨(R u16 Z582 16),(R (zp true [7,35,59] [] 0 0 (by decide)) u72 72),(R u16 Z582 16),(R u16 Z582 16)⟩,⟨(R Z1647 u24 24),(R (R (zp true [38,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z1647 u24 24),(R Z1647 u24 24)⟩,⟨bk49.2.1.1.1.2.1,(zp false [5,17,54] [] 0 0 (by decide)),bk49.2.1.1.1.2.1,bk49.2.1.1.1.2.1⟩,⟨Z3286,(R (zp false [24,29,39] [] 0 0 (by decide)) u94 94),Z3286,Z3286⟩⟩,⟨⟨(R Z988 u87 87),(R (R (R (zp true [13,14,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨Z1973,(R (zp false [6,29] [40] 1 0 (by decide)) u94 94),Z1973,Z1973⟩,⟨(R Z2784 u86 86),(zp false [5,57,63] [] 0 0 (by decide)),(R Z2784 u86 86),(R Z2784 u86 86)⟩,⟨Z3553,(zp false [30,39,53] [] 0 0 (by decide)),Z3553,Z3553⟩⟩⟩,⟨⟨⟨Z159,(m.conC 8 (by decide)),Z159,Z159⟩,⟨Z1330,(R (R (R (zp true [22,26,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1330,Z1330⟩,⟨bk43.2.1.1.2.1.2,(R (zp false [29,63] [46] 0 1 (by decide)) u94 94),bk43.2.1.1.2.1.2,bk43.2.1.1.2.1.2⟩,⟨Z2982,(zp false [17,24,39] [] 0 0 (by decide)),Z2982,Z2982⟩⟩,⟨⟨(R u16 Z371 16),(zp true [55,61] [32] 0 1 (by decide)),(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1532,(zp true [26,59,61] [] 0 0 (by decide)),Z1532,Z1532⟩,⟨(R u109 bk107.2.2.1.2.1.1 109),(zp false [3,24,39] [] 0 0 (by decide)),(R u109 bk107.2.2.1.2.1.1 109),(R u109 bk107.2.2.1.2.1.1 109)⟩,⟨Z3180,(zp false [20,24,30] [] 0 0 (by decide)),Z3180,Z3180⟩⟩,⟨⟨(R u16 Z685 16),(R (R (zp true [11,13,22] [] 0 0 (by decide)) u78 78) u87 87),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1775,(zp true [55,59,61] [] 0 0 (by decide)),Z1775,Z1775⟩,⟨(R Z2654 u20 20),(zp false [5,20,30] [] 0 0 (by decide)),(R Z2654 u20 20),(R Z2654 u20 20)⟩,⟨(R Z3316 u112 112),(R (R (zp false [27,29,53] [] 0 0 (by decide)) u92 92) u94 94),(R Z3316 u112 112),(R Z3316 u112 112)⟩⟩,⟨⟨(R (R Z1091 u86 86) u87 87),(R (R (R (zp true [13,26,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R (R Z1091 u86 86) u87 87),(R (R Z1091 u86 86) u87 87)⟩,⟨Z1992,(zp false [17,20] [46] 0 1 (by decide)),Z1992,Z1992⟩,⟨Z2818,(R (zp false [6,24,29] [] 0 0 (by decide)) u94 94),Z2818,Z2818⟩,⟨Z3591,(zp false [51,53,63] [] 0 0 (by decide)),Z3591,Z3591⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.1,(zb 37 1 (by decide)),bk65.1.1.2.1.2.1,bk65.1.1.2.1.2.1⟩,⟨Z1164,(R (zp true [13,41,61] [] 0 0 (by decide)) u78 78),Z1164,Z1164⟩,⟨Z2046,(zp false [18,53] [46] 0 1 (by decide)),Z2046,Z2046⟩,⟨Z2854,(zp false [6,54,63] [] 0 0 (by decide)),Z2854,Z2854⟩⟩,⟨⟨bk65.2.2.1.1.2.2,(R (R (R (zp true [7,47] [32] 0 0 (by decide)) u48 48) u72 72) u112 112),bk65.2.2.1.1.2.2,bk65.2.2.1.1.2.2⟩,⟨Z1386,(R (R (R (zp true [22,47,55] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1386,Z1386⟩,⟨bk43.2.1.2.1.1,(zp false [57,63] [46] 0 1 (by decide)),bk43.2.1.2.1.1,bk43.2.1.2.1.1⟩,⟨bk107.2.2.2.2.1.1,(zp false [17,30,54] [] 0 0 (by decide)),bk107.2.2.2.2.1.1,bk107.2.2.2.2.1.1⟩⟩,⟨⟨Z499,(R (zp true [7,14,37] [] 0 0 (by decide)) u72 72),Z499,Z499⟩,⟨Z1583,(R (R (zp true [31,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1583,Z1583⟩,⟨bk113.1.2.1.1.2.2,(zp false [3,39,57] [] 0 0 (by decide)),bk113.1.2.1.1.2.2,bk113.1.2.1.1.2.2⟩,⟨Z3232,(zp false [20,30,33] [] 0 0 (by decide)),Z3232,Z3232⟩⟩,⟨⟨(R u16 Z788 16),(zp true [11,26,37] [] 0 0 (by decide)),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1856,(zp false [3,39] [46] 0 1 (by decide)),Z1856,Z1856⟩,⟨bk49.2.2.1.2.1,(R (zp false [5,29,33] [] 0 0 (by decide)) u94 94),bk49.2.2.1.2.1,bk49.2.2.1.2.1⟩,⟨Z3412,(R (zp false [29,30,51] [] 0 0 (by decide)) u94 94),Z3412,Z3412⟩⟩⟩,⟨⟨⟨bk1.1.2.1.2.2.2,(m.conC 10 (by decide)),bk1.1.2.1.2.2.2,bk1.1.2.1.2.2.2⟩,⟨Z1283,(R (zp true [14,26,28] [] 0 0 (by decide)) u93 93),Z1283,Z1283⟩,⟨Z2081,(zp false [20,53] [46] 0 1 (by decide)),Z2081,Z2081⟩,⟨(R u88 Z2881 88),(R (R (zp false [9,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u88 Z2881 88),(R u88 Z2881 88)⟩⟩,⟨⟨(R (R Z296 u72 72) u86 86),(R (R (R (zp true [22,47] [32] 0 1 (by decide)) u48 48) u87 87) u112 112),(R (R Z296 u72 72) u86 86),(R (R Z296 u72 72) u86 86)⟩,⟨Z1429,(R (R (zp true [25,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1429,Z1429⟩,⟨bk109.1.2.2.2.2.2,(zp false [3,6,20] [] 0 0 (by decide)),bk109.1.2.2.2.2.2,bk109.1.2.2.2.2.2⟩,⟨Z3077,(zp false [18,20,57] [] 0 0 (by decide)),Z3077,Z3077⟩⟩,⟨⟨bk107.1.1.1.1.2.1,(R (R (R (zp true [7,26,47] [] 0 0 (by decide)) u48 48) u72 72) u112 112),bk107.1.1.1.1.2.1,bk107.1.1.1.1.2.1⟩,⟨(R (R Z1619 u87 87) u93 93),(R (R (zp true [35,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1619 u87 87) u93 93),(R (R Z1619 u87 87) u93 93)⟩,⟨bk113.1.2.2.1.2.1,(R (zp false [5,9,29] [] 0 0 (by decide)) u94 94),bk113.1.2.2.1.2.1,bk113.1.2.2.1.2.1⟩,⟨Z3263,(zp false [20,53,57] [] 0 0 (by decide)),Z3263,Z3263⟩⟩,⟨⟨(R u84 Z924 84),(zp true [11,38,55] [] 0 0 (by decide)),(R u84 Z924 84),(R u84 Z924 84)⟩,⟨bk45.1.1.2.2.1,(zp false [5,39] [46] 0 1 (by decide)),bk45.1.1.2.2.1,bk45.1.1.2.2.1⟩,⟨(R u22 Z2754 22),(zp false [5,33,57] [] 0 0 (by decide)),(R u22 Z2754 22),(R u22 Z2754 22)⟩,⟨Z3495,(R (zp false [29,51,54] [] 0 0 (by decide)) u94 94),Z3495,Z3495⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.2.2,(zb 55 0 (by decide)),bk1.2.1.2.1.2.2,bk1.2.1.2.1.2.2⟩,⟨Z1316,(zp true [14,38,61] [] 0 0 (by decide)),Z1316,Z1316⟩,⟨Z2178,(R (zp false [27,63] [40] 1 0 (by decide)) u92 92),Z2178,Z2178⟩,⟨Z2956,(R (zp false [17,18,29] [] 0 0 (by decide)) u94 94),Z2956,Z2956⟩⟩,⟨⟨(R (R Z350 u72 72) u87 87),(R (R (zp true [37,47] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z350 u72 72) u87 87),(R (R Z350 u72 72) u87 87)⟩,⟨Z1520,(zp true [26,35,37] [] 0 0 (by decide)),Z1520,Z1520⟩,⟨bk45.2.1.2.2.2.1,(zp false [3,18,53] [] 0 0 (by decide)),bk45.2.1.2.2.2.1,bk45.2.1.2.2.2.1⟩,⟨bk109.2.2.2.1.2.2,(zp false [18,33,53] [] 0 0 (by decide)),bk109.2.2.2.1.2.2,bk109.2.2.2.1.2.2⟩⟩,⟨⟨(R Z615 u92 92),(R (zp true [7,37,59] [] 0 0 (by decide)) u72 72),(R Z615 u92 92),(R Z615 u92 92)⟩,⟨(R u113 bk65.2.1.2.2.1.1 113),(R (R (zp true [41,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.2.2.1.1 113),(R u113 bk65.2.1.2.2.1.1 113)⟩,⟨bk113.2.1.1.2.2.1,(R (zp false [5,18,29] [] 0 0 (by decide)) u94 94),bk113.2.1.1.2.2.1,bk113.2.1.1.2.2.1⟩,⟨Z3294,(R (zp false [24,29,63] [] 0 0 (by decide)) u94 94),Z3294,Z3294⟩⟩,⟨⟨(R u88 (R u84 Z1022 84) 88),(R (R (zp true [13,22,37] [] 0 0 (by decide)) u78 78) u87 87),(R u88 (R u84 Z1022 84) 88),(R u88 (R u84 Z1022 84) 88)⟩,⟨Z1980,(zp false [6,51] [46] 0 1 (by decide)),Z1980,Z1980⟩,⟨Z2790,(zp false [6,17,54] [] 0 0 (by decide)),Z2790,Z2790⟩,⟨Z3569,(zp false [30,53,57] [] 0 0 (by decide)),Z3569,Z3569⟩⟩⟩,⟨⟨⟨(R Z166 u20 20),(zb 61 1 (by decide)),(R Z166 u20 20),(R Z166 u20 20)⟩,⟨Z1343,(R (R (zp true [22,28,38] [] 0 0 (by decide)) u87 87) u93 93),Z1343,Z1343⟩,⟨bk107.1.2.2.2.1.2,(zp false [33,53] [40] 1 0 (by decide)),bk107.1.2.2.2.1.2,bk107.1.2.2.2.1.2⟩,⟨Z2986,(R (R (zp false [17,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z2986,Z2986⟩⟩,⟨⟨bk65.2.2.2.2.1.2,(R (zp true [7,11,37] [] 0 0 (by decide)) u72 72),bk65.2.2.2.2.1.2,bk65.2.2.2.2.1.2⟩,⟨(R u22 Z1536 22),(R (zp true [28,31,59] [] 0 0 (by decide)) u93 93),(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨bk49.1.1.2.1.2.2,(R (zp false [3,27,57] [] 0 0 (by decide)) u92 92),bk49.1.1.2.1.2.2,bk49.1.1.2.1.2.2⟩,⟨Z3184,(R (zp false [20,27,30] [] 0 0 (by decide)) u92 92),Z3184,Z3184⟩⟩,⟨⟨(R u16 Z732 16),(R (zp true [11,13,31] [] 0 0 (by decide)) u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1781,(zp false [3,6] [46] 0 1 (by decide)),Z1781,Z1781⟩,⟨Z2662,(zp false [5,20,53] [] 0 0 (by decide)),Z2662,Z2662⟩,⟨Z3320,(R (zp false [27,30,39] [] 0 0 (by decide)) u92 92),Z3320,Z3320⟩⟩,⟨⟨(R u22 Z1101 22),(R (R (zp true [13,28,31] [] 0 0 (by decide)) u78 78) u93 93),(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1996,(R (zp false [17,29] [46] 0 1 (by decide)) u94 94),Z1996,Z1996⟩,⟨Z2830,(R (zp false [6,27,39] [] 0 0 (by decide)) u92 92),Z2830,Z2830⟩,(zb 28 5 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.2.1,(zb 38 2 (by decide)),bk65.1.1.2.2.2.1,bk65.1.1.2.2.2.1⟩,⟨Z1168,(R (R (R (zp true [13,47,62] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1168,Z1168⟩,⟨Z2050,(R (zp false [20,27] [40] 1 0 (by decide)) u92 92),Z2050,Z2050⟩,⟨(R Z2864 u24 24),(zp false [9,17,39] [] 0 0 (by decide)),(R Z2864 u24 24),(R Z2864 u24 24)⟩⟩,⟨⟨bk65.2.2.2.1.1,(R (R (zp true [11,47] [16] 1 0 (by decide)) u48 48) u112 112),bk65.2.2.2.1.1,bk65.2.2.2.1.1⟩,⟨(R Z1409 u92 92),(R (zp true [22,55,61] [] 0 0 (by decide)) u87 87),(R Z1409 u92 92),(R Z1409 u92 92)⟩,⟨bk107.2.1.2.2.1.1,(zp false [3,5,18] [] 0 0 (by decide)),bk107.2.1.2.2.1.1,bk107.2.1.2.2.1.1⟩,⟨bk107.2.2.2.1.1,(zp false [17,51,53] [] 0 0 (by decide)),bk107.2.2.2.1.1,bk107.2.2.2.1.1⟩⟩,⟨⟨(R Z506 u78 78),(R (R (R (zp true [7,22,28] [] 0 0 (by decide)) u72 72) u87 87) u93 93),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1587,(zp true [31,41,61] [] 0 0 (by decide)),Z1587,Z1587⟩,⟨Z2522,(zp false [3,53,57] [] 0 0 (by decide)),Z2522,Z2522⟩,⟨Z3237,(zp false [20,30,54] [] 0 0 (by decide)),Z3237,Z3237⟩⟩,⟨⟨(R u16 Z798 16),(R (R (R (zp true [11,28,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),(R u16 Z798 16),(R u16 Z798 16)⟩,⟨Z1866,(zp false [5,9] [40] 1 0 (by decide)),Z1866,Z1866⟩,⟨bk113.2.2.1.1.1,(R (zp false [5,29,54] [] 0 0 (by decide)) u94 94),bk113.2.2.1.1.1,bk113.2.2.1.1.1⟩,⟨Z3452,(R (zp false [29,30,63] [] 0 0 (by decide)) u94 94),Z3452,Z3452⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.1,(zb 51 0 (by decide)),bk1.1.2.1.1.2.1,bk1.1.2.1.1.2.1⟩,⟨Z1304,(R (zp true [14,28,38] [] 0 0 (by decide)) u93 93),Z1304,Z1304⟩,⟨(R (R Z2099 u72 72) u112 112),(zp false [20,63] [40] 1 0 (by decide)),(R (R Z2099 u72 72) u112 112),(R (R Z2099 u72 72) u112 112)⟩,⟨(R u88 Z2885 88),(R (zp false [9,27,63] [] 0 0 (by decide)) u92 92),(R u88 Z2885 88),(R u88 Z2885 88)⟩⟩,⟨⟨Z300,(R (R (zp true [25,47] [32] 0 1 (by decide)) u48 48) u112 112),Z300,Z300⟩,⟨(R Z1437 u20 20),(R (R (zp true [25,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R Z1437 u20 20),(R Z1437 u20 20)⟩,⟨bk109.1.2.2.1.2,(zp false [3,9,20] [] 0 0 (by decide)),bk109.1.2.2.1.2,bk109.1.2.2.1.2⟩,⟨Z3092,(R (R (zp false [18,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3092,Z3092⟩⟩,⟨⟨bk107.1.1.1.2.1.2,(R (zp true [7,31,38] [] 0 0 (by decide)) u72 72),bk107.1.1.1.2.1.2,bk107.1.1.1.2.1.2⟩,⟨(R (R Z1624 u87 87) u93 93),(R (R (zp true [35,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1624 u87 87) u93 93),(R (R Z1624 u87 87) u93 93)⟩,⟨bk113.1.2.2.2.1,(zp false [5,9,63] [] 0 0 (by decide)),bk113.1.2.2.2.1,bk113.1.2.2.2.1⟩,⟨Z3268,(R (R (zp false [24,27,29] [] 0 0 (by decide)) u92 92) u94 94),Z3268,Z3268⟩⟩,⟨⟨(R Z957 u20 20),(R (R (zp true [11,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R Z957 u20 20),(R Z957 u20 20)⟩,⟨bk109.1.1.2.2.2.2,(zp false [5,57] [40] 1 0 (by decide)),bk109.1.1.2.2.2.2,bk109.1.1.2.2.2.2⟩,⟨Z2768,(zp false [5,39,54] [] 0 0 (by decide)),Z2768,Z2768⟩,⟨Z3501,(R (zp false [29,53,57] [] 0 0 (by decide)) u94 94),Z3501,Z3501⟩⟩⟩,⟨⟨⟨bk65.2.1.2.1.2.1,(zb 57 0 (by decide)),bk65.2.1.2.1.2.1,bk65.2.1.2.1.2.1⟩,⟨Z1320,(R (R (zp true [14,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1320,Z1320⟩,⟨Z2203,(R (zp false [29,39] [46] 0 1 (by decide)) u94 94),Z2203,Z2203⟩,⟨Z2965,(zp false [17,20,30] [] 0 0 (by decide)),Z2965,Z2965⟩⟩,⟨⟨(R u16 Z355 16),(R (R (zp true [47,55] [16] 1 0 (by decide)) u48 48) u112 112),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨(R u22 Z1524 22),(zp true [26,37,61] [] 0 0 (by decide)),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨bk45.2.2.1.2.1,(zp false [3,20,30] [] 0 0 (by decide)),bk45.2.2.1.2.1,bk45.2.2.1.2.1⟩,⟨bk109.2.2.2.2.2.1,(zp false [18,39,63] [] 0 0 (by decide)),bk109.2.2.2.2.2.1,bk109.2.2.2.2.2.1⟩⟩,⟨⟨bk45.1.1.1.1.1,(R (zp true [7,38,61] [] 0 0 (by decide)) u72 72),bk45.1.1.1.1.1,bk45.1.1.1.1.1⟩,⟨Z1742,(zp true [41,55,59] [] 0 0 (by decide)),Z1742,Z1742⟩,⟨bk113.2.1.1.1.2.1,(zp false [5,18,51] [] 0 0 (by decide)),bk113.2.1.1.1.2.1,bk113.2.1.1.1.2.1⟩,⟨Z3301,(zp false [24,51,63] [] 0 0 (by decide)),Z3301,Z3301⟩⟩,⟨⟨(R u84 Z1031 84),(R (R (zp true [13,22,62] [] 0 0 (by decide)) u78 78) u87 87),(R u84 Z1031 84),(R u84 Z1031 84)⟩,⟨Z1984,(zp false [6,63] [46] 0 1 (by decide)),Z1984,Z1984⟩,⟨Z2797,(zp false [6,18,53] [] 0 0 (by decide)),Z2797,Z2797⟩,⟨Z3575,(zp false [33,53,57] [] 0 0 (by decide)),Z3575,Z3575⟩⟩⟩,⟨⟨⟨(R u84 Z177 84),(zb 61 5 (by decide)),(R u84 Z177 84),(R u84 Z177 84)⟩,⟨(R (R Z1356 u92 92) u94 94),(R (zp true [22,31,38] [] 0 0 (by decide)) u87 87),(R (R Z1356 u92 92) u94 94),(R (R Z1356 u92 92) u94 94)⟩,⟨bk107.1.2.2.1.2.2,(zp false [39,63] [46] 0 1 (by decide)),bk107.1.2.2.1.2.2,bk107.1.2.2.1.2.2⟩,⟨Z2990,(R (zp false [17,27,54] [] 0 0 (by decide)) u92 92),Z2990,Z2990⟩⟩,⟨⟨Z469,(R (R (zp true [7,13,14] [] 0 0 (by decide)) u72 72) u78 78),Z469,Z469⟩,⟨Z1542,(R (zp true [28,35,59] [] 0 0 (by decide)) u93 93),Z1542,Z1542⟩,⟨bk113.1.1.1.2.1,(R (zp false [3,29,51] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.1,bk113.1.1.1.2.1⟩,⟨Z3195,(R (zp false [20,27,53] [] 0 0 (by decide)) u92 92),Z3195,Z3195⟩⟩,⟨⟨Z767,(R (zp true [11,13,62] [] 0 0 (by decide)) u78 78),Z767,Z767⟩,⟨bk107.1.1.2.1.2.2,(zp false [3,20] [46] 0 1 (by decide)),bk107.1.1.2.1.2.2,bk107.1.1.2.1.2.2⟩,⟨Z2666,(zp false [5,24,30] [] 0 0 (by decide)),Z2666,Z2666⟩,⟨Z3328,(R (zp false [27,30,57] [] 0 0 (by decide)) u92 92),Z3328,Z3328⟩⟩,⟨⟨(R u22 Z1105 22),(R (R (zp true [13,28,62] [] 0 0 (by decide)) u78 78) u93 93),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z2020,(zp false [17,54] [46] 0 1 (by decide)),Z2020,Z2020⟩,⟨(R Z2837 u87 87),(R (zp false [6,29,33] [] 0 0 (by decide)) u94 94),(R Z2837 u87 87),(R Z2837 u87 87)⟩,(zb 31 0 (by decide))⟩⟩⟩⟩,⟨⟨⟨⟨⟨bk1.1.1.2.1.2.2,(zb 33 2 (by decide)),bk1.1.1.2.1.2.2,bk1.1.1.2.1.2.2⟩,⟨(R (R u22 Z1116 22) u24 24),(R (R (R (zp true [13,35,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),(R (R u22 Z1116 22) u24 24),(R (R u22 Z1116 22) u24 24)⟩,⟨Z2029,(R (zp false [18,27] [40] 1 0 (by decide)) u92 92),Z2029,Z2029⟩,⟨Z2842,(R (zp false [6,29,57] [] 0 0 (by decide)) u94 94),Z2842,Z2842⟩⟩,⟨⟨(R Z189 u72 72),(zb 62 3 (by decide)),(R Z189 u72 72),(R Z189 u72 72)⟩,⟨Z1365,(R (R (R (zp true [22,35,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1365,Z1365⟩,⟨bk107.1.2.1.2.2.2,(zp false [53,54] [40] 1 0 (by decide)),bk107.1.2.1.2.2.2,bk107.1.2.1.2.2.2⟩,⟨Z2995,(R (zp false [17,29,39] [] 0 0 (by decide)) u94 94),Z2995,Z2995⟩⟩,⟨⟨Z480,(R (R (zp true [7,13,38] [] 0 0 (by decide)) u72 72) u78 78),Z480,Z480⟩,⟨Z1576,(R (R (R (zp true [28,47,59] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1576,Z1576⟩,⟨bk113.1.1.2.1.2.2,(zp false [3,30,39] [] 0 0 (by decide)),bk113.1.1.2.1.2.2,bk113.1.1.2.1.2.2⟩,⟨(R Z3206 u94 94),(R (zp false [20,29,33] [] 0 0 (by decide)) u94 94),(R Z3206 u94 94),(R Z3206 u94 94)⟩⟩,⟨⟨Z776,(zp true [11,14,62] [] 0 0 (by decide)),Z776,Z776⟩,⟨Z1833,(zp false [3,30] [40] 1 0 (by decide)),Z1833,Z1833⟩,⟨Z2671,(R (zp false [5,27,39] [] 0 0 (by decide)) u92 92),Z2671,Z2671⟩,⟨Z3355,(R (zp false [27,51,53] [] 0 0 (by decide)) u92 92),Z3355,Z3355⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),(zb 41 2 (by decide)),(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1254,(R (zp true [14,22,31] [] 0 0 (by decide)) u87 87),Z1254,Z1254⟩,⟨Z2059,(zp false [20,30] [46] 0 1 (by decide)),Z2059,Z2059⟩,⟨Z2869,(R (zp false [9,20,29] [] 0 0 (by decide)) u94 94),Z2869,Z2869⟩⟩,⟨⟨(R u22 Z261 22),(R (R (R (zp true [13,47] [32] 0 1 (by decide)) u48 48) u78 78) u112 112),(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1416,(zp true [25,26,59] [] 0 0 (by decide)),Z1416,Z1416⟩,⟨(R Z2294 u112 112),(zp false [3,5,33] [] 0 0 (by decide)),(R Z2294 u112 112),(R Z2294 u112 112)⟩,⟨Z3052,(R (zp false [18,20,27] [] 0 0 (by decide)) u92 92),Z3052,Z3052⟩⟩,⟨⟨(R Z511 u78 78),(R (R (zp true [7,22,55] [] 0 0 (by decide)) u72 72) u87 87),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨Z1592,(zp true [31,55,62] [] 0 0 (by decide)),Z1592,Z1592⟩,⟨bk49.1.2.2.2.1,(R (zp false [5,6,27] [] 0 0 (by decide)) u92 92),bk49.1.2.2.2.1,bk49.1.2.2.2.1⟩,⟨Z3250,(zp false [20,39,53] [] 0 0 (by decide)),Z3250,Z3250⟩⟩,⟨⟨(R u113 bk65.1.2.2.2.1.2 113),(zp true [11,31,59] [] 0 0 (by decide)),(R u113 bk65.1.2.2.2.1.2 113),(R u113 bk65.1.2.2.2.1.2 113)⟩,⟨Z1882,(zp false [5,24] [40] 1 0 (by decide)),Z1882,Z1882⟩,⟨bk113.2.1.2.2.2.1,(zp false [5,30,51] [] 0 0 (by decide)),bk113.2.1.2.2.2.1,bk113.2.1.2.2.2.1⟩,⟨Z3462,(R (zp false [29,33,57] [] 0 0 (by decide)) u94 94),Z3462,Z3462⟩⟩⟩,⟨⟨⟨bk65.1.2.2.1.2.1,(zb 51 5 (by decide)),bk65.1.2.2.1.2.1,bk65.1.2.2.1.2.1⟩,⟨Z1309,(R (zp true [14,28,62] [] 0 0 (by decide)) u93 93),Z1309,Z1309⟩,⟨(R u109 bk107.1.2.1.1.2.2 109),(R (R (zp false [27,29] [46] 0 1 (by decide)) u92 92) u94 94),(R u109 bk107.1.2.1.1.2.2 109),(R u109 bk107.1.2.1.1.2.2 109)⟩,⟨bk49.2.2.2.1.1,(R (zp false [9,29,54] [] 0 0 (by decide)) u94 94),bk49.2.2.2.1.1,bk49.2.2.2.1.1⟩⟩,⟨⟨Z321,(R (R (R (zp true [28,47] [16] 1 0 (by decide)) u48 48) u93 93) u112 112),Z321,Z321⟩,⟨Z1471,(zp true [25,55,61] [] 0 0 (by decide)),Z1471,Z1471⟩,⟨bk109.1.2.2.1.1,(R (zp false [3,17,27] [] 0 0 (by decide)) u92 92),bk109.1.2.2.1.1,bk109.1.2.2.1.1⟩,⟨(R Z3102 u92 92),(R (zp false [18,29,51] [] 0 0 (by decide)) u94 94),(R Z3102 u92 92),(R Z3102 u92 92)⟩⟩,⟨⟨(R u16 Z576 16),(R (zp true [7,35,38] [] 0 0 (by decide)) u72 72),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u16 Z1637 16),(R (R (zp true [37,47,61] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z1637 16),(R u16 Z1637 16)⟩,⟨Z2575,(zp false [5,17,39] [] 0 0 (by decide)),Z2575,Z2575⟩,⟨Z3277,(R (zp false [24,27,57] [] 0 0 (by decide)) u92 92),Z3277,Z3277⟩⟩,⟨⟨(R u84 Z970 84),(R (zp true [13,14,31] [] 0 0 (by decide)) u78 78),(R u84 Z970 84),(R u84 Z970 84)⟩,⟨Z1962,(zp false [6,20] [40] 1 0 (by decide)),Z1962,Z1962⟩,⟨Z2781,(zp false [5,53,54] [] 0 0 (by decide)),Z2781,Z2781⟩,⟨Z3519,(zp false [30,33,39] [] 0 0 (by decide)),Z3519,Z3519⟩⟩⟩,⟨⟨⟨bk65.2.1.1.1.2.2,(zb 59 0 (by decide)),bk65.2.1.1.1.2.2,bk65.2.1.1.1.2.2⟩,⟨Z1325,(R (R (R (zp true [22,25,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1325,Z1325⟩,⟨bk43.1.2.2.2.1.1,(R (zp false [29,57] [40] 1 0 (by decide)) u94 94),bk43.1.2.2.2.1.1,bk43.1.2.2.2.1.1⟩,⟨Z2976,(zp false [17,20,63] [] 0 0 (by decide)),Z2976,Z2976⟩⟩,⟨⟨(R u16 Z364 16),(R (R (zp true [47,61] [32] 0 1 (by decide)) u48 48) u112 112),(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1529,(R (R (zp true [26,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1529,Z1529⟩,⟨(R u45 bk43.2.2.1.2.1.1 45),(zp false [3,20,57] [] 0 0 (by decide)),(R u45 bk43.2.2.1.2.1.1 45),(R u45 bk43.2.2.1.2.1.1 45)⟩,⟨Z3173,(zp false [18,54,63] [] 0 0 (by decide)),Z3173,Z3173⟩⟩,⟨⟨(R (R Z665 u78 78) u93 93),(R (R (R (zp true [7,47,62] [] 0 0 (by decide)) u48 48) u72 72) u112 112),(R (R Z665 u78 78) u93 93),(R (R Z665 u78 78) u93 93)⟩,⟨Z1770,(R (R (zp true [47,59,61] [] 0 0 (by decide)) u48 48) u112 112),Z1770,Z1770⟩,⟨(R Z2651 u20 20),(zp false [5,20,24] [] 0 0 (by decide)),(R Z2651 u20 20),(R Z2651 u20 20)⟩,⟨(R Z3313 u112 112),(R (R (zp false [27,29,33] [] 0 0 (by decide)) u92 92) u94 94),(R Z3313 u112 112),(R Z3313 u112 112)⟩⟩,⟨⟨Z1068,(R (zp true [13,26,31] [] 0 0 (by decide)) u78 78),Z1068,Z1068⟩,⟨Z1989,(zp false [9,57] [40] 1 0 (by decide)),Z1989,Z1989⟩,⟨Z2813,(zp false [6,20,53] [] 0 0 (by decide)),Z2813,Z2813⟩,⟨Z3586,(zp false [39,54,63] [] 0 0 (by decide)),Z3586,Z3586⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.1.2.2.1,(zb 35 1 (by decide)),bk65.1.1.1.2.2.1,bk65.1.1.1.2.2.1⟩,⟨Z1161,(R (R (R (zp true [13,38,47] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1161,Z1161⟩,⟨Z2041,(zp false [18,51] [40] 1 0 (by decide)),Z2041,Z2041⟩,⟨Z2848,(zp false [6,39,51] [] 0 0 (by decide)),Z2848,Z2848⟩⟩,⟨⟨bk1.2.2.1.2.2.2,(R (R (zp true [7,13] [32] 0 1 (by decide)) u72 72) u78 78),bk1.2.2.1.2.2.2,bk1.2.2.1.2.2.2⟩,⟨Z1381,(R (zp true [22,38,61] [] 0 0 (by decide)) u87 87),Z1381,Z1381⟩,⟨Z2242,(zp false [53,63] [46] 0 1 (by decide)),Z2242,Z2242⟩,⟨bk43.2.2.2.2.1.2,(R (zp false [17,29,57] [] 0 0 (by decide)) u94 94),bk43.2.2.2.2.1.2,bk43.2.2.2.2.1.2⟩⟩,⟨⟨Z488,(R (R (zp true [7,13,61] [] 0 0 (by decide)) u72 72) u78 78),Z488,Z488⟩,⟨Z1580,(R (R (zp true [31,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1580,Z1580⟩,⟨bk113.1.2.1.1.1,(zp false [3,39,51] [] 0 0 (by decide)),bk113.1.2.1.1.1,bk113.1.2.1.1.1⟩,⟨(R Z3210 u94 94),(R (zp false [20,29,54] [] 0 0 (by decide)) u94 94),(R Z3210 u94 94),(R Z3210 u94 94)⟩⟩,⟨⟨(R u16 Z782 16),(zp true [11,25,59] [] 0 0 (by decide)),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1850,(zp false [3,39] [40] 0 0 (by decide)),Z1850,Z1850⟩,⟨Z2675,(R (zp false [5,27,57] [] 0 0 (by decide)) u92 92),Z2675,Z2675⟩,⟨Z3375,(R (zp false [27,57,63] [] 0 0 (by decide)) u92 92),Z3375,Z3375⟩⟩⟩,⟨⟨⟨bk1.1.2.1.1.2.2,(zb 44 0 (by decide)),bk1.1.2.1.1.2.2,bk1.1.2.1.1.2.2⟩,⟨Z1275,(R (zp true [14,22,61] [] 0 0 (by decide)) u87 87),Z1275,Z1275⟩,⟨Z2068,(zp false [20,51] [40] 1 0 (by decide)),Z2068,Z2068⟩,⟨(R u88 Z2876 88),(zp false [9,24,39] [] 0 0 (by decide)),(R u88 Z2876 88),(R u88 Z2876 88)⟩⟩,⟨⟨Z269,(R (R (zp true [22,28] [16] 1 0 (by decide)) u87 87) u93 93),Z269,Z269⟩,⟨Z1423,(R (R (zp true [25,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1423,Z1423⟩,⟨bk45.1.2.1.2.1,(zp false [3,5,54] [] 0 0 (by decide)),bk45.1.2.1.2.1,bk45.1.2.1.2.1⟩,⟨Z3070,(zp false [18,20,51] [] 0 0 (by decide)),Z3070,Z3070⟩⟩,⟨⟨bk43.1.1.1.2.2.1,(R (R (R (zp true [7,25,47] [] 0 0 (by decide)) u48 48) u72 72) u112 112),bk43.1.1.1.2.2.1,bk43.1.1.1.2.2.1⟩,⟨Z1605,(R (R (zp true [35,37,47] [] 0 0 (by decide)) u48 48) u112 112),Z1605,Z1605⟩,⟨bk49.1.2.2.2.2.1,(zp false [5,6,54] [] 0 0 (by decide)),bk49.1.2.2.2.2.1,bk49.1.2.2.2.2.1⟩,⟨Z3260,(zp false [20,51,57] [] 0 0 (by decide)),Z3260,Z3260⟩⟩,⟨⟨Z883,(zp true [11,37,55] [] 0 0 (by decide)),Z883,Z883⟩,⟨Z1887,(R (zp false [5,29] [46] 0 1 (by decide)) u94 94),Z1887,Z1887⟩,⟨Z2748,(zp false [5,33,39] [] 0 0 (by decide)),Z2748,Z2748⟩,⟨Z3488,(R (zp false [29,39,54] [] 0 0 (by decide)) u94 94),Z3488,Z3488⟩⟩⟩,⟨⟨⟨bk65.1.2.2.2.1.1,(zb 54 2 (by decide)),bk65.1.2.2.2.1.1,bk65.1.2.2.2.1.1⟩,⟨Z1313,(R (R (zp true [14,35,47] [] 0 0 (by decide)) u48 48) u112 112),Z1313,Z1313⟩,⟨Z2175,(R (zp false [27,51] [40] 1 0 (by decide)) u92 92),Z2175,Z2175⟩,⟨bk113.2.2.2.2.2.2,(zp false [9,53,63] [] 0 0 (by decide)),bk113.2.2.2.2.2.2,bk113.2.2.2.2.2.2⟩⟩,⟨⟨(R (R Z347 u72 72) u87 87),(R (R (zp true [31,47] [16] 1 0 (by decide)) u48 48) u112 112),(R (R Z347 u72 72) u87 87),(R (R Z347 u72 72) u87 87)⟩,⟨Z1489,(R (R (zp true [26,31,47] [] 0 0 (by decide)) u48 48) u112 112),Z1489,Z1489⟩,⟨bk109.2.1.2.1.1,(zp false [3,18,20] [] 0 0 (by decide)),bk109.2.1.2.1.1,bk109.2.1.2.1.1⟩,⟨bk45.2.2.2.2.1.1,(R (zp false [18,29,63] [] 0 0 (by decide)) u94 94),bk45.2.2.2.2.1.1,bk45.2.2.2.2.1.1⟩⟩,⟨⟨(R (R Z612 u80 80) u92 92),(R (zp true [7,37,38] [] 0 0 (by decide)) u72 72),(R (R Z612 u80 80) u92 92),(R (R Z612 u80 80) u92 92)⟩,⟨(R u88 Z1660 88),(R (R (zp true [38,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R u88 Z1660 88),(R u88 Z1660 88)⟩,⟨bk113.2.1.2.1.2.2,(zp false [5,17,63] [] 0 0 (by decide)),bk113.2.1.2.1.2.2,bk113.2.1.2.1.2.2⟩,⟨(R Z3290 u48 48),(R (zp false [24,29,53] [] 0 0 (by decide)) u94 94),(R Z3290 u48 48),(R Z3290 u48 48)⟩⟩,⟨⟨(R u88 (R u84 Z1016 84) 88),(R (R (zp true [13,22,26] [] 0 0 (by decide)) u78 78) u87 87),(R u88 (R u84 Z1016 84) 88),(R u88 (R u84 Z1016 84) 88)⟩,⟨Z1975,(R (zp false [6,29] [46] 0 1 (by decide)) u94 94),Z1975,Z1975⟩,⟨(R Z2785 u86 86),(zp false [6,17,20] [] 0 0 (by decide)),(R Z2785 u86 86),(R Z2785 u86 86)⟩,⟨Z3555,(zp false [30,39,57] [] 0 0 (by decide)),Z3555,Z3555⟩⟩⟩,⟨⟨⟨(R Z162 u20 20),(m.conC 0 (by decide)),(R Z162 u20 20),(R Z162 u20 20)⟩,⟨Z1332,(R (zp true [22,26,62] [] 0 0 (by decide)) u87 87),Z1332,Z1332⟩,⟨(R u43 Z2225 43),(zp false [30,51] [40] 1 0 (by decide)),(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨Z2983,(zp false [17,24,54] [] 0 0 (by decide)),Z2983,Z2983⟩⟩,⟨⟨Z406,(R (R (zp true [7,11,13] [] 0 0 (by decide)) u72 72) u78 78),Z406,Z406⟩,⟨(R u22 Z1533 22),(R (zp true [28,31,38] [] 0 0 (by decide)) u93 93),(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u109 bk107.2.2.1.1.2.1 109),(R (R (zp false [3,27,29] [] 0 0 (by decide)) u92 92) u94 94),(R u109 bk107.2.2.1.1.2.1 109),(R u109 bk107.2.2.1.1.2.1 109)⟩,⟨Z3181,(zp false [20,24,53] [] 0 0 (by decide)),Z3181,Z3181⟩⟩,⟨⟨Z688,(R (zp true [11,13,25] [] 0 0 (by decide)) u78 78),Z688,Z688⟩,⟨Z1778,(zp true [55,59,62] [] 0 0 (by decide)),Z1778,Z1778⟩,⟨Z2659,(zp false [5,20,33] [] 0 0 (by decide)),Z2659,Z2659⟩,⟨Z3317,(R (R (zp false [27,29,54] [] 0 0 (by decide)) u92 92) u94 94),Z3317,Z3317⟩⟩,⟨⟨(R (R Z1093 u86 86) u93 93),(R (zp true [13,26,59] [] 0 0 (by decide)) u78 78),(R (R Z1093 u86 86) u93 93),(R (R Z1093 u86 86) u93 93)⟩,⟨Z1993,(zp false [17,24] [40] 1 0 (by decide)),Z1993,Z1993⟩,⟨Z2819,(zp false [6,24,39] [] 0 0 (by decide)),Z2819,Z2819⟩,⟨Z3593,(zp false [53,57,63] [] 0 0 (by decide)),Z3593,Z3593⟩⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.1.2.2,(zb 37 3 (by decide)),bk65.1.1.2.1.2.2,bk65.1.1.2.1.2.2⟩,⟨Z1165,(R (R (R (zp true [13,47,55] [] 0 0 (by decide)) u48 48) u78 78) u112 112),Z1165,Z1165⟩,⟨Z2047,(zp false [18,54] [46] 0 1 (by decide)),Z2047,Z2047⟩,⟨Z2857,(zp false [9,17,24] [] 0 0 (by decide)),Z2857,Z2857⟩⟩,⟨⟨bk65.2.2.1.2.1.1,(R (R (R (zp true [7,47] [32] 0 1 (by decide)) u48 48) u72 72) u112 112),bk65.2.2.1.2.1.1,bk65.2.2.1.2.1.1⟩,⟨Z1397,(R (R (R (zp true [22,47,59] [] 0 0 (by decide)) u48 48) u87 87) u112 112),Z1397,Z1397⟩,⟨bk43.2.1.1.2.2.2,(zp false [3,5,6] [] 0 0 (by decide)),bk43.2.1.1.2.2.2,bk43.2.1.1.2.2.2⟩,⟨bk107.2.2.2.2.1.2,(zp false [17,30,57] [] 0 0 (by decide)),bk107.2.2.2.2.1.2,bk107.2.2.2.2.1.2⟩⟩,⟨⟨Z500,(R (R (R (zp true [7,14,47] [] 0 0 (by decide)) u48 48) u72 72) u112 112),Z500,Z500⟩,⟨Z1584,(zp true [31,38,62] [] 0 0 (by decide)),Z1584,Z1584⟩,⟨bk113.1.2.1.1.2.1,(zp false [3,39,63] [] 0 0 (by decide)),bk113.1.2.1.1.2.1,bk113.1.2.1.1.2.1⟩,⟨Z3234,(zp false [20,30,39] [] 0 0 (by decide)),Z3234,Z3234⟩⟩,⟨⟨(R u16 Z789 16),(R (R (zp true [11,26,47] [] 0 0 (by decide)) u48 48) u112 112),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1862,(zp false [3,51] [40] 1 0 (by decide)),Z1862,Z1862⟩,⟨bk113.2.2.1.2.1,(R (zp false [5,29,39] [] 0 0 (by decide)) u94 94),bk113.2.2.1.2.1,bk113.2.2.1.2.1⟩,⟨Z3413,(R (zp false [29,30,53] [] 0 0 (by decide)) u94 94),Z3413,Z3413⟩⟩⟩,⟨⟨⟨bk1.1.2.2.1.1,(zb 48 0 (by decide)),bk1.1.2.2.1.1,bk1.1.2.2.1.1⟩,⟨Z1284,(R (R (zp true [14,26,47] [] 0 0 (by decide)) u48 48) u112 112),Z1284,Z1284⟩,⟨Z2087,(zp false [20,54] [40] 1 0 (by decide)),Z2087,Z2087⟩,⟨(R u88 Z2882 88),(R (zp false [9,27,39] [] 0 0 (by decide)) u92 92),(R u88 Z2882 88),(R u88 Z2882 88)⟩⟩,⟨⟨(R (R (R Z297 u72 72) u78 78) u86 86),(R (zp true [22,55] [16] 1 0 (by decide)) u87 87),(R (R (R Z297 u72 72) u78 78) u86 86),(R (R (R Z297 u72 72) u78 78) u86 86)⟩,⟨Z1432,(zp true [25,35,59] [] 0 0 (by decide)),Z1432,Z1432⟩,⟨bk109.1.2.2.2.2.1,(R (zp false [3,6,29] [] 0 0 (by decide)) u94 94),bk109.1.2.2.2.2.1,bk109.1.2.2.2.2.1⟩,⟨Z3079,(zp false [18,20,63] [] 0 0 (by decide)),Z3079,Z3079⟩⟩,⟨⟨bk107.1.1.1.1.2.2,(R (R (R (R (zp true [7,28,47] [] 0 0 (by decide)) u48 48) u72 72) u93 93) u112 112),bk107.1.1.1.1.2.2,bk107.1.1.1.1.2.2⟩,⟨(R (R Z1620 u87 87) u93 93),(R (R (zp true [35,47,55] [] 0 0 (by decide)) u48 48) u112 112),(R (R Z1620 u87 87) u93 93),(R (R Z1620 u87 87) u93 93)⟩,⟨bk113.1.2.1.2.2.2,(zp false [5,9,51] [] 0 0 (by decide)),bk113.1.2.1.2.2.2,bk113.1.2.1.2.2.2⟩,⟨Z3264,(zp false [20,53,63] [] 0 0 (by decide)),Z3264,Z3264⟩⟩,⟨⟨(R u84 Z925 84),(R (R (zp true [11,41,47] [] 0 0 (by decide)) u48 48) u112 112),(R u84 Z925 84),(R u84 Z925 84)⟩,⟨bk109.1.1.2.1.1,(zp false [5,51] [40] 1 0 (by decide)),bk109.1.1.2.1.1,bk109.1.1.2.1.1⟩,⟨Z2755,(zp false [5,33,63] [] 0 0 (by decide)),Z2755,Z2755⟩,⟨Z3496,(R (zp false [29,51,57] [] 0 0 (by decide)) u94 94),Z3496,Z3496⟩⟩⟩,⟨⟨⟨bk1.2.1.2.1.1,(zb 55 3 (by decide)),bk1.2.1.2.1.1,bk1.2.1.2.1.1⟩,⟨Z1317,(R (R (zp true [14,41,47] [] 0 0 (by decide)) u48 48) u112 112),Z1317,Z1317⟩,⟨Z2196,(R (zp false [29,30] [46] 0 1 (by decide)) u94 94),Z2196,Z2196⟩,⟨Z2958,(zp false [17,20,24] [] 0 0 (by decide)),Z2958,Z2958⟩⟩,⟨⟨(R (R Z351 u72 72) u87 87),(R (R (zp true [38,47] [32] 0 1 (by decide)) u48 48) u112 112),(R (R Z351 u72 72) u87 87),(R (R Z351 u72 72) u87 87)⟩,⟨(R u22 Z1521 22),(R (R (zp true [26,35,47] [] 0 0 (by decide)) u48 48) u112 112),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨bk45.2.1.2.1.2.2,(zp false [3,20,24] [] 0 0 (by decide)),bk45.2.1.2.1.2.2,bk45.2.1.2.1.2.2⟩,⟨bk109.2.2.2.1.2.1,(zp false [18,33,57] [] 0 0 (by decide)),bk109.2.2.2.1.2.1,bk109.2.2.2.1.2.1⟩⟩,⟨⟨(R (R Z616 u80 80) u92 92),(R (zp true [7,37,62] [] 0 0 (by decide)) u72 72),(R (R Z616 u80 80) u92 92),(R (R Z616 u80 80) u92 92)⟩,⟨(R u113 bk65.2.1.2.2.1.2 113),(R (R (zp true [41,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R u113 bk65.2.1.2.2.1.2 113),(R u113 bk65.2.1.2.2.1.2 113)⟩,⟨bk113.2.1.1.2.1,(zp false [5,18,30] [] 0 0 (by decide)),bk113.2.1.1.2.1,bk113.2.1.1.2.1⟩,⟨Z3295,(zp false [24,30,53] [] 0 0 (by decide)),Z3295,Z3295⟩⟩,⟨⟨(R u84 Z1025 84),(R (R (zp true [13,22,38] [] 0 0 (by decide)) u78 78) u87 87),(R u84 Z1025 84),(R u84 Z1025 84)⟩,⟨Z1981,(zp false [6,53] [40] 1 0 (by decide)),Z1981,Z1981⟩,⟨Z2791,(zp false [6,18,20] [] 0 0 (by decide)),Z2791,Z2791⟩,⟨Z3570,(zp false [30,54,57] [] 0 0 (by decide)),Z3570,Z3570⟩⟩⟩,⟨⟨⟨(R Z167 u20 20),(m.conC 7 (by decide)),(R Z167 u20 20),(R Z167 u20 20)⟩,⟨Z1353,(R (R (R (R (zp true [22,28,47] [] 0 0 (by decide)) u48 48) u87 87) u93 93) u112 112),Z1353,Z1353⟩,⟨bk107.2.1.1.1.1,(zp false [33,63] [40] 1 0 (by decide)),bk107.2.1.1.1.1,bk107.2.1.1.1.1⟩,⟨Z2987,(R (zp false [17,27,30] [] 0 0 (by decide)) u92 92),Z2987,Z2987⟩⟩,⟨⟨bk65.2.2.2.2.1.1,(R (zp true [7,11,38] [] 0 0 (by decide)) u72 72),bk65.2.2.2.2.1.1,bk65.2.2.2.2.1.1⟩,⟨(R u22 Z1537 22),(R (zp true [28,31,61] [] 0 0 (by decide)) u93 93),(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨bk49.1.1.2.2.2.2,(R (zp false [3,29,30] [] 0 0 (by decide)) u94 94),bk49.1.1.2.2.2.2,bk49.1.1.2.2.2.2⟩,⟨Z3185,(R (zp false [20,27,33] [] 0 0 (by decide)) u92 92),Z3185,Z3185⟩⟩,⟨⟨Z750,(R (zp true [11,13,37] [] 0 0 (by decide)) u78 78),Z750,Z750⟩,⟨Z1782,(zp false [3,18] [40] 1 0 (by decide)),Z1782,Z1782⟩,⟨(R u84 Z2663 84),(zp false [5,20,54] [] 0 0 (by decide)),(R u84 Z2663 84),(R u84 Z2663 84)⟩,⟨Z3322,(R (zp false [27,30,51] [] 0 0 (by decide)) u92 92),Z3322,Z3322⟩⟩,⟨⟨(R u22 Z1102 22),(R (R (R (R (zp true [13,28,47] [] 0 0 (by decide)) u48 48) u78 78) u93 93) u112 112),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z2006,(zp false [17,39] [40] 1 0 (by decide)),Z2006,Z2006⟩,⟨Z2834,(R (zp false [6,27,53] [] 0 0 (by decide)) u92 92),Z2834,Z2834⟩,(zb 29 1 (by decide))⟩⟩⟩,⟨⟨⟨⟨bk65.1.1.2.2.1.1,(zb 38 3 (by decide)),bk65.1.1.2.2.1.1,bk65.1.1.2.2.1.1⟩,⟨(R Z1172 u24 24),(R (zp true [13,55,62] [] 0 0 (by decide)) u78 78),(R Z1172 u24 24),(R Z1172 u24 24)⟩,⟨Z2052,(R (zp false [20,27] [46] 0 1 (by decide)) u92 92),Z2052,Z2052⟩,⟨(R Z2865 u24 24),(zp false [9,17,57] [] 0 0 (by decide)),(R Z2865 u24 24),(R Z2865 u24 24)⟩⟩,⟨⟨bk65.2.1.2.2.2.2,(R (R (zp true [11,47] [32] 0 1 (by decide)) u48 48) u112 112),bk65.2.1.2.2.2.2,bk65.2.1.2.2.2.2⟩,⟨(R Z1410 u92 92),(R (zp true [22,55,62] [] 0 0 (by decide)) u87 87),(R Z1410 u92 92),(R Z1410 u92 92)⟩,⟨bk107.2.1.2.1.1,(zp false [3,5,20] [] 0 0 (by decide)),bk107.2.1.2.1.1,bk107.2.1.2.1.1⟩,⟨bk107.2.2.1.2.2.2,(zp false [17,53,54] [] 0 0 (by decide)),bk107.2.2.1.2.2.2,bk107.2.2.1.2.2.2⟩⟩,⟨⟨(R Z507 u78 78),(R (R (zp true [7,22,31] [] 0 0 (by decide)) u72 72) u87 87),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1588,(R (R (zp true [31,47,55] [] 0 0 (by decide)) u48 48) u112 112),Z1588,Z1588⟩,⟨bk49.1.2.1.2.2.2,(zp false [3,53,63] [] 0 0 (by decide)),bk49.1.2.1.2.2.2,bk49.1.2.1.2.2.2⟩,⟨Z3238,(zp false [20,30,57] [] 0 0 (by decide)),Z3238,Z3238⟩⟩,⟨⟨(R u49 bk1.1.2.2.2.1.2 49),(R (zp true [11,28,59] [] 0 0 (by decide)) u93 93),(R u49 bk1.1.2.2.2.1.2 49),(R u49 bk1.1.2.2.2.1.2 49)⟩,⟨Z1875,(zp false [5,17] [40] 1 0 (by decide)),Z1875,Z1875⟩,⟨bk113.2.2.2.1.1,(R (zp false [5,29,57] [] 0 0 (by decide)) u94 94),bk113.2.2.2.1.1,bk113.2.2.2.1.1⟩,⟨Z3454,(R (zp false [29,33,39] [] 0 0 (by decide)) u94 94),Z3454,Z3454⟩⟩⟩,⟨⟨⟨bk65.1.2.1.2.1.2,(zb 51 1 (by decide)),bk65.1.2.1.2.1.2,bk65.1.2.1.2.1.2⟩,⟨(R Z1305 u93 93),(R (zp true [14,28,41] [] 0 0 (by decide)) u93 93),(R Z1305 u93 93),(R Z1305 u93 93)⟩,⟨(R (R Z2100 u72 72) u112 112),(zp false [20,63] [46] 0 1 (by decide)),(R (R Z2100 u72 72) u112 112),(R (R Z2100 u72 72) u112 112)⟩,⟨(R u88 Z2886 88),(R (zp false [9,29,30] [] 0 0 (by decide)) u94 94),(R u88 Z2886 88),(R u88 Z2886 88)⟩⟩,⟨⟨Z308,(R (zp true [26,28] [16] 1 0 (by decide)) u93 93),Z308,Z308⟩,⟨(R Z1438 u20 20),(R (R (zp true [25,47,59] [] 0 0 (by decide)) u48 48) u112 112),(R Z1438 u20 20),(R Z1438 u20 20)⟩,⟨bk109.2.1.1.2.1,(R (zp false [3,9,29] [] 0 0 (by decide)) u94 94),bk109.2.1.1.2.1,bk109.2.1.1.2.1⟩,⟨Z3095,(R (zp false [18,27,53] [] 0 0 (by decide)) u92 92),Z3095,Z3095⟩⟩,⟨⟨bk107.1.1.1.2.2.1,(R (R (R (zp true [7,31,47] [] 0 0 (by decide)) u48 48) u72 72) u112 112),bk107.1.1.1.2.2.1,bk107.1.1.1.2.2.1⟩,⟨Z1625,(R (R (zp true [37,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1625,Z1625⟩,⟨bk113.1.2.2.1.2.2,(zp false [5,17,20] [] 0 0 (by decide)),bk113.1.2.2.1.2.2,bk113.1.2.2.1.2.2⟩,⟨Z3269,(R (zp false [24,27,30] [] 0 0 (by decide)) u92 92),Z3269,Z3269⟩⟩,⟨⟨(R Z958 u20 20),(R (R (zp true [11,47,62] [] 0 0 (by decide)) u48 48) u112 112),(R Z958 u20 20),(R Z958 u20 20)⟩,⟨bk109.1.1.2.2.2.1,(zp false [5,63] [40] 1 0 (by decide)),bk109.1.1.2.2.2.1,bk109.1.1.2.2.2.1⟩,⟨Z2771,(zp false [5,39,63] [] 0 0 (by decide)),Z2771,Z2771⟩,⟨Z3503,(R (zp false [29,53,63] [] 0 0 (by decide)) u94 94),Z3503,Z3503⟩⟩⟩,⟨⟨⟨bk65.2.1.1.2.1.1,(zb 57 1 (by decide)),bk65.2.1.1.2.1.1,bk65.2.1.1.2.1.1⟩,⟨Z1321,(R (R (zp true [14,47,59] [] 0 0 (by decide)) u48 48) u112 112),Z1321,Z1321⟩,⟨Z2204,(R (zp false [29,51] [40] 1 0 (by decide)) u94 94),Z2204,Z2204⟩,⟨Z2968,(zp false [17,20,39] [] 0 0 (by decide)),Z2968,Z2968⟩⟩,⟨⟨Z357,(R (R (zp true [47,55] [32] 0 1 (by decide)) u48 48) u112 112),Z357,Z357⟩,⟨Z1525,(R (R (zp true [26,38,47] [] 0 0 (by decide)) u48 48) u112 112),Z1525,Z1525⟩,⟨bk109.2.1.2.2.1,(zp false [3,20,33] [] 0 0 (by decide)),bk109.2.1.2.2.1,bk109.2.1.2.2.1⟩,⟨(R Z3153 u93 93),(zp false [18,51,53] [] 0 0 (by decide)),(R Z3153 u93 93),(R Z3153 u93 93)⟩⟩,⟨⟨bk45.1.1.1.1.2.1,(R (R (R (zp true [7,41,47] [] 0 0 (by decide)) u48 48) u72 72) u112 112),bk45.1.1.1.1.2.1,bk45.1.1.1.1.2.1⟩,⟨Z1754,(zp true [41,55,61] [] 0 0 (by decide)),Z1754,Z1754⟩,⟨Z2626,(zp false [5,18,53] [] 0 0 (by decide)),Z2626,Z2626⟩,⟨Z3303,(zp false [24,53,57] [] 0 0 (by decide)),Z3303,Z3303⟩⟩,⟨⟨(R u88 (R u84 Z1034 84) 88),(R (R (zp true [13,25,28] [] 0 0 (by decide)) u78 78) u93 93),(R u88 (R u84 Z1034 84) 88),(R u88 (R u84 Z1034 84) 88)⟩,⟨Z1985,(zp false [9,20] [40] 1 0 (by decide)),Z1985,Z1985⟩,⟨Z2807,(zp false [6,18,54] [] 0 0 (by decide)),Z2807,Z2807⟩,⟨Z3579,(zp false [33,53,63] [] 0 0 (by decide)),Z3579,Z3579⟩⟩⟩,⟨⟨⟨(R u84 Z181 84),(zb 62 0 (by decide)),(R u84 Z181 84),(R u84 Z181 84)⟩,⟨(R (R Z1359 u92 92) u94 94),(R (R (R (zp true [22,31,47] [] 0 0 (by decide)) u48 48) u87 87) u112 112),(R (R Z1359 u92 92) u94 94),(R (R Z1359 u92 92) u94 94)⟩,⟨bk107.1.2.2.1.1,(zp false [51,53] [40] 1 0 (by decide)),bk107.1.2.2.1.1,bk107.1.2.2.1.1⟩,⟨Z2991,(R (zp false [17,27,57] [] 0 0 (by decide)) u92 92),Z2991,Z2991⟩⟩,⟨⟨Z471,(R (R (R (zp true [7,13,22] [] 0 0 (by decide)) u72 72) u78 78) u87 87),Z471,Z471⟩,⟨Z1572,(R (R (R (zp true [28,37,47] [] 0 0 (by decide)) u48 48) u93 93) u112 112),Z1572,Z1572⟩,⟨bk113.1.1.1.2.2.1,(R (zp false [3,29,53] [] 0 0 (by decide)) u94 94),bk113.1.1.1.2.2.1,bk113.1.1.1.2.2.1⟩,⟨Z3196,(R (zp false [20,27,54] [] 0 0 (by decide)) u92 92),Z3196,Z3196⟩⟩,⟨⟨(R Z772 u80 80),(zp true [11,14,35] [] 0 0 (by decide)),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨bk107.1.1.2.2.1.2,(R (zp false [3,27] [40] 1 0 (by decide)) u92 92),bk107.1.1.2.2.1.2,bk107.1.1.2.2.1.2⟩,⟨(R u84 Z2667 84),(zp false [5,24,63] [] 0 0 (by decide)),(R u84 Z2667 84),(R u84 Z2667 84)⟩,⟨Z3333,(R (zp false [27,33,39] [] 0 0 (by decide)) u92 92),Z3333,Z3333⟩⟩,⟨⟨(R u22 Z1112 22),(R (zp true [13,31,38] [] 0 0 (by decide)) u78 78),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z2021,(zp false [17,63] [40] 1 0 (by decide)),Z2021,Z2021⟩,⟨(R Z2838 u87 87),(R (zp false [6,29,39] [] 0 0 (by decide)) u94 94),(R Z2838 u87 87),(R Z2838 u87 87)⟩,(zb 31 1 (by decide))⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (splice4 (n:=217) (p:=part0) (a:=tab0) (depth:=6) (init4 good) check0) part1 check1)
