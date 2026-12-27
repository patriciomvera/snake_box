import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1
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
private def s35784 : Store4 := (node (node (node (node (node (node (lf 57349) (lf 3293453) (lf 57349) (lf 57349)) (node (lf 303139) (lf 123154966773776) (lf 303139) (lf 303139)) (node (lf 103916399665325) (lf 1004406080392364044) (lf 103916399665325) (lf 103916399665325)) (node (lf 140752589668572) (lf 1071933684510752780) (lf 140752589668572) (lf 140752589668572))) (node (node (lf 110510650499207) (lf 3473719) (lf 110510650499207) (lf 110510650499207)) (node (lf 26941055131661) (lf 12080021532) (lf 26941055131661) (lf 26941055131661)) (node (lf 57729259970569) (lf 1153044111294464038) (lf 57729259970569) (lf 57729259970569)) (node (lf 15638241481) (lf 6272640672762163413028) (lf 15638241481) (lf 15638241481))) (node (node (lf 113810124955783) (lf 3211631) (lf 113810124955783) (lf 113810124955783)) (node (lf 11216124826914795094032) (lf 954873077803057192) (lf 11216124826914795094032) (lf 11216124826914795094032)) (node (lf 44535523155985) (lf 1099005866588143720) (lf 44535523155985) (lf 44535523155985)) (node (lf 9224480056519836713138) (lf 7010609516003201613862) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 954862087049461892) (lf 1597480) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 11437512780695877238806) (lf 13422690376) (lf 11437512780695877238806) (lf 11437512780695877238806)) (node (lf 15101272277) (lf 8781496930589865377800) (lf 15101272277) (lf 15101272277)) (node (lf 14020102025499227619420) (lf 1044931877553176624) (lf 14020102025499227619420) (lf 14020102025499227619420)))) (node (node (node (lf 1335435) (lf 3522845) (lf 1335435) (lf 1335435)) (node (lf 125906229502117) (lf 86871619387416) (lf 125906229502117) (lf 125906229502117)) (node (lf 69823216672815) (lf 1098994317085540366) (lf 69823216672815) (lf 69823216672815)) (node (lf 1990887) (lf 8560081961807954444302) (lf 1990887) (lf 1990887))) (node (node (lf 2885804043) (lf 3178821) (lf 2885804043) (lf 2885804043)) (node (lf 12684992683) (lf 109958679560220) (lf 12684992683) (lf 12684992683)) (node (lf 8560262138234951729288) (lf 1004407182319927344) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 16980418765) (lf 7231916400593078714404) (lf 16980418765) (lf 16980418765))) (node (node (lf 5435957263) (lf 3187075) (lf 5435957263) (lf 5435957263)) (node (lf 102816485367955) (lf 927836088755142700) (lf 102816485367955) (lf 102816485367955)) (node (lf 696403) (lf 6936615357632695353352) (lf 696403) (lf 696403)) (node (lf 16443547861) (lf 9445777892120896274470) (lf 16443547861) (lf 16443547861))) (node (node (lf 1677893641) (lf 13423370312) (lf 1677893641) (lf 1677893641)) (node (lf 1482905) (lf 138552693194836) (lf 1482905) (lf 1482905)) (node (lf 104576584825608356753915930) (lf 9445804897225986129928) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (node (lf 2089087) (lf 1098976173398556722) (lf 2089087) (lf 2089087)))) (node (node (node (lf 10000343173) (lf 3375401) (lf 10000343173) (lf 10000343173)) (node (lf 1035927981061849222) (lf 138548666662936) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 950352990869733412) (lf 1614019) (lf 1614019)) (node (lf 6778560549) (lf 8560027921910960783380) (lf 6778560549) (lf 6778560549))) (node (node (lf 42333143965709) (lf 3440975) (lf 42333143965709) (lf 42333143965709)) (node (lf 26941189316623) (lf 98966650126366) (lf 26941189316623) (lf 26941189316623)) (node (lf 100344237589254090412032012) (lf 1044951123972915250) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 69826438094895) (lf 9445579732637779984420) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 79724123619464) (lf 878285499884830736) (lf 79724123619464) (lf 79724123619464)) (node (lf 64324987412517) (lf 100067638165556) (lf 64324987412517) (lf 64324987412517)) (node (lf 9003002017000365523092) (lf 6272640657369000624136) (lf 9003002017000365523092) (lf 9003002017000365523092)) (node (lf 16577781943) (lf 9002857878166480322602) (lf 16577781943) (lf 16577781943))) (node (node (lf 12550627475) (lf 954873085252239432) (lf 12550627475) (lf 12550627475)) (node (lf 138001528627387) (lf 9371900865823608832078) (lf 138001528627387) (lf 138001528627387)) (node (lf 6510321741) (lf 9445471633052583362572) (lf 6510321741) (lf 6510321741)) (node (lf 9408965512754617893054) (lf 9445777904215524180028) (lf 9408965512754617893054) (lf 9408965512754617893054)))) (node (node (node (lf 11208302727) (lf 3457327) (lf 11208302727) (lf 11208302727)) (node (lf 90067113590792198824411146) (lf 7516520476) (lf 90067113590792198824411146) (lf 90067113590792198824411146)) (node (lf 7822338331541218279556) (lf 1153011673150939172) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16577798375) (lf 6936777493816350752788) (lf 16577798375) (lf 16577798375))) (node (node (lf 774698310208405636) (lf 3473755) (lf 774698310208405636) (lf 774698310208405636)) (node (lf 91277957943850287122137102) (lf 113254932529192) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 100948774286038799349235726) (lf 1153044112770859068) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 70926084153425) (lf 7010528451209908797478) (lf 70926084153425) (lf 70926084153425))) (node (node (lf 46732801155093) (lf 286748) (lf 46732801155093) (lf 46732801155093)) (node (lf 134702322573461) (lf 123157516910646) (lf 134702322573461) (lf 134702322573461)) (node (lf 2023635) (lf 9445498652451324379144) (lf 2023635) (lf 2023635)) (node (lf 8523849851) (lf 7231970450385677025328) (lf 8523849851) (lf 8523849851))) (node (node (lf 105014031999119) (lf 711647908646338576) (lf 105014031999119) (lf 105014031999119)) (node (lf 9224227823600260169882) (lf 1044951121154342920) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 794719) (lf 8560081960708442816524) (lf 794719) (lf 794719)) (node (lf 3252619) (lf 1071984262045827152) (lf 3252619) (lf 3252619))))) (node (node (node (node (lf 155659) (lf 3293455) (lf 155659) (lf 155659)) (node (lf 1351843) (lf 7527172381168909221904) (lf 1351843) (lf 1351843)) (node (lf 103916332548268) (lf 1071972719187050508) (lf 103916332548268) (lf 103916332548268)) (node (lf 942181) (lf 9445804899425009385484) (lf 942181) (lf 942181))) (node (node (lf 110511187370117) (lf 3391803) (lf 110511187370117) (lf 110511187370117)) (node (lf 33538393350181) (lf 12482723868) (lf 33538393350181) (lf 33538393350181)) (node (lf 99135754527527676485877768) (lf 950362886877184042) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 1958123) (lf 7010510435711887654948) (lf 1958123) (lf 1958123))) (node (node (lf 927828394321764490) (lf 3375473) (lf 927828394321764490) (lf 927828394321764490)) (node (lf 11879678096) (lf 6863008545114027376684) (lf 11879678096) (lf 11879678096)) (node (lf 62128917192783) (lf 1153052360651571310) (lf 62128917192783) (lf 62128917192783)) (node (lf 68727329169461) (lf 8781496947082539794470) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 3691241495) (lf 13087637548) (lf 3691241495) (lf 3691241495)) (node (lf 12282388631) (lf 116561923440716) (lf 12282388631) (lf 12282388631)) (node (lf 15101272265) (lf 8560145008904202862600) (lf 15101272265) (lf 15101272265)) (node (lf 14020102025498824769596) (lf 8781695110963702595632) (lf 14020102025498824769596) (lf 14020102025498824769596)))) (node (node (node (lf 7158066364012550996100) (lf 3473695) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 1026919682161262724) (lf 94568200896536) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 11732696719070832541742) (lf 950352989795991572) (lf 11732696719070832541742) (lf 11732696719070832541742)) (node (lf 1925315) (lf 6936777490517815869454) (lf 1925315) (lf 1925315))) (node (node (lf 13624254603) (lf 3293509) (lf 13624254603) (lf 13624254603)) (node (lf 11879686309) (lf 113257214492700) (lf 11879686309) (lf 11879686309)) (node (lf 5302231115) (lf 1044931877553201200) (lf 5302231115) (lf 5302231115)) (node (lf 138554170441932) (lf 9002803831672416895012) (lf 138554170441932) (lf 138554170441932))) (node (node (lf 44531361882121) (lf 3416479) (lf 44531361882121) (lf 44531361882121)) (node (lf 133602945163411) (lf 13422362670) (lf 133602945163411) (lf 133602945163411)) (node (lf 1728659) (lf 6936642379230459625480) (lf 1728659) (lf 1728659)) (node (lf 139104664330421) (lf 7231916403891613597738) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 10268893321) (lf 14228414548) (lf 10268893321) (lf 10268893321)) (node (lf 34638710399019) (lf 139653010145376) (lf 34638710399019) (lf 34638710399019)) (node (lf 2056413) (lf 9445372553860781031436) (lf 2056413) (lf 2056413)) (node (lf 115457138711701987074490430) (lf 7231979464182001549372) (lf 115457138711701987074490430) (lf 115457138711701987074490430)))) (node (node (node (lf 11074117765) (lf 3522857) (lf 11074117765) (lf 11074117765)) (node (lf 57727112241189) (lf 10603446300) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 950357388916310052) (lf 46734412161093) (lf 46734412161093)) (node (lf 15638241445) (lf 6567788569145960087572) (lf 15638241445) (lf 15638241445))) (node (node (lf 81000833945388945089052676) (lf 3342673) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 61026184060943) (lf 112160789856286) (lf 61026184060943) (lf 61026184060943)) (node (lf 12249052440094493409292) (lf 1153037515030003762) (lf 12249052440094493409292) (lf 12249052440094493409292)) (node (lf 140203773452495) (lf 1044925280483409956) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 96766755176584) (lf 878304191582781456) (lf 96766755176584) (lf 96766755176584)) (node (lf 64325524299797) (lf 113261777895476) (lf 64325524299797) (lf 64325524299797)) (node (lf 729111) (lf 7010510420318724866056) (lf 729111) (lf 729111)) (node (lf 2105591) (lf 8560172049193664806954) (lf 2105591) (lf 2105591))) (node (node (lf 15944730714125) (lf 1008922877850550356) (lf 15944730714125) (lf 15944730714125)) (node (lf 103916399583387) (lf 950337595827666952) (lf 103916399583387) (lf 103916399583387)) (node (lf 8389369941) (lf 747674509326467084) (lf 8389369941) (lf 8389369941)) (node (lf 70927023743073) (lf 8560172060188781084734) (lf 70927023743073) (lf 70927023743073)))) (node (node (node (lf 13355835527) (lf 3211569) (lf 13355835527) (lf 13355835527)) (node (lf 90068884532267569981440010) (lf 810742494416699420) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 1630279) (lf 950352991003951142) (lf 1630279) (lf 1630279)) (node (lf 16040911047) (lf 846758099175309332) (lf 16040911047) (lf 16040911047))) (node (node (lf 918828891447050372) (lf 3408225) (lf 918828891447050372) (lf 918828891447050372)) (node (lf 26941189365777) (lf 900818886352863272) (lf 26941189365777) (lf 26941189365777)) (node (lf 131405532717255) (lf 1098994320306765886) (lf 131405532717255) (lf 131405532717255)) (node (lf 13577380161132323209296) (lf 7010555472807673069606) (lf 13577380161132323209296) (lf 13577380161132323209296))) (node (node (lf 83418980840614172431630340) (lf 116559171977244) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 12148056213) (lf 109963645616186) (lf 12148056213) (lf 12148056213)) (node (lf 1826967) (lf 7231916385199915925512) (lf 1826967) (lf 1826967)) (node (lf 16980599027) (lf 9002857881465015205936) (lf 16980599027) (lf 16980599027))) (node (node (lf 999903581552427150) (lf 79172353720336) (lf 999903581552427150) (lf 999903581552427150)) (node (lf 68723570860085) (lf 1153037512211431432) (lf 68723570860085) (lf 68723570860085)) (node (lf 1843423) (lf 7010609501709550452748) (lf 1843423) (lf 1843423)) (node (lf 3318163) (lf 1153055653616320592) (lf 3318163) (lf 3318163))))) (node (node (node (node (lf 1204357) (lf 3293461) (lf 1204357) (lf 1204357)) (node (lf 1351717) (lf 83565970948120) (lf 1351717) (lf 1351717)) (node (lf 1564735) (lf 950350790370050062) (lf 1564735) (lf 1564735)) (node (lf 942187) (lf 6936723447322287325198) (lf 942187) (lf 942187))) (node (node (lf 900799099506311300) (lf 3178813) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 11068316686594672508940) (lf 13825064988) (lf 11068316686594672508940) (lf 11068316686594672508940)) (node (lf 128106595147913) (lf 116009885892650) (lf 128106595147913) (lf 128106595147913)) (node (lf 16846282987) (lf 9445480653445977653284) (lf 16846282987) (lf 16846282987))) (node (node (lf 9346855575561) (lf 3482023) (lf 9346855575561) (lf 9346855575561)) (node (lf 32439284441139) (lf 112161729380396) (lf 32439284441139) (lf 32439284441139)) (node (lf 62128917192781) (lf 5239505895649074839560) (lf 62128917192781) (lf 62128917192781)) (node (lf 13724936101521842143284) (lf 8560145025396877279270) (lf 13724936101521842143284) (lf 13724936101521842143284))) (node (node (lf 12282175639) (lf 13087146030) (lf 12282175639) (lf 12282175639)) (node (lf 12282290327) (lf 139651667968076) (lf 12282290327) (lf 12282290327)) (node (lf 14564270233) (lf 9002893888271801679880) (lf 14564270233) (lf 14564270233)) (node (lf 17249050869) (lf 9445831940813982957616) (lf 17249050869) (lf 17249050869)))) (node (node (node (lf 4630585349) (lf 3227941) (lf 4630585349) (lf 4630585349)) (node (lf 88858040197222780681601030) (lf 100065759117336) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 140200551833759) (lf 950363984912433172) (lf 140200551833759) (lf 140200551833759)) (node (lf 1597603) (lf 9445579720543152078862) (lf 1597603) (lf 1597603))) (node (node (lf 11476885643) (lf 3490121) (lf 11476885643) (lf 11476885643)) (node (lf 11611185293) (lf 139646433361948) (lf 11611185293) (lf 11611185293)) (node (lf 15772278987) (lf 1098994319367241776) (lf 15772278987) (lf 15772278987)) (node (lf 1135035764260307116) (lf 8560090981101837107236) (lf 1135035764260307116) (lf 1135035764260307116))) (node (node (lf 3288473609) (lf 3539325) (lf 3288473609) (lf 3288473609)) (node (lf 8929043885775664726162) (lf 15033172014) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 102762974726248130400632852) (lf 6493992579054663139336) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (node (lf 2023667) (lf 9445525692740786323498) (lf 2023667) (lf 2023667))) (node (node (lf 972861642219094152) (lf 15033172035) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 67624059232299) (lf 7600977402648716738632) (lf 67624059232299) (lf 67624059232299)) (node (lf 1728715) (lf 666609716033650700) (lf 1728715) (lf 1728715)) (node (lf 141304358953199) (lf 8560172059089269456956) (lf 141304358953199) (lf 141304358953199)))) (node (node (node (lf 13221798021) (lf 3260715) (lf 13221798021) (lf 13221798021)) (node (lf 26940786647049) (lf 100059182333980) (lf 26940786647049) (lf 26940786647049)) (node (lf 117111747322053) (lf 950363985986175012) (lf 117111747322053) (lf 117111747322053)) (node (lf 16443547845) (lf 9445480644649884631060) (lf 16443547845) (lf 16443547845))) (node (node (lf 81000834017453136398098436) (lf 3473749) (lf 81000834017453136398098436) (lf 81000834017453136398098436)) (node (lf 34637770743823) (lf 10604118046) (lf 34637770743823) (lf 34637770743823)) (node (lf 14832738501) (lf 116011093852220) (lf 14832738501) (lf 14832738501)) (node (lf 139654017663182) (lf 8781695104366632828964) (lf 139654017663182) (lf 139654017663182))) (node (node (lf 10403094675) (lf 89620398440472) (lf 10403094675) (lf 10403094675)) (node (lf 11363716799950764670996) (lf 138550545711156) (lf 11363716799950764670996) (lf 11363716799950764670996)) (node (lf 581655) (lf 9445480638052814864392) (lf 581655) (lf 581655)) (node (lf 2007273) (lf 9445777894319919530026) (lf 2007273) (lf 2007273))) (node (node (lf 4093878285) (lf 83572547584016) (lf 4093878285) (lf 4093878285)) (node (lf 138001528610987) (lf 950350789967396872) (lf 138001528610987) (lf 138001528610987)) (node (lf 8389369885) (lf 6936741460621285212172) (lf 8389369885) (lf 8389369885)) (node (lf 17249067233) (lf 9445804926912800079934) (lf 17249067233) (lf 17249067233)))) (node (node (node (lf 40134925950983) (lf 3195187) (lf 40134925950983) (lf 40134925950983)) (node (lf 837764100167843978) (lf 927836086473162780) (lf 837764100167843978) (lf 837764100167843978)) (node (lf 13490512007) (lf 1004406082137194534) (lf 13490512007) (lf 13490512007)) (node (lf 9076870068535266164902) (lf 9445588731040941719572) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 43433863667727) (lf 3539297) (lf 43433863667727) (lf 43433863667727)) (node (lf 62125695688721) (lf 13422362664) (lf 62125695688721) (lf 62125695688721)) (node (lf 1071978770998051014) (lf 1153044113307729988) (lf 1071978770998051014) (lf 1071978770998051014)) (node (lf 111225898279995991730552880) (lf 8781442903887011250214) (lf 111225898279995991730552880) (lf 111225898279995991730552880))) (node (node (lf 117110136283283) (lf 10939662364) (lf 117110136283283) (lf 117110136283283)) (node (lf 134702322458773) (lf 123157785346106) (lf 134702322458773) (lf 134702322458773)) (node (lf 9076798002143725928598) (lf 9002803816279254106120) (lf 9076798002143725928598) (lf 9076798002143725928598)) (node (lf 17114816747) (lf 8560145030894435418160) (lf 17114816747) (lf 17114816747))) (node (node (lf 6509813789) (lf 98965710602256) (lf 6509813789) (lf 6509813789)) (node (lf 33538661785629) (lf 1004392886252634124) (lf 33538661785629) (lf 33538661785629)) (node (lf 1843297) (lf 8781496932788888633356) (lf 1843297) (lf 1843297)) (lf 3211529)))) (node (node (node (node (lf 1204359) (lf 3391773) (lf 1204359) (lf 1204359)) (node (lf 88255274378863047984037892) (lf 927825091356753944) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (node (lf 34638576082975) (lf 1004406080526581774) (lf 34638576082975) (lf 34638576082975)) (node (lf 1990885) (lf 8781415869095107444750) (lf 1990885) (lf 1990885))) (node (node (lf 1138699) (lf 3162431) (lf 1138699) (lf 1138699)) (node (lf 11879686315) (lf 16912449564) (lf 11879686315) (lf 11879686315)) (node (lf 128107668906121) (lf 950357389721616432) (lf 128107668906121) (lf 128107668906121)) (node (lf 15772246187) (lf 8560054952304818077732) (lf 15772246187) (lf 15772246187))) (node (node (lf 1140973577) (lf 3277173) (lf 1140973577) (lf 1140973577)) (node (lf 92487031301390908245950482) (lf 11543642156) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 53331750363153) (lf 630578719991365640) (lf 53331750363153) (lf 53331750363153)) (node (lf 139104664576213) (lf 1098969576328790054) (lf 139104664576213) (lf 139104664576213))) (node (node (lf 12282224791) (lf 13087719478) (lf 12282224791) (lf 12282224791)) (node (lf 9076653868811560468630) (lf 138552290541646) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 680011) (lf 1152996279988125704) (lf 680011) (lf 680011)) (node (lf 16980549853) (lf 8781496953679609561138) (lf 16980549853) (lf 16980549853)))) (node (node (node (lf 2483200005) (lf 3162407) (lf 2483200005) (lf 2483200005)) (node (lf 88859811120685952352403462) (lf 113259898847256) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 139650796044446) (lf 1098994317488193556) (lf 139650796044446) (lf 139650796044446)) (node (lf 7047258181) (lf 6493992585651732906004) (lf 7047258181) (lf 7047258181))) (node (node (lf 24740957888523) (lf 3457357) (lf 24740957888523) (lf 24740957888523)) (node (lf 34637904994347) (lf 1008893184392364062) (lf 34637904994347) (lf 34637904994347)) (node (lf 42336231399437) (lf 846774592856358962) (lf 42336231399437) (lf 42336231399437)) (node (lf 69826572574823) (lf 846766895268331556) (lf 69826572574823) (lf 69826572574823))) (node (node (lf 97316511015053) (lf 3441023) (lf 97316511015053) (lf 97316511015053)) (node (lf 33538661834789) (lf 954876376337989678) (lf 33538661834789) (lf 33538661834789)) (node (lf 9003002018649834406084) (lf 738665111048454152) (lf 9003002018649834406084) (lf 9003002018649834406084)) (node (lf 17114783987) (lf 7231970447087142141994) (lf 17114783987) (lf 17114783987))) (node (node (lf 3959676955) (lf 16912769148) (lf 3959676955) (lf 3959676955)) (node (lf 94905178124558541550600218) (lf 927851481917931592) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1663131) (lf 6936714439023520940044) (lf 1663131) (lf 1663131)) (node (lf 140204310388927) (lf 1098981670956695612) (lf 140204310388927) (lf 140204310388927)))) (node (node (node (lf 2617319431) (lf 3457325) (lf 2617319431) (lf 2617319431)) (node (lf 10920940892388331929636) (lf 112155286634524) (lf 10920940892388331929636) (lf 10920940892388331929636)) (node (lf 117111478853765) (lf 1044957720103157796) (lf 117111478853765) (lf 117111478853765)) (node (lf 7449944167) (lf 792714903646765076) (lf 7449944167) (lf 7449944167))) (node (node (lf 95117487743109) (lf 3424599) (lf 95117487743109) (lf 95117487743109)) (node (lf 61027123585063) (lf 954857684640038952) (lf 61027123585063) (lf 61027123585063)) (node (lf 1695823) (lf 1071979319478042684) (lf 1695823) (lf 1695823)) (node (lf 62129856913457) (lf 9445831934216913190948) (lf 62129856913457) (lf 62129856913457))) (node (node (lf 7748434236364146507923) (lf 13087473688) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 16443154611) (lf 109963377180726) (lf 16443154611) (lf 16443154611)) (node (lf 1777863) (lf 7231889363602151653384) (lf 1777863) (lf 1777863)) (node (lf 2105561) (lf 801737496064311344) (lf 2105561) (lf 2105561))) (node (node (lf 4228112399) (lf 837748699420655632) (lf 4228112399) (lf 4228112399)) (node (lf 9224227824150620029098) (lf 950362884595482632) (lf 9224227824150620029098) (lf 9224227824150620029098)) (node (lf 14832804045) (lf 9445498654650347634700) (lf 14832804045) (lf 14832804045)) (node (lf 3187075) (lf 1153029265336959044) (lf 3187075) (lf 3187075)))) (node (node (node (lf 79790579942186610048679940) (lf 3506485) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 1053944578863022218) (lf 7516569628) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 1646665) (lf 1044951123167608870) (lf 1646665) (lf 1646665)) (node (lf 108807456308923179341512744) (lf 1153002877057892372) (lf 108807456308923179341512744) (lf 108807456308923179341512744))) (node (node (lf 87420906365063) (lf 3228009) (lf 87420906365063) (lf 87420906365063)) (node (lf 62125695639569) (lf 15033172008) (lf 62125695639569) (lf 62125695639569)) (node (lf 8781650092016033906830) (lf 130849266360400) (lf 8781650092016033906830) (lf 8781650092016033906830)) (node (lf 16577896691) (lf 7010564480006927826982) (lf 16577896691) (lf 16577896691))) (node (node (lf 810731505810817156) (lf 13087522846) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 34638307581975) (lf 112163608428616) (lf 34638307581975) (lf 34638307581975)) (node (lf 5973385241) (lf 9445534681248343408648) (lf 5973385241) (lf 5973385241)) (node (lf 2072701) (lf 8560172052492199690288) (lf 2072701) (lf 2072701))) (node (node (lf 1946361873) (lf 109960827043856) (lf 1946361873) (lf 1946361873)) (node (lf 11658617006051033448476) (lf 950356287794053132) (lf 11658617006051033448476) (lf 11658617006051033448476)) (node (lf 106390194929471084095537232) (lf 882782498147827724) (lf 106390194929471084095537232) (lf 106390194929471084095537232)) (lf 3178765))))) (node (node (node (node (node (lf 90117) (lf 3326221) (lf 90117) (lf 90117)) (node (lf 319523) (lf 9664593936) (lf 319523) (lf 319523)) (node (lf 139100906021045) (lf 950367282910494732) (lf 139100906021045) (lf 139100906021045)) (node (lf 140752589668568) (lf 1098955282677628940) (lf 140752589668568) (lf 140752589668568))) (node (node (lf 110511187370119) (lf 3506487) (lf 110511187370119) (lf 110511187370119)) (node (lf 33538124898341) (lf 837769590141796380) (lf 33538124898341) (lf 33538124898341)) (node (lf 57729796874249) (lf 950356289807319082) (lf 57729796874249) (lf 57729796874249)) (node (lf 128108541542600) (lf 6494001601647080685604) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 711647915559436422) (lf 3244399) (lf 711647915559436422) (lf 711647915559436422)) (node (lf 11216124826914660876304) (lf 810742494416715820) (lf 11216124826914660876304) (lf 11216124826914660876304)) (node (lf 53331750412361) (lf 1153049062116687976) (lf 53331750412361) (lf 53331750412361)) (node (lf 2007157) (lf 7231970444888118886438) (lf 2007157) (lf 2007157))) (node (node (lf 954862087250813060) (lf 123156241842216) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 11437512784544503480342) (lf 138551887888456) (lf 11437512784544503480342) (lf 11437512784544503480342)) (node (lf 14564368585) (lf 9445579717244617195528) (lf 14564368585) (lf 14564368585)) (node (lf 14020102025499227619388) (lf 1071953475720052784) (lf 14020102025499227619388) (lf 14020102025499227619388)))) (node (node (node (lf 1597579) (lf 3359007) (lf 1597579) (lf 1597579)) (node (lf 810742502000967812) (lf 10200875032) (lf 810742502000967812) (lf 810742502000967812)) (node (lf 69823216672799) (lf 1153037512614084622) (lf 69823216672799) (lf 69823216672799)) (node (lf 1892547) (lf 8781442890692871716878) (lf 1892547) (lf 1892547))) (node (node (lf 9597722763) (lf 3195205) (lf 9597722763) (lf 9597722763)) (node (lf 11611234445) (lf 927853678659469340) (lf 11611234445) (lf 11611234445)) (node (lf 1044953874296258696) (lf 950367285326413872) (lf 1044953874296258696) (lf 1044953874296258696)) (node (lf 16980418733) (lf 792723699739787300) (lf 16980418733) (lf 16980418733))) (node (node (lf 44533509398543) (lf 3219847) (lf 44533509398543) (lf 44533509398543)) (node (lf 133603213615283) (lf 12080021550) (lf 133603213615283) (lf 133603213615283)) (node (lf 1745107) (lf 639585919246123016) (lf 1745107) (lf 1745107)) (node (lf 16443547829) (lf 9445804913718660546598) (lf 16443547829) (lf 16443547829))) (node (node (lf 10330573011789929414664) (lf 13691805772) (lf 10330573011789929414664) (lf 10330573011789929414664)) (node (lf 12215287960) (lf 139652204838996) (lf 12215287960) (lf 12215287960)) (node (lf 1827037) (lf 6493893502061884063756) (lf 1827037) (lf 1827037)) (node (lf 115457138711704186634747998) (lf 1153019369732309042) (lf 115457138711704186634747998) (lf 115457138711704186634747998)))) (node (node (node (lf 11074084997) (lf 3424553) (lf 11074084997) (lf 11074084997)) (node (lf 1035927981061849222) (lf 139648178307096) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1630403) (lf 1004396186398179364) (lf 1630403) (lf 1630403)) (node (lf 1908965) (lf 9002749779680795328532) (lf 1908965) (lf 1908965))) (node (node (lf 24740957888517) (lf 3457359) (lf 24740957888517) (lf 24740957888517)) (node (lf 61026184060967) (lf 100066161770526) (lf 61026184060967) (lf 61026184060967)) (node (lf 12248998395249496195084) (lf 1071972721737187378) (lf 12248998395249496195084) (lf 12248998395249496195084)) (node (lf 110621361578709332567834670) (lf 8560145024297365651492) (lf 110621361578709332567834670) (lf 110621361578709332567834670))) (node (node (lf 792713258540826760) (lf 107212047613968) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 64324987412501) (lf 102266661453876) (lf 64324987412501) (lf 64324987412501)) (node (lf 729171) (lf 6494001586253917896712) (lf 729171) (lf 729171)) (node (lf 16577896681) (lf 9445579735936314867754) (lf 16577896681) (lf 16577896681))) (node (node (lf 12550627467) (lf 1135017070347386952) (lf 12550627467) (lf 12550627467)) (node (lf 103916399648939) (lf 1008919573745631310) (lf 103916399648939) (lf 103916399648939)) (node (lf 8389402717) (lf 6494001588452941152268) (lf 8389402717) (lf 8389402717)) (node (lf 2105473) (lf 9445804925813288452156) (lf 2105473) (lf 2105473)))) (node (node (node (lf 13355786375) (lf 3506479) (lf 13355786375) (lf 13355786375)) (node (lf 90068884532267570048622626) (lf 138546786926620) (lf 90068884532267570048622626) (lf 90068884532267570048622626)) (node (lf 8412634141899923931268) (lf 1153037514090479652) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15638257863) (lf 801722102901522452) (lf 15638257863) (lf 15638257863))) (node (node (lf 918813498284261508) (lf 3490139) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 91277957943849737030778894) (lf 7516569640) (lf 91277957943849737030778894) (lf 91277957943849737030778894)) (node (lf 100949364644900102929465358) (lf 104459175329854) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 70926084153393) (lf 8560054953404329705510) (lf 70926084153393) (lf 70926084153393))) (node (node (lf 46732801187861) (lf 1335324) (lf 46732801187861) (lf 46732801187861)) (node (lf 12685058213) (lf 12214730806) (lf 12685058213) (lf 12685058213)) (node (lf 1728663) (lf 6567833598545164107784) (lf 1728663) (lf 1728663)) (node (lf 8389615675) (lf 846773492338098224) (lf 8389615675) (lf 8389615675))) (node (node (lf 999886538786652302) (lf 86871082516496) (lf 999886538786652302) (lf 999886538786652302)) (node (lf 1548349) (lf 1044957718224109576) (lf 1548349) (lf 1548349)) (node (lf 778319) (lf 8781442889593360089100) (lf 778319) (lf 778319)) (node (lf 3260675) (lf 1099005860212703312) (lf 3260675) (lf 3260675))))) (node (node (node (node (lf 77978150488493595035746308) (lf 3178773) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 1368227) (lf 900799097828081680) (lf 1368227) (lf 1368227)) (node (lf 138551150198964) (lf 1098994316951322636) (lf 138551150198964) (lf 138551150198964)) (node (lf 827459) (lf 9445831921022773657612) (lf 827459) (lf 827459))) (node (node (lf 110511187435657) (lf 3440955) (lf 110511187435657) (lf 110511187435657)) (node (lf 26941055082509) (lf 954865381221548060) (lf 26941055082509) (lf 26941055082509)) (node (lf 99135754527527676485861384) (lf 1004406082405629994) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 2056427) (lf 747687703466000420) (lf 2056427) (lf 2056427))) (node (node (lf 927828394321764486) (lf 3408241) (lf 927828394321764486) (lf 927828394321764486)) (node (lf 1450128) (lf 100067101294636) (lf 1450128) (lf 1450128)) (node (lf 62127843434513) (lf 1153052361456877678) (lf 62127843434513) (lf 62127843434513)) (node (lf 13724936101522781798452) (lf 9002857875967457067046) (lf 13724936101522781798452) (lf 13724936101522781798452))) (node (node (lf 10268893331) (lf 107214597963822) (lf 10268893331) (lf 10268893331)) (node (lf 16577388723) (lf 123158993305676) (lf 16577388723) (lf 16577388723)) (node (lf 1843417) (lf 8781505937789120135176) (lf 1843417) (lf 1843417)) (node (lf 17249050875) (lf 9003056039848619868208) (lf 17249050875) (lf 17249050875)))) (node (node (node (lf 1089541) (lf 3490079) (lf 1089541) (lf 1089541)) (node (lf 8412526040113556504708) (lf 10200924184) (lf 8412526040113556504708) (lf 8412526040113556504708)) (node (lf 105015911309471) (lf 950356288330924052) (lf 105015911309471) (lf 105015911309471)) (node (lf 1925283) (lf 846754800640425998) (lf 1925283) (lf 1925283))) (node (node (lf 10403045515) (lf 3342661) (lf 10403045515) (lf 10403045515)) (node (lf 12685025453) (lf 1144027563506122780) (lf 12685025453) (lf 12685025453)) (node (lf 13893214411) (lf 1044951123838697520) (lf 13893214411) (lf 13893214411)) (node (lf 138554170441900) (lf 9445525689442251440164) (lf 138554170441900) (lf 138554170441900))) (node (node (lf 3288473613) (lf 3441021) (lf 3288473613) (lf 3288473613)) (node (lf 133603213598867) (lf 13690830894) (lf 133603213598867) (lf 133603213598867)) (node (lf 1744981) (lf 666607517010395144) (lf 1744981) (lf 1744981)) (node (lf 9298262528114529304756) (lf 792726998274670634) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 10268876937) (lf 14228676692) (lf 10268876937) (lf 10268876937)) (node (lf 33539064487979) (lf 16912449648) (lf 33539064487979) (lf 33539064487979)) (node (lf 1810587) (lf 6124985642184786214924) (lf 1810587) (lf 1810587)) (node (lf 115457101795695841518534718) (lf 855787288662622268) (lf 115457101795695841518534718) (lf 115457101795695841518534718)))) (node (node (node (lf 13221601413) (lf 3162411) (lf 13221601413) (lf 13221601413)) (node (lf 26940786663433) (lf 927828389891653660) (lf 26940786663433) (lf 26940786663433)) (node (lf 97926681079912863791333380) (lf 1004400584444756004) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 2007269) (lf 6936723450620822208532) (lf 2007269) (lf 2007269))) (node (node (lf 81000834017446539126980612) (lf 3375445) (lf 81000834017446539126980612) (lf 81000834017446539126980612)) (node (lf 34637770743847) (lf 113260301500446) (lf 34637770743847) (lf 34637770743847)) (node (lf 13758980293) (lf 1153044112099770418) (lf 13758980293) (lf 13758980293)) (node (lf 1144045712696983758) (lf 1071946878650286116) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1204243) (lf 10939924496) (lf 1204243) (lf 1204243)) (node (lf 64324987297813) (lf 116560312827956) (lf 64324987297813) (lf 64324987297813)) (node (lf 680007) (lf 747672310303211528) (lf 680007) (lf 680007)) (node (lf 2023657) (lf 9445615764733333897258) (lf 2023657) (lf 2023657))) (node (node (lf 33537051025421) (lf 123156241973344) (lf 33537051025421) (lf 33537051025421)) (node (lf 105015911276715) (lf 950340894362599432) (lf 105015911276715) (lf 105015911276715)) (node (lf 6241820701) (lf 8560036924712169029644) (lf 6241820701) (lf 6241820701)) (node (lf 70926889525345) (lf 1044939574134571070) (lf 70926889525345) (lf 70926889525345)))) (node (node (node (lf 11208417415) (lf 3244337) (lf 11208417415) (lf 11208417415)) (node (lf 102815948431499) (lf 11543085084) (lf 102815948431499) (lf 102815948431499)) (node (lf 5302198343) (lf 950356289538883622) (lf 5302198343) (lf 5302198343)) (node (lf 16040911015) (lf 8560136008302017871892) (lf 16040911015) (lf 16040911015))) (node (node (lf 918828891648401540) (lf 3473761) (lf 918828891648401540) (lf 918828891648401540)) (node (lf 62125695688749) (lf 954862082686615592) (lf 62125695688749) (lf 62125695688749)) (node (lf 113813078204559) (lf 116011630723140) (lf 113813078204559) (lf 113813078204559)) (node (lf 13577380161132323209264) (lf 7231916401692590342182) (lf 13577380161132323209264) (lf 13577380161132323209264))) (node (node (lf 83418980840616371454885892) (lf 116561319460892) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 16443154597) (lf 112162668904506) (lf 16443154597) (lf 16443154597)) (node (lf 2023623) (lf 792708306576998408) (lf 2023623) (lf 2023623)) (node (lf 16980599019) (lf 9445579739234849751088) (lf 16980599019) (lf 16980599019))) (node (node (lf 8191210140077751713934) (lf 94567664025616) (lf 8191210140077751713934) (lf 8191210140077751713934)) (node (lf 33539064438813) (lf 1153044109281198088) (lf 33539064438813) (lf 33539064438813)) (node (lf 1827023) (lf 7231970430594467725324) (lf 1827023) (lf 1827023)) (node (lf 3326211) (lf 9445804950002544263272) (lf 3326211) (lf 3326211))))) (node (node (node (node (lf 1335429) (lf 3408153) (lf 1335429) (lf 1335429)) (node (lf 29140078370853) (lf 10200776728) (lf 29140078370853) (lf 29140078370853)) (node (lf 34638576148527) (lf 950352989393338382) (lf 34638576148527) (lf 34638576148527)) (node (lf 106994141370981130044981282) (lf 6936741461720796839950) (lf 106994141370981130044981282) (lf 106994141370981130044981282))) (node (node (lf 900803497552822404) (lf 3244349) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 11068316686594672459788) (lf 14227767324) (lf 11068316686594672459788) (lf 11068316686594672459788)) (node (lf 128107668906181) (lf 1044951123436044330) (lf 128107668906181) (lf 128107668906181)) (node (lf 16040943819) (lf 6494019616045590200356) (lf 16040943819) (lf 16040943819))) (node (node (lf 1140973581) (lf 3506545) (lf 1140973581) (lf 1140973581)) (node (lf 30240126951443) (lf 113261241024556) (lf 30240126951443) (lf 30240126951443)) (node (lf 53331750395921) (lf 6272523563778688778248) (lf 53331750395921) (lf 53331750395921)) (node (lf 16980549875) (lf 9445615762534310641702) (lf 16980549875) (lf 16980549875))) (node (node (lf 10671546515) (lf 12080930868) (lf 10671546515) (lf 10671546515)) (node (lf 16577388711) (lf 116562057658446) (lf 16577388711) (lf 16577388711)) (node (lf 1777817) (lf 1044909887320621064) (lf 1777817) (lf 1777817)) (node (lf 17249050845) (lf 7010609522600271380530) (lf 17249050845) (lf 17249050845)))) (node (node (node (lf 1409392645) (lf 3260709) (lf 1409392645) (lf 1409392645)) (node (lf 88859811120685952419553314) (lf 102264782405656) (lf 88859811120685952419553314) (lf 88859811120685952419553314)) (node (lf 105015844192414) (lf 116008409497620) (lf 105015844192414) (lf 105015844192414)) (node (lf 8929278100447367282850) (lf 882783597659455502) (lf 8929278100447367282850) (lf 8929278100447367282850))) (node (node (lf 13624500363) (lf 3375437) (lf 13624500363) (lf 13624500363)) (node (lf 12684992653) (lf 1144052852273938460) (lf 12684992653) (lf 12684992653)) (node (lf 13893197963) (lf 1099000916437008432) (lf 13893197963) (lf 13893197963)) (node (lf 138553767592108) (lf 9002812838871671652388) (lf 138553767592108) (lf 138553767592108))) (node (node (lf 5435957257) (lf 3359103) (lf 5435957257) (lf 5435957257)) (node (lf 8929061900174174208146) (lf 917550) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 102762974726246480931749908) (lf 6567779555349635563528) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (node (lf 2089207) (lf 6936777505910978658346) (lf 2089207) (lf 2089207))) (node (node (lf 1269787) (lf 15033983072) (lf 1269787) (lf 1269787)) (node (lf 34638576115755) (lf 8265060189303468556360) (lf 34638576115755) (lf 34638576115755)) (node (lf 2056403) (lf 9445399575458545303564) (lf 2056403) (lf 2056403)) (node (lf 141304358953151) (lf 9445615774628938547260) (lf 141304358953151) (lf 141304358953151)))) (node (node (node (lf 7231862348606289805445) (lf 3309867) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 57727649128485) (lf 102258474024988) (lf 57727649128485) (lf 57727649128485)) (node (lf 125907840344261) (lf 950367284521107492) (lf 125907840344261) (lf 125907840344261)) (node (lf 16443547813) (lf 6494019607249497178132) (lf 16443547813) (lf 16443547813))) (node (node (lf 95117487743115) (lf 3490133) (lf 95117487743115) (lf 95117487743115)) (node (lf 61027123585067) (lf 138549069316126) (lf 61027123585067) (lf 61027123585067)) (node (lf 13758931085) (lf 122608163618876) (lf 13758931085) (lf 13758931085)) (node (lf 139654017630414) (lf 9003056033251550101540) (lf 139654017630414) (lf 139654017630414))) (node (node (lf 12013707411) (lf 107212584632344) (lf 12013707411) (lf 12013707411)) (node (lf 12685058227) (lf 139650057355316) (lf 12685058227) (lf 12685058227)) (node (lf 974871) (lf 6494019600652427411464) (lf 974871) (lf 974871)) (node (lf 2007257) (lf 9445804915917683802154) (lf 2007257) (lf 2007257))) (node (node (lf 33537050976269) (lf 79167521783824) (lf 33537050976269) (lf 33537050976269)) (node (lf 102816351084699) (lf 950352988990685192) (lf 102816351084699) (lf 102816351084699)) (node (lf 15101305045) (lf 765688907835981836) (lf 15101305045) (lf 15101305045)) (node (lf 17249050849) (lf 9445831948510564352062) (lf 17249050849) (lf 17249050849)))) (node (node (node (lf 22541666230281) (lf 3227955) (lf 22541666230281) (lf 22541666230281)) (node (lf 1053944578930204834) (lf 954857684640038940) (lf 1053944578930204834) (lf 1053944578930204834)) (node (lf 15503843527) (lf 950363986120392742) (lf 15503843527) (lf 15503843527)) (node (lf 1908841) (lf 1044916484390387732) (lf 1908841) (lf 1908841))) (node (node (lf 81605370723237347941498886) (lf 3162467) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 26941055115281) (lf 13690830888) (lf 26941055115281) (lf 26941055115281)) (node (lf 999912930287337614) (lf 127550328823888) (lf 999912930287337614) (lf 999912930287337614)) (node (lf 13577380161131920359472) (lf 9002803832771928522790) (lf 13577380161131920359472) (lf 13577380161131920359472))) (node (node (lf 117108257235077) (lf 13087146012) (lf 117108257235077) (lf 117108257235077)) (node (lf 9002857884217955877012) (lf 12483166266) (lf 9002857884217955877012) (lf 9002857884217955877012)) (node (lf 1777753) (lf 9445525674049088651272) (lf 1777753) (lf 1777753)) (node (lf 17114816699) (lf 8781505959779352690736) (lf 17114816699) (lf 17114816699))) (node (node (lf 2080579601) (lf 7600869285471334072336) (lf 2080579601) (lf 2080579601)) (node (lf 68723570810925) (lf 950350790235832332) (lf 68723570810925) (lf 68723570810925)) (node (lf 8657838173) (lf 9002857861673805905932) (lf 8657838173) (lf 8657838173)) (lf 3227913)))) (node (node (node (node (lf 1335431) (lf 3440925) (lf 1335431) (lf 1335431)) (node (lf 88255274414891845003001860) (lf 1008889885857382424) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 69823216705583) (lf 950363984509779982) (lf 69823216705583) (lf 69823216705583)) (node (lf 1876163) (lf 6936768483318561112078) (lf 1876163) (lf 1876163))) (node (node (lf 1006739467) (lf 3211583) (lf 1006739467) (lf 1006739467)) (node (lf 103915460059301) (lf 17046683676) (lf 103915460059301) (lf 103915460059301)) (node (lf 1044953874296258756) (lf 1004400585250062384) (lf 1044953874296258756) (lf 1044953874296258756)) (node (lf 16980467917) (lf 8781415881189735350308) (lf 16980467917) (lf 16980467917))) (node (node (lf 26939175854089) (lf 3309941) (lf 26939175854089) (lf 26939175854089)) (node (lf 92487031319405306755432466) (lf 138550008840236) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 62127843385361) (lf 8559919828922833928200) (lf 62127843385361) (lf 62127843385361)) (node (lf 16980549861) (lf 1153012772662542374) (lf 16980549861) (lf 16980549861))) (node (node (lf 12282159239) (lf 12483584058) (lf 12282159239) (lf 12282159239)) (node (lf 12282405017) (lf 139651802185806) (lf 12282405017) (lf 12282405017)) (node (lf 1007691) (lf 8781695088973470040072) (lf 1007691) (lf 1007691)) (node (lf 16980549821) (lf 9002857882564526833714) (lf 16980549821) (lf 16980549821)))) (node (node (node (lf 4630683653) (lf 3211559) (lf 4630683653) (lf 4630683653)) (node (lf 100066766635142) (lf 116558433779736) (lf 100066766635142) (lf 100066766635142)) (node (lf 139650796011678) (lf 1153037513016737812) (lf 139650796011678) (lf 139650796011678)) (node (lf 7047258149) (lf 6567779561946705330196) (lf 7047258149) (lf 7047258149))) (node (node (lf 42333143932939) (lf 3490125) (lf 42333143932939) (lf 42333143932939)) (node (lf 26941189349391) (lf 94568603549726) (lf 26941189349391) (lf 26941189349391)) (node (lf 44535388872717) (lf 1004406082942500914) (lf 44535388872717) (lf 44535388872717)) (node (lf 69826572574799) (lf 8560136017098110894116) (lf 69826572574799) (lf 69826572574799))) (node (node (lf 97316511015049) (lf 3473791) (lf 97316511015049) (lf 97316511015049)) (node (lf 33538661834773) (lf 1008922871206674478) (lf 33538661834773) (lf 33538661834773)) (node (lf 8117540287063797563540) (lf 8560027915313891016712) (lf 8117540287063797563540) (lf 8117540287063797563540)) (node (lf 16577880247) (lf 846770193803214890) (lf 16577880247) (lf 16577880247))) (node (node (lf 10671579283) (lf 16913031292) (lf 10671579283) (lf 10671579283)) (node (lf 105016045559987) (lf 8265069198701746569292) (lf 105016045559987) (lf 105016045559987)) (node (lf 2056347) (lf 7231862344203410636812) (lf 2056347) (lf 2056347)) (node (lf 9445881521099734106334) (lf 1153024867290447932) (lf 9445881521099734106334) (lf 9445881521099734106334)))) (node (node (node (lf 2617368583) (lf 3506477) (lf 2617368583) (lf 2617368583)) (node (lf 10920940892388331929608) (lf 113254932480028) (lf 10920940892388331929608) (lf 10920940892388331929608)) (node (lf 125908377247941) (lf 1071972720797663268) (lf 125908377247941) (lf 125908377247941)) (node (lf 7047274535) (lf 8560081965106489327636) (lf 7047274535) (lf 7047274535))) (node (node (lf 112709673787525) (lf 3490135) (lf 112709673787525) (lf 112709673787525)) (node (lf 61026049777679) (lf 98959536537640) (lf 61026049777679) (lf 61026049777679)) (node (lf 61028331806735) (lf 1098994320172548156) (lf 61028331806735) (lf 61028331806735)) (node (lf 70926084202577) (lf 6494019617145101828134) (lf 70926084202577) (lf 70926084202577))) (node (node (lf 1220629) (lf 89620801110044) (lf 1220629) (lf 1220629)) (node (lf 134702859460787) (lf 112162400469046) (lf 134702859460787) (lf 134702859460787)) (node (lf 2023641) (lf 765686708812726280) (lf 2023641) (lf 2023641)) (node (lf 1908953) (lf 9002812845468741419056) (lf 1908953) (lf 1908953))) (node (node (lf 86441664369572064459407374) (lf 9663905808) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 9224227824150620029082) (lf 950367282642059272) (lf 9224227824150620029082) (lf 9224227824150620029082)) (node (lf 16980353237) (lf 6936768482219049484300) (lf 16980353237) (lf 16980353237)) (node (lf 3195139) (lf 8781695121958818873412) (lf 3195139) (lf 3195139)))) (node (node (node (lf 79791760605864921497911300) (lf 3359031) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 1417261) (lf 138546786975772) (lf 1417261) (lf 1417261)) (node (lf 57729259986953) (lf 1071972720931880998) (lf 57729259986953) (lf 57729259986953)) (node (lf 13282160193960348811304) (lf 9003056024455457079316) (lf 13282160193960348811304) (lf 13282160193960348811304))) (node (node (lf 113809185431687) (lf 3309929) (lf 113809185431687) (lf 113809185431687)) (node (lf 11215841098488869093392) (lf 917544) (lf 11215841098488869093392) (lf 11215841098488869093392)) (node (lf 44535523156041) (lf 130856044576848) (lf 44535523156041) (lf 44535523156041)) (node (lf 16443662515) (lf 801731998506172454) (lf 16443662515) (lf 16443662515))) (node (node (lf 954846693886673028) (lf 1008913529518686238) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 11437260579116744491030) (lf 113263120072776) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 6510288969) (lf 7231970428395444469768) (lf 6510288969) (lf 6510288969)) (node (lf 68727732084797) (lf 8781532981377116962864) (lf 68727732084797) (lf 68727732084797))) (node (node (lf 6509797401) (lf 112159850332176) (lf 6509797401) (lf 6509797401)) (node (lf 11658900734477227950124) (lf 1004399483322499084) (lf 11658900734477227950124) (lf 11658900734477227950124)) (node (lf 1153045214564942040) (lf 8560172032700990390284) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3195149))))) (node (node (node (node (node (lf 90119) (lf 3162383) (lf 90119) (lf 90119)) (node (lf 352291) (lf 138548129792016) (lf 352291) (lf 352291)) (node (lf 139100906021037) (lf 116007872626700) (lf 139100906021037) (lf 139100906021037)) (node (lf 843877) (lf 1152998479011381260) (lf 843877) (lf 843877))) (node (node (lf 84122371432581) (lf 3522871) (lf 84122371432581) (lf 84122371432581)) (node (lf 24741897609229) (lf 12214255644) (lf 24741897609229) (lf 24741897609229)) (node (lf 99135164195684672269221896) (lf 1004399485335765034) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 1925227) (lf 6567788577942053109796) (lf 1925227) (lf 1925227))) (node (node (lf 7600770206283894702214) (lf 3285391) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 11879678096) (lf 11543101484) (lf 11879678096) (lf 11879678096)) (node (lf 62127843434569) (lf 1153049062921994344) (lf 62127843434569) (lf 62127843434569)) (node (lf 68727329415253) (lf 846767994779959334) (lf 68727329415253) (lf 68727329415253))) (node (node (lf 2080579607) (lf 13087146024) (lf 2080579607) (lf 2080579607)) (node (lf 12819292339) (lf 139651399532616) (lf 12819292339) (lf 12819292339)) (node (lf 1777877) (lf 7231979435594699227144) (lf 1777877) (lf 1777877)) (node (lf 114852675792889672658288700) (lf 1098975073886928944) (lf 114852675792889672658288700) (lf 114852675792889672658288700)))) (node (node (node (lf 1335443) (lf 3408159) (lf 1335443) (lf 1335443)) (node (lf 1026919682631049378) (lf 900803493189976088) (lf 1026919682631049378) (lf 1026919682631049378)) (node (lf 69823216607263) (lf 950349691261059092) (lf 69823216607263) (lf 69823216607263)) (node (lf 1892515) (lf 9002803819577788989454) (lf 1892515) (lf 1892515))) (node (node (lf 10403029131) (lf 3227973) (lf 10403029131) (lf 10403029131)) (node (lf 103915728511141) (lf 954875276826345500) (lf 103915728511141) (lf 103915728511141)) (node (lf 1044953874296242312) (lf 116010288545840) (lf 1044953874296242312) (lf 1044953874296242312)) (node (lf 15369609389) (lf 8560081973902582349860) (lf 15369609389) (lf 15369609389))) (node (node (lf 1140957193) (lf 3375485) (lf 1140957193) (lf 1140957193)) (node (lf 133602810945683) (lf 12214255662) (lf 133602810945683) (lf 133602810945683)) (node (lf 1728707) (lf 9445372551661757775880) (lf 1728707) (lf 1728707)) (node (lf 16443416757) (lf 9445831935316424818726) (lf 16443416757) (lf 16443416757))) (node (node (lf 84122774184073) (lf 13825761358) (lf 84122774184073) (lf 84122774184073)) (node (lf 1531963) (lf 15033303136) (lf 1531963) (lf 1531963)) (node (lf 1810643) (lf 6936615359831718608908) (lf 1810643) (lf 1810643)) (node (lf 115457138711704186634616894) (lf 9445804920315730313266) (lf 115457138711704186634616894) (lf 115457138711704186634616894)))) (node (node (node (lf 13221568645) (lf 3457321) (lf 13221568645) (lf 13221568645)) (node (lf 26940786663461) (lf 7822320290746845429784) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 950356289404665892) (lf 1663171) (lf 1663171)) (node (lf 16443580645) (lf 9445471637450629873684) (lf 16443580645) (lf 16443580645))) (node (node (lf 42334217805837) (lf 3490127) (lf 42334217805837) (lf 42334217805837)) (node (lf 34637904994319) (lf 102265185058846) (lf 34637904994319) (lf 34637904994319)) (node (lf 12249052440094493458444) (lf 1098994319501459506) (lf 12249052440094493458444) (lf 12249052440094493458444)) (node (lf 110620845065368920025317422) (lf 9445588739837034741796) (lf 110620845065368920025317422) (lf 110620845065368920025317422))) (node (node (lf 96766755192972) (lf 878288798419763216) (lf 96766755192972) (lf 96766755192972)) (node (lf 33538661720085) (lf 109963242962996) (lf 33538661720085) (lf 33538661720085)) (node (lf 729159) (lf 6567788562548890320904) (lf 729159) (lf 729159)) (node (lf 2023669) (lf 9445588743135569625130) (lf 2023669) (lf 2023669))) (node (node (lf 837756402512576650) (lf 1008918477656555596) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 103916399648923) (lf 1144030862041284692) (lf 103916399648923) (lf 103916399648923)) (node (lf 6510321693) (lf 6936723446222775697420) (lf 6510321693) (lf 6510321693)) (node (lf 70927023841393) (lf 9445831947411052724284) (lf 70927023841393) (lf 70927023841393)))) (node (node (node (lf 10134610055) (lf 3522863) (lf 10134610055) (lf 10134610055)) (node (lf 90068884478223274941366282) (lf 139646432772124) (lf 90068884478223274941366282) (lf 90068884478223274941366282)) (node (lf 8412670170696942895236) (lf 1153011673151037476) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15638257831) (lf 9002812830075578630164) (lf 15638257831) (lf 15638257831))) (node (node (lf 7527046280383705464964) (lf 3318163) (lf 7527046280383705464964) (lf 7527046280383705464964)) (node (lf 1450033) (lf 139646432821288) (lf 1450033) (lf 1450033)) (node (lf 100949364644900102929432590) (lf 1044951124778221630) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 62129454063665) (lf 6567833615037838524454) (lf 62129454063665) (lf 62129454063665))) (node (node (lf 83417800140907063963435012) (lf 548892) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (node (lf 12685058197) (lf 138550679928886) (lf 12685058197) (lf 12685058197)) (node (lf 1827015) (lf 6936768480020026228744) (lf 1827015) (lf 1827015)) (node (lf 8523833403) (lf 8560136023695180660784) (lf 8523833403) (lf 8523833403))) (node (node (lf 999903581552459926) (lf 9664004112) (lf 999903581552459926) (lf 999903581552459926)) (node (lf 33539064504365) (lf 1071972718918615048) (lf 33539064504365) (lf 33539064504365)) (node (lf 1040479) (lf 9002803818478277361676) (lf 1040479) (lf 1040479)) (node (lf 3285391) (lf 1153049056546455632) (lf 3285391) (lf 3285391))))) (node (node (node (node (lf 1106053) (lf 3227925) (lf 1106053) (lf 1106053)) (node (lf 1400995) (lf 918813496337596432) (lf 1400995) (lf 1400995)) (node (lf 138551150198956) (lf 950340894765252622) (lf 138551150198956) (lf 138551150198956)) (node (lf 876647) (lf 6936714440123032567822) (lf 876647) (lf 876647))) (node (node (lf 684626317392527492) (lf 3506491) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 33538393350157) (lf 13422362652) (lf 33538393350157) (lf 33538393350157)) (node (lf 128106595147973) (lf 950363986388828202) (lf 128106595147973) (lf 128106595147973)) (node (lf 1925323) (lf 8560036937906308562980) (lf 1925323) (lf 1925323))) (node (node (lf 927828394254614662) (lf 3441009) (lf 927828394254614662) (lf 927828394254614662)) (node (lf 11879678096) (lf 102266124582956) (lf 11879678096) (lf 11879678096)) (node (lf 53331750395977) (lf 1153055659186454644) (lf 53331750395977) (lf 53331750395977)) (node (lf 13724904574675183108148) (lf 9445579733737291612198) (lf 13724904574675183108148) (lf 13724904574675183108148))) (node (node (lf 10671562903) (lf 1335342) (lf 10671562903) (lf 10671562903)) (node (lf 12819292327) (lf 13691125836) (lf 12819292327) (lf 12819292327)) (node (lf 15101272217) (lf 9445588724443871952904) (lf 15101272217) (lf 15101272217)) (node (lf 16980599029) (lf 9445777897618454413360) (lf 16980599029) (lf 16980599029)))) (node (node (node (lf 872488965) (lf 3178789) (lf 872488965) (lf 872488965)) (node (lf 30239724216359) (lf 83570400280600) (lf 30239724216359) (lf 30239724216359)) (node (lf 140200551866551) (lf 950357387842568212) (lf 140200551866551) (lf 140200551866551)) (node (lf 1990851) (lf 8560136005003482988558) (lf 1990851) (lf 1990851))) (node (node (lf 11476787339) (lf 3408201) (lf 11476787339) (lf 11476787339)) (node (lf 11879686285) (lf 1008922871206674460) (lf 11879686285) (lf 11879686285)) (node (lf 15772262603) (lf 1044957720908464176) (lf 15772262603) (lf 15772262603)) (node (lf 128658162942124) (lf 6936777502612443775012) (lf 128658162942124) (lf 128658162942124))) (node (node (lf 5435957261) (lf 3473789) (lf 5435957261) (lf 5435957261)) (node (lf 6863008549520194945170) (lf 13825065006) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 64327135043605) (lf 6125057697579801018376) (lf 64327135043605) (lf 64327135043605)) (node (lf 8523800691) (lf 8560081977201117233194) (lf 8523800691) (lf 8523800691))) (node (node (lf 14563877013) (lf 15033172003) (lf 14563877013) (lf 14563877013)) (node (lf 33539064487963) (lf 17046683760) (lf 33539064487963) (lf 33539064487963)) (node (lf 1827019) (lf 6936642381429482881036) (lf 1827019) (lf 1827019)) (node (lf 141304358985967) (lf 9445588753031174275132) (lf 141304358985967) (lf 141304358985967)))) (node (node (node (lf 11074183301) (lf 3195179) (lf 11074183301) (lf 11074183301)) (node (lf 57727649128487) (lf 3087335452) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681115941660810297348) (lf 950362886474530852) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 1876165) (lf 747678907372978196) (lf 1876165) (lf 1876165))) (node (node (lf 81000834017453136398098442) (lf 3391829) (lf 81000834017453136398098442) (lf 81000834017453136398098442)) (node (lf 25841409253391) (lf 116558836432926) (lf 25841409253391) (lf 25841409253391)) (node (lf 112713566560397) (lf 950363987596787772) (lf 112713566560397) (lf 112713566560397)) (node (lf 139654017663206) (lf 1098968476817162276) (lf 139654017663206) (lf 139654017663206))) (node (node (lf 3422724115) (lf 13087408144) (lf 3422724115) (lf 3422724115)) (node (lf 11363464594523139899412) (lf 123157382692916) (lf 11363464594523139899412) (lf 11363464594523139899412)) (node (lf 974931) (lf 8560036922513145774088) (lf 974931) (lf 974931)) (node (lf 17248985321) (lf 1044928579018293290) (lf 17248985321) (lf 17248985321))) (node (node (lf 1946329101) (lf 1135030264486920288) (lf 1946329101) (lf 1946329101)) (node (lf 105015911276699) (lf 950349690455752712) (lf 105015911276699) (lf 105015911276699)) (node (lf 8389369933) (lf 9445480640251838119948) (lf 8389369933) (lf 8389369933)) (node (lf 17249067261) (lf 1071961172301447230) (lf 17249067261) (lf 17249067261)))) (node (node (node (lf 13356032135) (lf 3309873) (lf 13356032135) (lf 13356032135)) (node (lf 129205167038635) (lf 900814488306286620) (lf 129205167038635) (lf 129205167038635)) (node (lf 13893181639) (lf 950357389050527782) (lf 13893181639) (lf 13893181639)) (node (lf 16577781927) (lf 9002857866071852417044) (lf 16577781927) (lf 16577781927))) (node (node (lf 1171471) (lf 3490145) (lf 1171471) (lf 1171471)) (node (lf 26941189333009) (lf 12214255656) (lf 26941189333009) (lf 26941189333009)) (node (lf 131405532717199) (lf 1044951125180874820) (lf 131405532717199) (lf 131405532717199)) (node (lf 13577312605488242360368) (lf 792724799251415078) (lf 13577312605488242360368) (lf 13577312605488242360368))) (node (node (lf 83418980840616371656237060) (lf 123156241842204) (lf 83418980840616371656237060) (lf 83418980840616371656237060)) (node (lf 16443154581) (lf 113262180548666) (lf 16443154581) (lf 16443154581)) (node (lf 1630359) (lf 8560081958509419560968) (lf 1630359) (lf 1630359)) (node (lf 16980598971) (lf 7231979457584931782704) (lf 16980598971) (lf 16980598971))) (node (node (lf 2080612377) (lf 7600833256674315042832) (lf 2080612377) (lf 2080612377)) (node (lf 68723570860077) (lf 950340894631034892) (lf 68723570860077) (lf 68723570860077)) (node (lf 2089183) (lf 846753701128798220) (lf 2089183) (lf 2089183)) (node (lf 3514795) (lf 9445831971600308535400) (lf 3514795) (lf 3514795))))) (node (node (node (node (lf 1597573) (lf 3490073) (lf 1597573) (lf 1597573)) (node (lf 88253503491431971867082756) (lf 900803493189877784) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (node (lf 34638576148511) (lf 950357387439915022) (lf 34638576148511) (lf 34638576148511)) (node (lf 1892581) (lf 765690007347609614) (lf 1892581) (lf 1892581))) (node (node (lf 900803498022609030) (lf 3277117) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 103915728511147) (lf 15033171996) (lf 103915728511147) (lf 103915728511147)) (node (lf 119310502109321) (lf 1071972721200316458) (lf 119310502109321) (lf 119310502109321)) (node (lf 16040943787) (lf 6936741473815424745508) (lf 16040943787) (lf 16040943787))) (node (node (lf 26939175854093) (lf 3539313) (lf 26939175854093) (lf 26939175854093)) (node (lf 92484965266054652776169490) (lf 116559775957036) (lf 92484965266054652776169490) (lf 92484965266054652776169490)) (node (lf 62127843418129) (lf 6493884492663606050824) (lf 62127843418129) (lf 62127843418129)) (node (lf 16443662549) (lf 1044926379995037734) (lf 16443662549) (lf 16443662549))) (node (node (lf 12282159251) (lf 13087703092) (lf 12282159251) (lf 12282159251)) (node (lf 105015642841255) (lf 123159127523406) (lf 105015642841255) (lf 105015642841255)) (node (lf 761931) (lf 1071931485487497224) (lf 761931) (lf 761931)) (node (lf 17249050813) (lf 846774591849726002) (lf 17249050813) (lf 17249050813)))) (node (node (node (lf 2483134469) (lf 3309861) (lf 2483134469) (lf 2483134469)) (node (lf 88859811084653856798556166) (lf 109961363914776) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 139650796044470) (lf 1044951121959649300) (lf 139650796044470) (lf 139650796044470)) (node (lf 1876069) (lf 1044913185855504398) (lf 1876069) (lf 1876069))) (node (node (lf 7453250302387237781643) (lf 3391821) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 6936768500368374268044) (lf 86864505929758) (lf 6936768500368374268044) (lf 6936768500368374268044)) (node (lf 8634004080183119200394) (lf 846774592051052594) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 1957999) (lf 9445534696641506197540) (lf 1957999) (lf 1957999))) (node (node (lf 44533509398537) (lf 3383707) (lf 44533509398537) (lf 44533509398537)) (node (lf 8929061901273685835922) (lf 16912449582) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 121510330671253) (lf 6936714436824497684488) (lf 121510330671253) (lf 121510330671253)) (node (lf 2023655) (lf 801734197529428010) (lf 2023655) (lf 2023655))) (node (node (lf 2080612379) (lf 1335408) (lf 2080612379) (lf 2080612379)) (node (lf 67623924949035) (lf 918844282663174216) (lf 67623924949035) (lf 67623924949035)) (node (lf 1728667) (lf 6272631652368769122316) (lf 1728667) (lf 1728667)) (node (lf 141304358887615) (lf 1044938474622943292) (lf 141304358887615) (lf 141304358887615)))) (node (node (node (lf 1105927) (lf 3326251) (lf 1105927) (lf 1105927)) (node (lf 57727112224777) (lf 327708) (lf 57727112224777) (lf 57727112224777)) (node (lf 112713432342661) (lf 116009483239460) (lf 112713432342661) (lf 112713432342661)) (node (lf 15369543845) (lf 9445498659048394145812) (lf 15369543845) (lf 15369543845))) (node (node (lf 112709673787531) (lf 3539285) (lf 112709673787531) (lf 112709673787531)) (node (lf 61026049810447) (lf 139648580960286) (lf 61026049810447) (lf 61026049810447)) (node (lf 14832738445) (lf 1044951124644003900) (lf 14832738445) (lf 14832738445)) (node (lf 70926084202601) (lf 9445777891021384646692) (lf 70926084202601) (lf 70926084202601))) (node (node (lf 12013723795) (lf 878301993096364056) (lf 12013723795) (lf 12013723795)) (node (lf 12148170917) (lf 7822338320538517733428) (lf 12148170917) (lf 12148170917)) (node (lf 103367511432038938879508502) (lf 6936741458422261956616) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (node (lf 17248887001) (lf 9445831937515448074282) (lf 17248887001) (lf 17248887001))) (node (node (lf 85837127663780156267462668) (lf 774698303697944592) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 138001260109995) (lf 1004399483054063624) (lf 138001260109995) (lf 138001260109995)) (node (lf 15101305037) (lf 8560054939110678544396) (lf 15101305037) (lf 15101305037)) (node (lf 141304291885280) (lf 1044942872669454404) (lf 141304291885280) (lf 141304291885280)))) (node (node (node (lf 40134926016521) (lf 3309875) (lf 40134926016521) (lf 40134926016521)) (node (lf 1053936882281627786) (lf 94565516541980) (lf 1053936882281627786) (lf 1053936882281627786)) (node (lf 13893165191) (lf 950367284655325222) (lf 13893165191) (lf 13893165191)) (node (lf 62129453998121) (lf 1071938082557263892) (lf 62129453998121) (lf 62129453998121))) (node (node (lf 87420906365067) (lf 3228003) (lf 87420906365067) (lf 87420906365067)) (node (lf 62125695672361) (lf 13825065000) (lf 62125695672361) (lf 62125695672361)) (node (lf 1071978770998050958) (lf 127557509644368) (lf 1071978770998050958) (lf 1071978770998050958)) (node (lf 1990771) (lf 9445525690541763067942) (lf 1990771) (lf 1990771))) (node (node (lf 117110136316053) (lf 138551552344092) (lf 117110136316053) (lf 117110136316053)) (node (lf 1499191) (lf 138550948364346) (lf 1499191) (lf 1499191)) (node (lf 6510288981) (lf 801715505831755784) (lf 6510288981) (lf 6510288981)) (node (lf 16846315707) (lf 9445588746434104508464) (lf 16846315707) (lf 16846315707))) (node (node (lf 6509813785) (lf 100065222246416) (lf 6509813785) (lf 6509813785)) (node (lf 68723570810909) (lf 950352989259120652) (lf 68723570810909) (lf 68723570810909)) (node (lf 6510288977) (lf 9445579719443640451084) (lf 6510288977) (lf 6510288977)) (lf 3293449)))) (node (node (node (node (lf 1597575) (lf 3473693) (lf 1597575) (lf 1597575)) (node (lf 88255274414894044026257412) (lf 83570400133144) (lf 88255274414894044026257412) (lf 88255274414894044026257412)) (node (lf 69823216705567) (lf 950367283044712462) (lf 69823216705567) (lf 69823216705567)) (node (lf 1876131) (lf 7231916388498450808846) (lf 1876131) (lf 1876131))) (node (node (lf 1812045835) (lf 3350935) (lf 1812045835) (lf 1812045835)) (node (lf 95119232770189) (lf 918844280247222300) (lf 95119232770189) (lf 95119232770189)) (node (lf 972888033719779464) (lf 950362887279837232) (lf 972888033719779464) (lf 972888033719779464)) (node (lf 16980467885) (lf 9445498667844487168036) (lf 16980467885) (lf 16980467885))) (node (node (lf 44531361898505) (lf 3252619) (lf 44531361898505) (lf 44531361898505)) (node (lf 102816619602099) (lf 139649520484396) (lf 102816619602099) (lf 102816619602099)) (node (lf 62128917192721) (lf 9445363544462503018504) (lf 62128917192721) (lf 62128917192721)) (node (lf 16980549845) (lf 8781695105466144456742) (lf 16980549845) (lf 16980549845))) (node (node (lf 6715326495144419672198) (lf 13087752250) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 1499317) (lf 123159530176596) (lf 1499317) (lf 1499317)) (node (lf 614427) (lf 9003056017858387312648) (lf 614427) (lf 614427)) (node (lf 16980353213) (lf 9445579740334361378866) (lf 16980353213) (lf 16980353213)))) (node (node (node (lf 4630814725) (lf 3227943) (lf 4630814725) (lf 4630814725)) (node (lf 126456052375714) (lf 123155503644696) (lf 126456052375714) (lf 126456052375714)) (node (lf 1144019321196298398) (lf 1153044110086504468) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852564549) (lf 6936714443421567451156) (lf 7852564549) (lf 7852564549))) (node (node (lf 42334217674763) (lf 3359055) (lf 42334217674763) (lf 42334217674763)) (node (lf 61026184060971) (lf 810734797835321374) (lf 61026184060971) (lf 61026184060971)) (node (lf 51132458639373) (lf 950363986925699122) (lf 51132458639373) (lf 51132458639373)) (node (lf 69826572574767) (lf 8781496945983028166692) (lf 69826572574767) (lf 69826572574767))) (node (node (lf 97316510998665) (lf 3506559) (lf 97316510998665) (lf 97316510998665)) (node (lf 64325524299827) (lf 116555749425198) (lf 64325524299827) (lf 64325524299827)) (node (lf 9003002018649834406036) (lf 8781388844198808289288) (lf 9003002018649834406036) (lf 9003002018649834406036)) (node (lf 17114783975) (lf 8560136020396645777450) (lf 17114783975) (lf 17114783975))) (node (node (lf 10671579275) (lf 17046986878) (lf 10671579275) (lf 10671579275)) (node (lf 105016045559979) (lf 927853680941187148) (lf 105016045559979) (lf 105016045559979)) (node (lf 9224371956932425629850) (lf 738667310071709708) (lf 9224371956932425629850) (lf 9224371956932425629850)) (node (lf 9445881521099733975230) (lf 8781695117560772362300) (lf 9445881521099733975230) (lf 9445881521099733975230)))) (node (node (node (lf 9597689991) (lf 3359023) (lf 9597689991) (lf 9597689991)) (node (lf 1400875) (lf 116553870016540) (lf 1400875) (lf 1400875)) (node (lf 117111747289221) (lf 1098994318561935396) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449927719) (lf 9002803822876323872788) (lf 7449927719) (lf 7449927719))) (node (node (lf 112711552868493) (lf 3359067) (lf 112711552868493) (lf 112711552868493)) (node (lf 61027123585039) (lf 100059182383144) (lf 61027123585039) (lf 61027123585039)) (node (lf 61028197556239) (lf 1099000917242314812) (lf 61028197556239) (lf 61028197556239)) (node (lf 70926084202545) (lf 6567806593440074252326) (lf 70926084202545) (lf 70926084202545))) (node (node (lf 29139004497941) (lf 107212987154460) (lf 29139004497941) (lf 29139004497941)) (node (lf 99517816152213) (lf 113261912113206) (lf 99517816152213) (lf 99517816152213)) (node (lf 1777815) (lf 8560054936911655288840) (lf 1777815) (lf 1777815)) (node (lf 1153056760913527000) (lf 9445534703238575964208) (lf 1153056760913527000) (lf 1153056760913527000))) (node (node (lf 87421577519247) (lf 918813493921284112) (lf 87421577519247) (lf 87421577519247)) (node (lf 9224227824150619963546) (lf 116007604191240) (lf 9224227824150619963546) (lf 9224227824150619963546)) (node (lf 16980353229) (lf 7231916387398939181068) (lf 16980353229) (lf 16980353229)) (node (lf 3219847) (lf 9003056050843736145988) (lf 3219847) (lf 3219847)))) (node (node (node (lf 79791760605869319544422404) (lf 3408183) (lf 79791760605869319544422404) (lf 79791760605869319544422404)) (node (lf 26941055131685) (lf 139646432821276) (lf 26941055131685) (lf 26941055131685)) (node (lf 57729796874309) (lf 1098994318696153126) (lf 57729796874309) (lf 57729796874309)) (node (lf 13282160193960214593576) (lf 9445804903823055896596) (lf 13282160193960214593576) (lf 13282160193960214593576))) (node (node (lf 113810124972175) (lf 3342697) (lf 113810124972175) (lf 113810124972175)) (node (lf 11216124826914795126824) (lf 16912449576) (lf 11216124826914795126824) (lf 11216124826914795126824)) (node (lf 53331750412365) (lf 140751649374288) (lf 53331750412365) (lf 53331750412365)) (node (lf 16577880243) (lf 8560090982201348735014) (lf 16577880243) (lf 16577880243))) (node (node (lf 954862087250813074) (lf 4496670760) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 11437512784544503578662) (lf 116561655005256) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 6510288921) (lf 846751502105542664) (lf 6510288921) (lf 6510288921)) (node (lf 70926889558077) (lf 9002893910262034235440) (lf 70926889558077) (lf 70926889558077))) (node (node (lf 6509797393) (lf 113259361976336) (lf 6509797393) (lf 6509797393)) (node (lf 95509714816837451367415836) (lf 950357387305697292) (lf 95509714816837451367415836) (lf 95509714816837451367415836)) (node (lf 123709958095064) (lf 9445615748240659480588) (lf 123709958095064) (lf 123709958095064)) (lf 3244301))))) (node (node (node (node (node (lf 155655) (lf 3244303) (lf 155655) (lf 155655)) (node (lf 417827) (lf 139647641436176) (lf 417827) (lf 417827)) (node (lf 139100905971885) (lf 1044951121422778380) (lf 139100905971885) (lf 139100905971885)) (node (lf 876645) (lf 9445777877827245113356) (lf 876645) (lf 876645))) (node (node (lf 110510650499205) (lf 3359035) (lf 110510650499205) (lf 110510650499205)) (node (lf 33538124898317) (lf 1135007169977434140) (lf 33538124898317) (lf 33538124898317)) (node (lf 99135754527523827993837576) (lf 950357389318963242) (lf 99135754527523827993837576) (lf 99135754527523827993837576)) (node (lf 7449960491) (lf 6936723459416915230756) (lf 7449960491) (lf 7449960491))) (node (node (lf 927820697673220230) (lf 3342703) (lf 927820697673220230) (lf 927820697673220230)) (node (lf 1450156) (lf 98967589650476) (lf 1450156) (lf 1450156)) (node (lf 44535523123217) (lf 1099009165123027054) (lf 44535523123217) (lf 44535523123217)) (node (lf 68727329300565) (lf 8560136018197622521894) (lf 68727329300565) (lf 68727329300565))) (node (node (lf 3691192343) (lf 11544059948) (lf 3691192343) (lf 3691192343)) (node (lf 12282388647) (lf 113263388508236) (lf 12282388647) (lf 12282388647)) (node (lf 14564368537) (lf 855758701360300040) (lf 14564368537) (lf 14564368537)) (node (lf 14020102025499227422780) (lf 1153018270220681264) (lf 14020102025499227422780) (lf 14020102025499227422780)))) (node (node (node (lf 1597587) (lf 3440927) (lf 1597587) (lf 1597587)) (node (lf 1026915284114751620) (lf 1008889885857480728) (lf 1026915284114751620) (lf 1026915284114751620)) (node (lf 11732412989545260630046) (lf 950350790772703252) (lf 11732412989545260630046) (lf 11732412989545260630046)) (node (lf 1990891) (lf 9445525677347623534606) (lf 1990891) (lf 1990891))) (node (node (lf 11476770955) (lf 3260741) (lf 11476770955) (lf 11476770955)) (node (lf 97318390243469) (lf 112157702848540) (lf 97318390243469) (lf 97318390243469)) (node (lf 1663051) (lf 122607358312496) (lf 1663051) (lf 1663051)) (node (lf 16980222125) (lf 8781442902787499622436) (lf 16980222125) (lf 16980222125))) (node (node (lf 26939175837705) (lf 3391869) (lf 26939175837705) (lf 26939175837705)) (node (lf 133603213631667) (lf 12482723886) (lf 133603213631667) (lf 133603213631667)) (node (lf 1990867) (lf 6493920521460625080328) (lf 1990867) (lf 1990867)) (node (lf 139104664461525) (lf 6936768498711723900970) (lf 139104664461525) (lf 139104664461525))) (node (node (lf 10268893333) (lf 13826023502) (lf 10268893333) (lf 10268893333)) (node (lf 34638710399027) (lf 138553498501216) (lf 34638710399027) (lf 34638710399027)) (node (lf 1810635) (lf 8559928838321111941132) (lf 1810635) (lf 1810635)) (node (lf 115457138711704186097745982) (lf 9445831941913494585394) (lf 115457138711704186097745982) (lf 115457138711704186097745982)))) (node (node (node (lf 10000375941) (lf 3506473) (lf 10000375941) (lf 10000375941)) (node (lf 22542605918217) (lf 86864505847836) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 1004399484933111844) (lf 1613893) (lf 1613893)) (node (lf 15638241477) (lf 6494001592850987663380) (lf 15638241477) (lf 15638241477))) (node (node (lf 80999653353768227677749252) (lf 3539279) (lf 80999653353768227677749252) (lf 80999653353768227677749252)) (node (lf 61027123601455) (lf 109961766567966) (lf 61027123601455) (lf 61027123601455)) (node (lf 12249052438445024641036) (lf 1099000916571226162) (lf 12249052438445024641036) (lf 12249052438445024641036)) (node (lf 140203773485263) (lf 8560172045895129923620) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 96766755192968) (lf 89619861667856) (lf 96766755192968) (lf 96766755192968)) (node (lf 64325524299813) (lf 112162266251316) (lf 64325524299813) (lf 64325524299813)) (node (lf 974937) (lf 6936723444023752441864) (lf 974937) (lf 974937)) (node (lf 17249001705) (lf 882798990822244394) (lf 17249001705) (lf 17249001705))) (node (node (lf 4093878299) (lf 1008922875703066708) (lf 4093878299) (lf 4093878299)) (node (lf 138001394393267) (lf 950336496316022792) (lf 138001394393267) (lf 138001394393267)) (node (lf 6241820749) (lf 7010510422517748121612) (lf 6241820749) (lf 6241820749)) (node (lf 70927023841377) (lf 882809985938522174) (lf 70927023841377) (lf 70927023841377)))) (node (node (node (lf 11208351879) (lf 3178801) (lf 11208351879) (lf 11208351879)) (node (lf 90068884532266470469812234) (lf 94561087356956) (lf 90068884532266470469812234) (lf 90068884532266470469812234)) (node (lf 8412670172895966150788) (lf 1153044111160246308) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16577847527) (lf 9445534687845413175316) (lf 16577847527) (lf 16577847527))) (node (node (lf 918828891648401546) (lf 3375457) (lf 918828891648401546) (lf 918828891648401546)) (node (lf 26941189365801) (lf 12080021544) (lf 26941189365801) (lf 26941189365801)) (node (lf 100949364644899552838074382) (lf 1071972722542493758) (lf 100949364644899552838074382) (lf 100949364644899552838074382)) (node (lf 70926083956785) (lf 6936768496512700645414) (lf 70926083956785) (lf 70926083956785))) (node (node (lf 83418980732527781374738436) (lf 1597468) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 16443220149) (lf 139650191573046) (lf 16443220149) (lf 16443220149)) (node (lf 2023647) (lf 7010555456314998652936) (lf 2023647) (lf 2023647)) (node (lf 17114833147) (lf 8781496952580097933360) (lf 17114833147) (lf 17114833147))) (node (node (lf 999903581552459918) (lf 1008885487810969616) (lf 999903581552459918) (lf 999903581552459918)) (node (lf 33539064504349) (lf 1098994316682887176) (lf 33539064504349) (lf 33539064504349)) (node (lf 778271) (lf 9445525676248111906828) (lf 778271) (lf 778271)) (node (lf 3293443) (lf 1153052355081388112) (lf 3293443) (lf 3293443))))) (node (node (node (node (lf 1138821) (lf 3277077) (lf 1138821) (lf 1138821)) (node (lf 1466531) (lf 774702701744455704) (lf 1466531) (lf 1466531)) (node (lf 138551150149804) (lf 950349690858405902) (lf 138551150149804) (lf 138551150149804)) (node (lf 942183) (lf 8560027918612425900046) (lf 942183) (lf 942183))) (node (node (lf 7379382255801213173892) (lf 3522875) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 33538124849165) (lf 13690830876) (lf 33538124849165) (lf 33538124849165)) (node (lf 110514274869385) (lf 950367284923760682) (lf 110514274869385) (lf 110514274869385)) (node (lf 1925291) (lf 8781397866791225835556) (lf 1925291) (lf 1925291))) (node (node (lf 1187857) (lf 3457393) (lf 1187857) (lf 1187857)) (node (lf 1466419) (lf 109962706092076) (lf 1466419) (lf 1466419)) (node (lf 62127843418185) (lf 1153055659991761012) (lf 62127843418185) (lf 62127843418185)) (node (lf 112434676543674628493180980) (lf 855775194034716710) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 10268893319) (lf 1597486) (lf 10268893319) (lf 10268893319)) (node (lf 12819292311) (lf 138552156323916) (lf 12819292311) (lf 12819292311)) (node (lf 1777865) (lf 882780299124572168) (lf 1777865) (lf 1777865)) (node (lf 16980598973) (lf 9445804919216218685488) (lf 16980598973) (lf 16980598973)))) (node (node (node (lf 2483101701) (lf 3195173) (lf 2483101701) (lf 2483101701)) (node (lf 30239321546759) (lf 98966247473176) (lf 30239321546759) (lf 30239321546759)) (node (lf 140200551866527) (lf 950362885400789012) (lf 140200551866527) (lf 140200551866527)) (node (lf 1990819) (lf 8781496933888400261134) (lf 1990819) (lf 1990819))) (node (node (lf 13624270987) (lf 3424585) (lf 13624270987) (lf 13624270987)) (node (lf 12684992677) (lf 138546787516444) (lf 12684992677) (lf 12684992677)) (node (lf 13758980235) (lf 1071972721602969648) (lf 13758980235) (lf 13758980235)) (node (lf 138554170245292) (lf 801730898994544676) (lf 138554170245292) (lf 138554170245292))) (node (node (lf 44533509398541) (lf 3506557) (lf 44533509398541) (lf 44533509398541)) (node (lf 8929061901273753084066) (lf 14227767342) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 102762089264516544363790356) (lf 6272631650169745866760) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (node (lf 8523800631) (lf 8781442906086034505770) (lf 8523800631) (lf 8523800631))) (node (node (lf 14563877001) (lf 15033720928) (lf 14563877001) (lf 14563877001)) (node (lf 33539064422427) (lf 139654889193596) (lf 33539064422427) (lf 33539064422427)) (node (lf 2056415) (lf 7231790286609372577804) (lf 2056415) (lf 2056415)) (node (lf 141304358985919) (lf 882808886426894396) (lf 141304358985919) (lf 141304358985919)))) (node (node (node (lf 13221666949) (lf 3244331) (lf 13221666949) (lf 13221666949)) (node (lf 57727112241161) (lf 98959536488476) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115943859833552900) (lf 1004406082002976804) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 1876133) (lf 8781397857995132813332) (lf 1876133) (lf 1876133))) (node (node (lf 81000834017453136196747268) (lf 3424597) (lf 81000834017453136196747268) (lf 81000834017453136196747268)) (node (lf 61026049810471) (lf 123155906297886) (lf 61026049810471) (lf 61026049810471)) (node (lf 13758980237) (lf 950367286131720252) (lf 13758980237) (lf 13758980237)) (node (lf 131407344877774) (lf 1153011673150914596) (lf 131407344877774) (lf 131407344877774))) (node (node (lf 10134659219) (lf 1008913528579162128) (lf 10134659219) (lf 10134659219)) (node (lf 11363716799950764785684) (lf 12080513076) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 974919) (lf 8781397851398063046664) (lf 974919) (lf 974919)) (node (lf 2105589) (lf 1153014971685797930) (lf 2105589) (lf 2105589))) (node (node (lf 4093878293) (lf 684626310882066448) (lf 4093878293) (lf 4093878293)) (node (lf 105015911211163) (lf 1004392885984198664) (lf 105015911211163) (lf 105015911211163)) (node (lf 6241755165) (lf 6494019602851450667020) (lf 6241755165) (lf 6241755165)) (node (lf 141304359002337) (lf 1153025966802075710) (lf 141304359002337) (lf 141304359002337)))) (node (node (node (lf 1122313) (lf 3162419) (lf 1122313) (lf 1122313)) (node (lf 129204227498123) (lf 918828887084204060) (lf 129204227498123) (lf 129204227498123)) (node (lf 15503794375) (lf 950362886608748582) (lf 15503794375) (lf 15503794375)) (node (lf 15503777959) (lf 9445579723841686962196) (lf 15503777959) (lf 15503777959))) (node (node (lf 43433863553039) (lf 3514795) (lf 43433863553039) (lf 43433863553039)) (node (lf 62125695688745) (lf 12482723880) (lf 62125695688745) (lf 62125695688745)) (node (lf 131405532684431) (lf 1153037516237963332) (lf 131405532684431) (lf 131405532684431)) (node (lf 13577380161132323012656) (lf 8560081975002093977638) (lf 13577380161132323012656) (lf 13577380161132323012656))) (node (node (lf 117108257235091) (lf 123158389325852) (lf 117108257235091) (lf 117108257235091)) (node (lf 134702859460757) (lf 116560715481146) (lf 134702859460757) (lf 134702859460757)) (node (lf 2023575) (lf 8781442887394336833544) (lf 2023575) (lf 2023575)) (node (lf 17114816755) (lf 855780691592855600) (lf 17114816755) (lf 17114816755))) (node (node (lf 2080612369) (lf 9664053264) (lf 2080612369) (lf 2080612369)) (node (lf 68723570860061) (lf 950349690724188172) (lf 68723570860061) (lf 68723570860061)) (node (lf 1826975) (lf 8560136003903971360780) (lf 1826975) (lf 1826975)) (node (lf 3178761) (lf 9445831974898843418734) (lf 3178761) (lf 3178761))))) (node (node (node (node (lf 1138823) (lf 3375389) (lf 1138823) (lf 1138823)) (node (lf 88255274414894044227608610) (lf 918817891967795224) (lf 88255274414894044227608610) (lf 88255274414894044227608610)) (node (lf 69823216705591) (lf 950362884998135822) (lf 69823216705591) (lf 69823216705591)) (node (lf 1925349) (lf 8560054940210190172174) (lf 1925349) (lf 1925349))) (node (node (lf 900803498022609028) (lf 3309885) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318390292621) (lf 917532) (lf 97318390292621) (lf 97318390292621)) (node (lf 128106595131529) (lf 1098994318964588586) (lf 128106595131529) (lf 128106595131529)) (node (lf 16846250155) (lf 765702101975515172) (lf 16846250155) (lf 16846250155))) (node (node (lf 44531361898509) (lf 3228021) (lf 44531361898509) (lf 44531361898509)) (node (lf 92487031319406406334308386) (lf 123156845821996) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 62128917192777) (lf 6936606350433440595976) (lf 62128917192777) (lf 62128917192777)) (node (lf 16443662517) (lf 1071947978161913894) (lf 16443662517) (lf 16443662517))) (node (node (lf 10671546503) (lf 12215148598) (lf 10671546503) (lf 10671546503)) (node (lf 100617327796375) (lf 13825343566) (lf 100617327796375) (lf 100617327796375)) (node (lf 1007709) (lf 1098953083654373384) (lf 1007709) (lf 1007709)) (node (lf 141304224522429) (lf 8560136024794692288562) (lf 141304224522429) (lf 141304224522429)))) (node (node (node (lf 4630618117) (lf 3326245) (lf 4630618117) (lf 4630618117)) (node (lf 88859811120682653817520134) (lf 112160387203096) (lf 88859811120682653817520134) (lf 88859811120682653817520134)) (node (lf 1144019321196298398) (lf 1071972719723921428) (lf 1144019321196298398) (lf 1144019321196298398)) (node (lf 7852597349) (lf 1071934784022380558) (lf 7852597349) (lf 7852597349))) (node (node (lf 1155085) (lf 3440973) (lf 1155085) (lf 1155085)) (node (lf 26941189349415) (lf 10603528222) (lf 26941189349415) (lf 26941189349415)) (node (lf 1679437) (lf 950362887414054962) (lf 1679437) (lf 1679437)) (node (lf 69826572574827) (lf 7231970443788607258660) (lf 69826572574827) (lf 69826572574827))) (node (node (lf 79724190736521) (lf 3408255) (lf 79724190736521) (lf 79724190736521)) (node (lf 1482805) (lf 17046683694) (lf 1482805) (lf 1482805)) (node (lf 134704470204565) (lf 7010501413119470108680) (lf 134704470204565) (lf 134704470204565)) (node (lf 2023607) (lf 9445534699940041080874) (lf 2023607) (lf 2023607))) (node (node (lf 3959660571) (lf 1597552) (lf 3959660571) (lf 3959660571)) (node (lf 94905178124558541550665754) (lf 8265069196502723313736) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 2056395) (lf 6493992581253686394892) (lf 2056395) (lf 2056395)) (node (lf 140204578824383) (lf 1071960072789819452) (lf 140204578824383) (lf 140204578824383)))) (node (node (node (lf 1006706695) (lf 3391789) (lf 1006706695) (lf 1006706695)) (node (lf 57727649128457) (lf 109955994943516) (lf 57727649128457) (lf 57727649128457)) (node (lf 125908377215173) (lf 1044951123033391140) (lf 125908377215173) (lf 125908377215173)) (node (lf 1892455) (lf 6936768486617095995412) (lf 1892455) (lf 1892455))) (node (node (lf 112711552835723) (lf 3359063) (lf 112711552835723) (lf 112711552835723)) (node (lf 34637770711055) (lf 11543085096) (lf 34637770711055) (lf 34637770711055)) (node (lf 990904631520952460) (lf 1071972722408276028) (lf 990904631520952460) (lf 990904631520952460)) (node (lf 62129856913489) (lf 9445804912619148918820) (lf 62129856913489) (lf 62129856913489))) (node (node (lf 12013756563) (lf 10939990040) (lf 12013756563) (lf 12013756563)) (node (lf 12148170901) (lf 102266795671606) (lf 12148170901) (lf 12148170901)) (node (lf 1777875) (lf 7010528434717234380808) (lf 1777875) (lf 1777875)) (node (lf 2105577) (lf 6936777509209513541680) (lf 2105577) (lf 2105577))) (node (node (lf 1302559) (lf 819734300642738192) (lf 1302559) (lf 1302559)) (node (lf 7010609527555859234970) (lf 950357387037261832) (lf 7010609527555859234970) (lf 7010609527555859234970)) (node (lf 16980386013) (lf 8781415867995595816972) (lf 16980386013) (lf 16980386013)) (node (lf 3162371) (lf 1071964470836330564) (lf 3162371) (lf 3162371)))) (node (node (node (lf 40134926082057) (lf 3375413) (lf 40134926082057) (lf 40134926082057)) (node (lf 8633913990596238000266) (lf 376860) (lf 8633913990596238000266) (lf 8633913990596238000266)) (node (lf 8486430125394151096454) (lf 116009617457190) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 13282160193960349040680) (lf 1098959680724140052) (lf 13282160193960349040680) (lf 13282160193960349040680))) (node (node (lf 113809185431691) (lf 3211625) (lf 113809185431691) (lf 113809185431691)) (node (lf 62125695672337) (lf 14227767336) (lf 62125695672337) (lf 62125695672337)) (node (lf 1071978770998018190) (lf 127550328922192) (lf 1071978770998018190) (lf 1071978770998018190)) (node (lf 7852679219) (lf 6936777503711955402790) (lf 7852679219) (lf 7852679219))) (node (node (lf 117110136283269) (lf 10940039198) (lf 117110136283269) (lf 117110136283269)) (node (lf 34638307680295) (lf 139650460008506) (lf 34638307680295) (lf 34638307680295)) (node (lf 5973385289) (lf 8560090965708674318344) (lf 5973385289) (lf 5973385289)) (node (lf 16846250171) (lf 882802289357127728) (lf 16846250171) (lf 16846250171))) (node (node (lf 6509813777) (lf 102264245534736) (lf 6509813777) (lf 6509813777)) (node (lf 68723570745373) (lf 1004396184787566604) (lf 68723570745373) (lf 68723570745373)) (node (lf 8657838161) (lf 9445588726642895208460) (lf 8657838161) (lf 8657838161)) (lf 3326217)))) (node (node (node (node (lf 1204363) (lf 3490077) (lf 1204363) (lf 1204363)) (node (lf 99517413499013) (lf 711652306692849688) (lf 99517413499013) (lf 99517413499013)) (node (lf 34638307647519) (lf 1071972719321268238) (lf 34638307647519) (lf 34638307647519)) (node (lf 1925351) (lf 792711605111881742) (lf 1925351) (lf 1925351))) (node (node (lf 2885787659) (lf 3547567) (lf 2885787659) (lf 2885787659)) (node (lf 11611234469) (lf 954873077803057180) (lf 11611234469) (lf 11611234469)) (node (lf 1044945627757707400) (lf 1004406082808283184) (lf 1044945627757707400) (lf 1044945627757707400)) (node (lf 15772262573) (lf 6936768495413189017636) (lf 15772262573) (lf 15772262573))) (node (node (lf 3288473615) (lf 3449251) (lf 3288473615) (lf 3288473615)) (node (lf 100617462112403) (lf 918828889500385324) (lf 100617462112403) (lf 100617462112403)) (node (lf 101553901283135817486237712) (lf 6493893499862860808200) (lf 101553901283135817486237712) (lf 101553901283135817486237712)) (node (lf 16980549813) (lf 9003056034351061729318) (lf 16980549813) (lf 16980549813))) (node (node (lf 1253401) (lf 13423108168) (lf 1253401) (lf 1253401)) (node (lf 1499289) (lf 14227996756) (lf 1499289) (lf 1499289)) (node (lf 1007643) (lf 9445777875628221857800) (lf 1007643) (lf 1007643)) (node (lf 9445872513900345000124) (lf 9445588747533616136242) (lf 9445872513900345000124) (lf 9445872513900345000124)))) (node (node (node (lf 9463472261) (lf 3309863) (lf 9463472261) (lf 9463472261)) (node (lf 126455045701766) (lf 10201464856) (lf 126455045701766) (lf 126455045701766)) (node (lf 565315) (lf 950350791846445092) (lf 565315) (lf 565315)) (node (lf 7852564517) (lf 738671708118220820) (lf 7852564517) (lf 7852564517))) (node (node (lf 24740957921293) (lf 3408207) (lf 24740957921293) (lf 24740957921293)) (node (lf 34637904994343) (lf 10603577374) (lf 34637904994343) (lf 34637904994343)) (node (lf 12249052440094493458500) (lf 116010422763570) (lf 12249052440094493458500) (lf 12249052440094493458500)) (node (lf 62129856700463) (lf 9002857874867945439268) (lf 62129856700463) (lf 62129856700463))) (node (node (lf 792713258540826760) (lf 3539327) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 29140480991253) (lf 1144030862041055278) (lf 29140480991253) (lf 29140480991253)) (node (lf 9002984002601856041108) (lf 9445471630853560107016) (lf 9002984002601856041108) (lf 9002984002601856041108)) (node (lf 17114783927) (lf 8781496949281563050026) (lf 17114783927) (lf 17114783927))) (node (node (lf 12550660251) (lf 17047249022) (lf 12550660251) (lf 12550660251)) (node (lf 105016045559963) (lf 954876378217087054) (lf 105016045559963) (lf 105016045559963)) (node (lf 6510321749) (lf 8560027917512914272268) (lf 6510321749) (lf 6510321749)) (node (lf 9445881518900173848766) (lf 9003056046445689634876) (lf 9445881518900173848766) (lf 9445881518900173848766)))) (node (node (node (lf 10134560903) (lf 3440943) (lf 10134560903) (lf 10134560903)) (node (lf 32438747504683) (lf 123151745089564) (lf 32438747504683) (lf 32438747504683)) (node (lf 8412670172896167502018) (lf 1099000915631702052) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040927463) (lf 9445525680646158417940) (lf 16040927463) (lf 16040927463))) (node (node (lf 112711552835717) (lf 3391835) (lf 112711552835717) (lf 112711552835717)) (node (lf 91277957943850287122169894) (lf 376872) (lf 91277957943850287122169894) (lf 91277957943850287122169894)) (node (lf 100949364644900102929465414) (lf 1153037515701092412) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 62129856716849) (lf 6936741474914936373286) (lf 62129856716849) (lf 62129856716849))) (node (node (lf 46731190542357) (lf 107214866432028) (lf 46731190542357) (lf 46731190542357)) (node (lf 134702322573477) (lf 116560447045686) (lf 134702322573477) (lf 134702322573477)) (node (lf 1728711) (lf 8781415865796572561416) (lf 1728711) (lf 1728711)) (node (lf 2056315) (lf 7010609521500759752752) (lf 2056315) (lf 2056315))) (node (node (lf 105014032031887) (lf 79172353622032) (lf 105014032031887) (lf 105014032031887)) (node (lf 9224218816401005428890) (lf 122604673957896) (lf 9224218816401005428890) (lf 9224218816401005428890)) (node (lf 1135030266232471756) (lf 792710505600253964) (lf 1135030266232471756) (lf 1135030266232471756)) (node (lf 3227907) (lf 9445804930211334963268) (lf 3227907) (lf 3227907)))) (node (node (node (lf 84122371432583) (lf 3424567) (lf 84122371432583) (lf 84122371432583)) (node (lf 33538393350187) (lf 837768490630152220) (lf 33538393350187) (lf 33538393350187)) (node (lf 44535120437257) (lf 1153037514224697382) (lf 44535120437257) (lf 44535120437257)) (node (lf 15638257865) (lf 9445831925420820168724) (lf 15638257865) (lf 15638257865))) (node (node (lf 113810124955787) (lf 3162479) (lf 113810124955787) (lf 113810124955787)) (node (lf 91882494582086001678942224) (lf 17046683688) (lf 91882494582086001678942224) (lf 91882494582086001678942224)) (node (lf 62127843434573) (lf 140752454680656) (lf 62127843434573) (lf 62127843434573)) (node (lf 16846315699) (lf 9445534697741017825318) (lf 16846315699) (lf 16846315699))) (node (node (lf 7822230218758660702340) (lf 1335336) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 11437512784544503578646) (lf 123158724870216) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 5973286937) (lf 8560136001704948105224) (lf 5973286937) (lf 5973286937)) (node (lf 68727329235005) (lf 9445615768031868780592) (lf 68727329235005) (lf 68727329235005))) (node (node (lf 6509764625) (lf 116557896908816) (lf 6509764625) (lf 6509764625)) (node (lf 11658900734476825231388) (lf 950362884863918092) (lf 11658900734476825231388) (lf 11658900734476825231388)) (node (lf 1153045214564942040) (lf 1044912086343876620) (lf 1153045214564942040) (lf 1153045214564942040)) (lf 3260685))))))
set_option maxRecDepth 524288 in
private def p35784 : Prog := (q (q (q (q (q (ReplayFast.packedGroup 6 0x18ec82f50a58fb234e4124905e8e87160c2b843978fb234e431f83471fe235f412282ab1ad5090641687d91a7200d45ee8bdf041642946c98665214e35d41cb83370ea2365c1a58d2b070e09047f9806b00da1bf43ad8570872f199410587d91a7208045ee8bdf043a18d431f86411b2e363c3418743091a0e5c0358240a14f42946c9882d0fb234e401a82012152087431f90a6a15342946c987d91a720d04853c7511b2d429641687d91a7200d4100863b1fe208741298d6b0556427a851c06d048142863378570a01b013c806509f866e082c3ec8d391afa362c19c83471aea365c1c386fb1fe523e648e88f8a13b1a24355509b838607040145099840a0ea481f5097840a20e44258235000a099284ac12b1a311fee49187faa12717743cf509182560bea847c6270d991f5e3eb800aa11b045417d508b9072248443382fa8fb71f6c00550898df6365a83fc64f0d55419e48e8892a0cb078408150618f3a1e3c0544301a09a0c02824c52b0a5a363c81bc441204f134c233486f887e18f4296844e8fcb203448e87fc8fc3160c29e47dd89a2132c2de47d9a04e35ac10487d904f6193c11382250092346414683631af91f6632790711afa419c6cb9049002200ac0248d1900a2363c0268d2b0fc21de40e987dd04121f6437a86f71aea0d541998225074a0a7c1fc8d5b20ca41fa3ecd049009a34ac8338d9700a2363c29690711afa012468c81d30056003c3ee87e5043e0d546ba8207029a05ac40587d910de0c6c1d590371ab51f968388d7d20ce365c824802b009234640288d8f009a34ac3f087790a5a074c3ee8209044a0a7c6ad9065040a41fc8308d870fca35d40a683ab02d60c6c4059085924221ba830c3a907f11f968248011053e41946ad8209070a0cb41d290608fc3074c3ee90271ad60ffc2968893112a1f843f2880d0ffe05ac004908092371c3c0b587e9123541268428d2b20e235f48338d970fba0824327822704520a7c1aa8d5b20ca35d410283ab0dee053418d9049210f21cc48e884ea10b08241b4864f04512b6656c86af0bb21502841c1d107f1420609580c6a0ff027c1028891112a1f643f2884b0ffe09940678685096e1aa283ec44108cd41ee0368570a0f3197c3415077887e113c3879075914e41ce4828918a0e30d8c3278209055e0892837c067047d41b63fd906b924621a2833d067053e41a6329820920d140de10483a5206d419e329820920ce41a61b58224a0cf356c3298209055e35f483383a5075635d41af9029002208a2833c36b20cd41966ad90271ad6406c15d906500ce348a833c2b11a320abc6be8d5b040a194c3ee8209045200340268d2b207e41966ad90271ad6082480d82bd047e19ac6ca5061856234641578d7d009a34ac102903f0fbb082419b90610fba0e94832864f045200448338d9720520a7c1578d751ab60eac6be5067866e08243278229009a34ac8328349055e35f2832c337208b08248225063924220e2830c2051ab60cdc827c2090c9e0a7c11250458c9e08923eec337204e35ac104864f044a08a4157829f002200540268d7d1ab634ac1a4833b1b2e35d437d833106ea413c1c390491a9621343ee883b208a093482fc7511b2541768198266a0b708240288655045120f63f0883ca0b3110c03484ef0cd211da6c8cd911ab5415e35490558d16414e34685bca093409c8248d6aa0a31a24366504f9ab635ac80d82b9072a361a826c8391242219a825c3c3206d412682382b11a31411e04f828104c1411611986570cba18cc821c6891b29409e1549026a08320ec411c92310990c560a6831485af0b2c6ad82d905ae208a81fc1d3013e0a1c1fc82612066224281ed0330ff140ee22080510caa118a81cc44100a2195423250378d1e09da81ac5850a7d1fa63f48810a06724844255031907621c64918870a05f081c003805506320dd4120502d91ca2002815c7fd114b247445250298df60cca813c2092046363c812800f005601240268d191a56193c112833706aa0dac1b18d751b2e35f4103814d0dee14b40e9816b10161f64437831b074a0eac1388d5aa04b08243278226a04708240288655044d408602480e09cd724744184e418d3202cc13b4d91878635f247ac7e111ea184a411cd231b2a02b434a82748d67174c2c085fc8d5f1abc30b86b2821724d441141098212005c0854d8b9a7235f41a28d2a9adf35bc72083491d7535be1a3834b1cd5357e21f803d089e112c6af847d0a5a34aa6afcd9708fa36426abcd571abe359c1698d6e9abf0af415c8d8a9aaf354c6af82c71aad407e05985bca03b02b43478278a037352c6b582b71ab540662f485890bf9405e12682451a7540162f590048927029c14b80e0891b124c2468570a02b1a543675013a0161b2a808c7770eea18ca807cffb03d612960de8028893f12942ac849ea01b110429b865108cd402e34986910b7919f649488cc8cf719f4302867aa01324a447447ed8fda2312803c5eb08da12ac279500588da13da801c46d0bd213ca800c5e90baa17ea369c69504f11b46369861f0da13ffe41588ef12793ff60db83e7076d0f6634c85bc87930f24058827687af0f642dd83d68d8b196434386c49ff7064c0dd81ea9ff31a6c35086329fef1a7435186329feb06fc0f240a9814a02a42de4ff382a60cc27f8c2010431) (ReplayFast.packedGroup 6 0xea46ad829703a23462119c7d91a72080441c884b046608e416c8d5b0da636521cbc237038a083c3ec8d3904f60e5c6ad828308cd0e5e13d839708cf10246be43978fb234e414784671a3108de0e2820f0fb234e41a98d7d046e0a3c141877d1a3108de3ec8d3906b2365c31f83571a5600e41a98d7d066e07141078201043a20b4490883910961c3411b8397066a0dd41c283871b0e352c11c877d9ab6119e14b80a704e108e616583a904c60984306800504710e5e3ec8d39040218fc19b8039043a20cc482880f02960e5c0e7816a872f14b46c7864d0022412211bc70d0fb234e410083591b2e18fc19b83571a5600e410e8833120a203c418891d0ffa0d4c6be820f17ba2f7c68c81d3072e352c11b82491b260e7419a8011004e052c0aa816b0a5614b46c784670c8e119424686610c65119e30b877d096e119a11bcd1906ae34ac1a98d7d03a61c343ec8d3904020d646cb863f066e00e410e8831123a1ff40e2820f046e2af413c801f073a0cd255ecd191ab6027c48cc0c71133043c18542379a320d5c69583531afa074c38687d91a7208041ac8d970c7e0cdc01c821d106624144078831123a1ff44168921109620e4342877d096e08dc3478d5b04ca0b3c82142378c52185c3ec8d390072083c10080050012027c0b58d5b0a5614b434a8d8f1b2a119c32e8011046e0dd419a477d819e027c3478d5a8e1b0d646cb833706ae34ac1a98d7d099a071237ac4710051133637a86270c321f6469c82010c7e00e410e8833120a2464418891d0ffa1c2c38687790a5a363c35486ab096e134c14c8d191ab6074c226c09f019d10a63be8d98871710fc296844c838b35ac3ec8d39038a09146a58387041e094c6c986650479085e3218632838b35ac0e28429070e083c10b823b074a0e1c10787d91a72003400b801900ce0cc469183531afa0e2c416882f1242248c4258869099a356c15d80a1215513363ec8d3905120f2c6c382c505f6043c08a90ac842f0e941c3820f17ba2f7c310832b0dfa1bec19182431b2e0034036806b00ce15c469182171ab60f0c1e583d3213e361c0f582c503b22af210bc7d91a7218fc10082bb04fa0284130884f123a20c410b834b1a5606b40bc4429838a0e1c10783970c4208f21cbc20f070e0cd400c823a8463074c56c41c59ad6083c6a581c50582406c16182bf1a4636546c380ad0d2a0f2c13c41c59a9635ac10787d91a7208045ee8bdf08522484416838b1afa0d4c1cb860f043200ac0008003007a00e401a8d8f1a563464220815302f206040d681a70a6a08c430c86ff0dfa02a42b8802908e201a423184cd0b7a0f140e2832d070a07a2118c153041e1f6469c82011fe60ccc1ba83a5078608c46ad883b10460982307c7d9214e34e21cbc20f0fb234e413d828b04fa412c68c438b8fb234e41f182890c1e365c10786fb072e0d643ec8d3904022f745ef864b1132085410c8d8b0c8218ec7f98d8f1b260e2c220804f0a6e123423248998c961f6469c802b007a00e401a8d8f1a5634642208537204d183e100863f068e085a214cd4b1ad6083c3ec8d39040220e4425842915b60cdc1ab835306b234ac6be8d97051222648548d5b21660ea46c3860f0efa36648578d950cba1a1c84b50af8f6a10d2307c7d91a72080401c82151066241448c863f0c1e0994308870a8c1f1f6469c863f0402001404f82351a32183c32d870f1b2614b43218d8f00964122854c68f0fb234e41008d6b1afa0a2401c8215106224743fe90951a32074c56c8d23015a09e284ac0a7054609da56cc09b022a031a44cc7d91a7208046b582891a5600e410a8831123a224c6cb8d4b17ba0e948598d5b0d1e42bc3268d8f07f20fec29681d30ef234641518ad8885322644258839041e1f6469c820106ea42a41c282310cae183432e8d87000a016c6ca8d23212a09946ad8695015a09e41d284290f421b3284ac20f0fb234e413d828b051209f468c8d7d2097356c053904a95b7352c6b5820f0fb234e456d832d0662186431386fb1b2e42c43ec8d390c7e0e9410090b31ab60f0c6be8347042e20bc4188923123a21a444982fb07f61de435582a3212942ce425883904c609843068005046942be1d283f907f6074c3bc86ab0546346256dc84b1ad6083c3ec8d390402007c00880270296055c0a98d2b00722b6c857832f0c32189c37a86ff0df6365c31f834b043620cc482880f216642d413b90b9054235f285cc7d91a720d2c01c8bdd17be0a8c68c81d302d614ac29690b79b1e1f7423350b58fb234e401c8201069618fc10d8833120a2464407884b1ab6098c132809f1a322c0c1598d7d20921c3c1f7816aa1671f6469c827b04fa09dc6ad50af8fb234e485790b1851209f46c850af874a1f6469c8d2b007208041318d5b078635f46c582151062247444981cf07f12b6e3ec8d3902a634ac01c8011003e212c41c8d4b1ad60804303860d046a001456d83a52156356c1e18d7d1b160a2410d882f1062248c48e886911260bec1fc810f03a642b668c82a301c142ae100827d04c12b6e3ec8d3902a634ac107832f0df6365c1a58adaa1531f6469c820106ea0e1c6a582450465090641687d91a7200d41008241043a429e31f863b214b417c6cb439786b20e240aa8330848309046a5882d0fb234e401a87d91a720e5c6cb90a51fe2)) (q (ReplayFast.packedGroup 6 0x14c2456c8cf0f0a247c495448b8916233449488aca0bf247c467505d885606647fa5053924e412e49489369027233449488129b2b162c6ca50498cbe1eea804d009124d410e2918721201618ca80fc7130e3618ca415c8ef1055206649488189b2b175c3e985fe9b1f1d843c24d8b831a3fd2359c5e90d65357e0de81e4843300f410c4d4b8bb2114429d4d2b8966400a41cc83912421fba5efc6950d992c0e3b98adb8e7e1ef255ec6370ced0e4e105866f214507161058abd072615c433781c4957b082c11e89198e6a42821e4c20d0792407c13a4917808e03a2454c6d905f9205647788149137011c05480e0912b421441648938c861ab2426c1130191212e09c80e090631a3c84a4801a0d620ba385c66b0d9903ae05885bc81cf039c00780ea8c1f419c41844278b1e15c21fec68f04e50f3634382d5014209921e3c66520dd0f0e0328570872f241444a42d983fa284a16bc1ef142509061e681df086508e632f86cc8467174c29e41c580da08fa0a5c0ad04e9039616c814b070e352c1c28d8704660c741ba81c5041e039411c8d5b048209ec56d8d19014e10a2120c2391ab61f646c5829905ae2c0a11cc7d91a7234ac01c8d8b1afa08041418239124220b41fe821c81cb0b646be814b070e352c1c28d8706ea07143ec8d390402039413d8299055a356c68c823912420902072c2d91afa08cc3ec8d3917ba2f7c1e18d8f078e356c1418bdf17ba071411982d90786363c1e38d5b041e052c1c38d4b070a361c16b8d7d06ea0e943ec8d39040208e4490882d01ca0e5c1fecabd0c7e4292072c7d91a720804001803504c2346442684d31246226c07243c78c9a0f4c1ea868f0fba1ab21cbc2d9072d0f0e16c8d7d02960e1c6a583851b0e0dd43ec8d390402190401e83c31ab60a0c1cb882d124208e641c884b04710e5e6be87d9072e34e21e1c20f02960e1c6a5838504661a3c1e18adb1a32029c13a43c39b0e0b5c58243978402087455e83472149039602383c301ca028c1cb43c382720e5e69181d9084d0b660a583871a960e146c38233063a0e940e2820f0c1e0f0c1e383c51ab60b2c1cb87d91a7208045ee8bdf05560b641fe8d19006a1c2c130884f10a624744728831100208641248d930c860c3408780cb096e103c356879d20a50ff6190889285b31f6469c82d91a550e5e0a58233038a0f141e3831d0fb234e45ee8bdf04f62b6c68c8321112634ac1cb8d9706960ff4074804b1b1e14b4207879d0a822d2a449c04701d20ff6830840e846f40cc416414b8fb234e40a582d11b2e18fc11983a5038a083c100889307fa070c1e283d3037e0f346be8d5b1b0e246414182371152087441689211096098404f80a11a32348c156813901c2003408148a98fb234e4015803d006a363c68c84d3055a03a2168c20f06b21bec198423785a20b2c11b8d2300ce352a449c14b0466071410787d91a72080434586ff078e0f543b683311afa356c19b835706b20a0c6958d97007218fc10e8831106a247447287fd1152224c1568d190e16245a449c7d91a72365c31f86ab0d5e193432184b71b1e357c6c943fd829608cc1d281c5041e1f6469c820117ba2f7c1fe84b70fba0c846c78d190c8200f43858adb112607446be835307860eec1558331081e356c31086270dfa1e743ca85bd0f7a0c34255810f0d96032c6ca87f90d0e41726c8c8e511512b6e3ec8d39050a0a3c6c84893874a083c3ec8d390402033c3fe87f9123a2484418884b043a0cdc48c83311afa18841e183bb1ab6361c13082cb047a352a385c099013e356c14c84298d1e09d21fec14b04660e940e287d91a72080456d827b05560a641568d7d07ba356c68c8035013e410c13386850c0e18443438d950e16364c55e8831123a224c214891903a20ff248cc20f0fb234e419b834721120cc2214c7790d52185432586cd1b2e1ed421449178fb234e401a891903891c2e3ec8d39006a071432181d106161aa408787790ea2031c6cb87fd068e247448b870aa0871f6469c8035038a35f442988e5100224660e88918a04f418c416501b83a2031a55ec7d91a7218ec1008abc95b70c1c0e24abd843a086484f84669023186431386ac829708cc3ec8d3917ba2f7c00f801102ae052c13d88111afa0f0c1e38d5b050a133468c481184f608cc3ec8d3917ba2f7c14782831a32356c1ea84cd81d20c8626784d50b79052e3ec8d3902a634ac01c823306560c840ab814b004e00441d2820117ba2f7c2668d7d1b16073c55e8d970c9620443bc876d07fa224c48e8831101a08740b586410a5642da408c7d91a7200e4100872b0ea214ac6c9816b0c76204410e88e510692af63ec8d390072080431f821d1066241440781650efb067c1d1470d88de128a266c7d91a72054c6958233064200640e2820f07860eec6ad8d87046e0b6616c834b072e365a233c2491a950e5e155879b081d0b661558b02846f0b2c11d8d4a8467071411b823305b235f2119c1c50fb234e411b820f04660cbc37d8d97065a054c695834b072e1332119c237038a08cc16cc2ab081108ce1c38d4b070a361c1ba8397046e083c3ec8d391afa0b646cb9029003e054c6958d8b0072417c3ec8d39040218ec32d8249043a08cc490882c85b335f41c28d87072e08dc0e287d91a720d1c5408d7d0fb234e41a38b43160e) (q (ReplayFast.packedGroup 6 0x83c198432d841e0cb2197c20f065d2c6e1078ff283d317bc0f441e38bde078a0f2c5ef03c91ef62f687bc8f7f17b43df4b198b12233258bc42b22012c4e3b391188e731ce48634831841a20c21e3c20b078d2c3e1068e40961b16248004b0b8bde3fea583c18b036107ae2f781ea960b11bc2b844858892121255dcb110051079e2f781e6945300fc04649eb886242824c4c73d2091261e2f5846d0ae10d3e1a789870d662c5a4c3c34f0b0a148c6ca8b1b130e26240fd81fd03e228a44f58abb0bde063458883a1073e2c142078b0716162c3c1fa90d702de05cc01480f9215e078c3a487330e6206fc58e832f161a1f1c8534b058af607ec51481f1157607f44f585e11b2a2c6c2e883a1073e2c1c58583f516321f2c8708b1311ce2c3449a81b70ec60c4444383b708262c1258ac5f71e092c462f7909e91a7111c24e48cf892215c245bc52d19611e163848784869f0d3c45b858f1b2a1abc466c5e921a9180e2f4858f0c050d3e45b8b151b2a2c6c58b85750bc2163c29085d103f607f40f88a2913d62aec2f7818d21ae0e7c0ad8b0b07422c1c1fa87090a622334469892911de24dc43c834f06222c3488a8ff5163a10443b087c7226122de45b85930b1644f245bcb15161e365458d8d8b119e434c45b8b18919f1f0c86948b7916e1f4458e48b7a28617a43b08b110a5f15dc29085d10892451c29788d3119e23bc48f892f116e1e1c0e884c8a28f17440e781cd0f0e13248a2c92f117723bc45d51438bd2143c588c5fd0baa2c423c2c5210ba20fd43c25141a25224ba869c5e90c05362e58b81fb1b15418632486829b1728a458b8b0f1b2a2c6c8a185770a4217440fe81f113d62aec5898b0d07de1d8c1d09141160e1e163c2816320c12c4e0c685ef0bc244546c581bf20ba2c7420881e316161d8407e872f21a62c4a8a1cb1b0f8e2c741d08b0702c645041fa85210aee174429888d311de21e41a781f1157644541cf8b0d06222c2a8a0c70907422c1a89fc0f501f200a289eca2903f62c5a89cc5e91b1544d633986eca23b0d941d150d984124362883c5d720311dae3b587690c6522be48f88aea1cb18cc80f87310eb9208644f8820a1af063404581b0a0970d942044933926a179449987a49eaf17a48724873923a21ca6cad139220e412c2f68f571b2a2c5a7abd04b0ece1f3486b91350bda1ccc56d911d15ae2c6458282ef060e2c2c0c68593161a261c89e808b03620e848588409160e0f9c1888f56a27b2b5c5858b05045a2c641778307161e145c6528eed072615c2825cb1d2272435c586904b163144ee3b285e5082e44c639787a4a0971f241cf83a116162c1c3979137226222268258888a27341ac58b51378eca105c87446018bd2180289ac1f1157543062f7846d21811ca62c3872895b717bc2188adaa26702dc26251318eca17943d2841b160944be06d8028a21f14842974d4f8bde175c6a745398a7242ec22b86ac8bff17a42ff448988d6122286bd06b221d2186488886105c123162c290d68fcf002c47287e68e531ca4462453d8a46176c29e4b038bda2c0a887cb1703e2443a896c591011605240a380a301d2012c023849d225715b40d8510fa0d6443a894c8ef11a5449e2f48d4f8b1a17fa69ecd9b1a7a09246a748bd926a22f2892c76d08061c7c3cf50a58eda100c8525123807e0382214c20d085144862109110a23f4254484510fa21e2aea86bc52321ad445e2a48547070542ee29190ba9a97148c6a5510f962e445c82e910e921f2444487510f962e443c8899106a21f06fc8838ad716162c141168411163a1cbc0c6911f224217842f781fd03c627ac07680fd221e2c4a890cb1d0f922c6288fcad7160a0bbc58c511d83fa27aa88dc76d085e44662f687cd0e661ef288bd115220d1f8629185db0e521f8288ac42f0bda362a86bc71d21ad444e2f78d8aa1c717bc7fa48c58a46176c8714865913e219243fc5e5110621fc477891f118a24e4271859b0f5544461168382a21f1b043d4910d85c2442e49d910992222182883c1fb1451441629190e2a20705dc0b88028a20317bc0cc81bf03d543fe25585bca1fb0fa43c250fb8b5216ac1ed505d8bde4172581c42d160542862d585a3214143e6042807f005143de1db887d21eb24a444450f38ec2422243dc93510f543c623588d7926a235c2aa50ef8e721cf4319453d8b0e14f22fdc5e90b1217ea876c93b1187244446150eb8e52176c3cf50e986223ff2873c5ef085e3fd2872c5d70bfd438e0ba853ca147179421290a2a1c315ec28b85f8a1bf03f480350dd8a4e16f286dc6650d05434e3d2850321a543663248224a1af176c29e42338a4608ca86ac5d50bf9434e84b85f8a1a316ec3cf50cf868e3ad2866c91f10fd432e39a87310c6543263b8876f0c65431e293876f0e0140d62919034a18b0b547b350c38bda1dcc21787c0a18303f427950bf8a46176429e50bd8a4614f285dc4510a7142e625584d6a16f190c35550b58a4614e2476c8ef11d942ce3448892a163054c19650af832e025e2388570812b02540068096a15b175c3cf50ab8cbe42a63218682a14f0c447ce50a5863a0f6a851c6bd0f4d42860cc81e4a13f06f407a81e2910b227c442509791ce425649a8932a113179439784230f4941ae2f48d94a0cf11b425149279252249a830c92b20be) (ReplayFast.packedGroup 6 0x471c0ed51ed91ba24ba749c7710f81373e73587fc9b6b36d48f68e931e4e0a3c6e751ed84fa0a2c1448dd09d270a0c1428dda9b6b36d474f8db7050e3a4a6dad1ed1b6a0a3474a51ed850209fc6dc414f829e06728f5c653045547a6027907ca3cf171c898c4a92261425e3d490970bf1198633186610ae147962df8530a3c7171c26291210a61476e102827d0431183e14182891e610ffe30783fea19f476c8f190cf1f39478e19e83411d81476e76c91db1f8947863978183830617e28efc64f056208aa66ec0fd03c510f62f785ed0879331e224910e99771bec58d4c5f81420aec1304c4b9896337462783411975312e62f8cc7068e312a62fc33d0672317a8eec2a30851476e19c8fa684db09b4319493f910a24fa8ecc82310d124ce8e0849a830724cc473417d830600440be51d7801e023a8eac5772261474e17886bd0de147460568028a39f13cc80a51cd8ec21e128e5c6131141472634a8274a0ff1a3c83f51c7a2b613928e2c0a704e9470e0308a28a383011483e51bf888a16f28dec70921f946ee32f90c8a2af106c8ab50a5837e42928dcc64b236f1a2431950fd8ec643f28dac77307b546ce815844aa363167426251af915620da8d6cf7f0a5a397a8d5c6c90d8e18ca8d4d0bd216a05cc8d3c64d08c546960de80ff03c545de35d8761212a45dc3d380ed082207a28d1c4770ae1244648884c4a34322ec49e519f8ca2117a447c3b7111e24c28cec0a301c1466e3b987c0a33311b427851978b3613128cac4a911b5464e3988700a323012c230518f88d641ba8c6c5bf0aea14342249118a31703ec01451898c9a11928c3c067048546163e6876723071ccc3dd5181864e1c028bfc72f21ad45f632a907ca2f7230c475517989fa41ba8bbd095117a1d8435d87a30a9e13928bac6890d5945ce21881e4a2e3230c49d87a8891711242e3848b221d45be0258462a28345043c0516d8bca061c39787eb127a1e8a8b5c4df21da1e8a8b4c5c902c21c2429851678e7e10c43e05165898a22e440e5163885e45728b0c08f22bf00640bc515d8ee61ef28adc8c31051025e0328096a2b31dac2de51578d7a1e9a8aac7610f45454e2cd87a292431604490515187aa16f28a7c1bf03d50c7e00f8178832b065418f44eda01613b425a514d88da13ca8a5c76b0f3d452625784d689c311ac27051478c961aaa48fc4ad0b79066e0cd891ea287162c466513da1da137a898c449221e12fc890c8b911a14466887867d11d217e2880c7ed122543860c98028a1af1d843d250d583c606fc21a50c7816a00a218fc31f02b142ee3288462a16303b40a050af895613c2853c6bf09c920067f888010605428e0c98158a14319ac121509f814e03a2405c7d7101542660288655045541de3b387baa0df12a426f50498b361e1a823c04f08c5410e25584f2a07f1af421087a8a05f1aec26f50298ec2428a80bc835205a0342535c46d09350d3e1a78a6aa01f017403184f2926b0104022853a9253018c2b8445b88b642d2491c64b0c9a1d742b5849a9243174c2ff491f832a00a248ec4bf09be244645e88b2920f1c5482145398a4614e2482c63d20ed23fe105902e91fb081481f48f38bde403a477c72f22410b5e0f982d691cb0ae484c42198c820862471c5ef215d0ff610583fc913f092c80b4315840e0c5218dc205208d0c661038318862f081c18b4235840e0c6a101c20304690996102826484c308141304267840a099a131c20504c509a61028268889710fc225444f887e113a10ec201043913862f184e08a63148429845338a4214ca2fcc5e10bf11e962f287a483b7179c0ed47a78bca1e9a3d1c5e50f451eae2f287aa89cf178c27344e58bc6139226fc5e309bd138e2f184e28437080410d421584020852447c89f111d212644f884891bb23bc46e47eb91de1faa40fc8ef103d22c647788b08fbf24743ef480d923a20323f9c91d0fe51f6e49187da9147248c451482f924620ba45cc911117121664888858908b24444224555923e1552421c91f1085236649488d8916b24a445a48579252215a46dc93511b5221e49a888690bb24d442e489d913a241a470c89d11f9232644e88c891572274455480991ca20223fac8e50fe9203e482880e8c27248430947d792421f5a46fc92111fd201649088048c2723cc30945a191c2168246ec8e30b41236e46e85a091b3237c2d0455591b215523f5c8db0aa9002e3f5800a8fc71f8c00547df8fbe002a80ec5e121c10e261ac86fb02aa0e241984ffb8b06176485d4ff5831a07923d4c5e50f5126262f689889fe7164486b4d5f8bde357a720c20f216121be01d886e879b08141e6414b841a052a6cac20b20dd362e106901c9aeb083c8144d398cd64052369c20d0da508ae104822a84530824114445f8882117a232c44108c91c06293870082b314a40ac422584120892113c209044d088e10482228487082c1214271841a09c22fec5e90bf908fe105823e847b082c11e423b841608ea2a0c5230a8114ee291853a8a7f148c29f44b5888a12d2230c44108c1118e220846289e717ac2794477888611da13cc20d04f109ce106827284ef083413b4275841a09d227ac5eb09e913c62f584f089ef17ac27b44f98bd613e23e0c5ed0f811eee2f687ba8fb31f6469c4b1d81ca35d2199c20f06650cd610783348663)))) (q (q (ReplayFast.packedGroup 6 0x1ccc2b851a18eca49a2456c709115a14c278ec937124e1e02747c4ff234134f62c085d3216934b66968d3d049e09547474d9b84f20ad26a6c6cd09f134b66cd8f1d048e3b4244fcd2d2642227c74682511a99253e99581f103de253a995c96f03ee250a994c1f112854c9e29284430ea61d142b843cf879e16f2992c4410886022c2c8849ca64334b46b68ea5048e3bba98dd31b0f924c8431953238b0a14ea990c9bf263e17b429287330886164c2b8818d25ed4c7e4ac81fb12cd4c7614c86aca63726cc319531981ee12cc2795317a4f21aa434587baa263173c2bf815f22614c562ba85f8a28317248a08530989f145437747898ba614ea29bc53708c91e0e3c185970f11311e05691c89887311c6278c8b0512310a627c27f189d311e64f8c4705063212989c01701c140de025864d206d4c460fb89d0a5cf0e84973530f8cca1924113800d047d477605391dca387083c10683dea09b016c8264895912a08d25eac13d23852f3e5e78bd4989f09f4627530d802603a2812c04920494c2e3248049044d08de11b928ea6130e34983c66504794c0637b823497e34c045fd8c0105122fc2980d301188e0a34627530584a64c0e1458ad6a5e700d4979530185160a3c64f52ff8c924bf60218226a5f701ec97cc7f510694b461b5879e98b318fc9684be383ee2a525e7cbcf17c6094462c4bcf84a62f3a118c03304614bde4bc81f112cd4b9e2f492e6a5eb00d404d92f3a5720872973d2e725e34bbc54a81f514254bbe0f681f114792f566238bd504aa32b2976c66504854bae0f68a42a5d307c45d452e78bd217bc972cacf149207ec51052ada55a2b52971c41d16ad4b861a98398a5bf08dc10e52dda10e0c6296dc66525b3018412152d7966207c455f52d58bde4b54212841b15894b562f685ef15aa10645bb52d383f629025e7c257179d4b4601a821ca59f19ac11e4897a05a225a966c06704754b2e2118b24a593136c36252c783f629da638cc4f193e091463852c58cca4ada961c061047d4b06030823aa57f199411f52bd82560c0a95dd02715c94ae66e780c6a56f08fc00e8632a56b07c455b52b38846105c56252b1839a031a957c05925354ab620a8b76a55719ac11f52a983fa2b3a082c5eb0bde028c08252a7815a4a9602e810ca5471a1c1324105826e0412950c6d90cb219e2572c05b05b64a6a55acab508462b9294fc65f0bd617b494ec6890d954a6e32e8202a3b302848ec5299975207c454d52978d3e18ca55cc9d113c607b44ed4a27956e287e0f88af893cf02b4369410580ba04124e7c9cf1572287c0ff89e0939f279c0fa81f7139d279e51381f313cd4a561aa83dea5272adc0f88a54a52319ac6ca528f806a08521bec06702190dee1be855306f54a362c78593012506960d2814ea51700dc225902b01914a2613e9287805e3fc2942c06d00ce13ca941c68f0532052a908c6590c764844940c0351fe1476634382bd05fe4764132504d85820bfc8268202a4ff027c15b8264a4fb1634466527b8d821e9a5dec6bf0a12138a071c03f026e038a5dccbb9176a140c5de4bb18a222ec25d9c4ff0a0a2eca5d8c5090a2e2ec25dcc4fd0a1a2ee293cc6890d5149de2c285db0e3a42d28acc5dd22b149d624b8647008a1192939c6430c961d72938c57b0a0617e2937c5c30bf149b651a8ffb146d455e3b29156a4d7019c91852698a121aec93387a30a8e153c2fc917b09bd499e49d893d118623b426f85450bf149962c3808502e606c20c1c57b0a2e060a931c0450c8e125c23152618d1e193c14f86aca49b243c4754d438bb6177483e4d2d9a86094c12682571a59350e92682550492350a926d24d1a61497e755828f1bcd3cb677e8f3d1d7609f47b24efd9dfa09fc1448e989dfb3a941418f2c9aef35dc75d8def05163d926bbcd771bc20a246df4d77851e0a347524d459aee09541248d449aef3bf41238d76a4bb0104049525b827213ca92cc249049a3a7a92bc0432049495675c8ded05163d8a929c04904451c9e2ed87270c9a42d2928c3411cfd493e34a8272a49708b4925524d849e3a0a925c2e71d054926054921501c1491e85a8180a48b011c0c052438b9e03140ea51878cd6461a920c5c10bf148fe2e085110bf148f62e0850d0bf148ee08080ff005148e602580e38146038a91bc04d00a214ea91ac6230c521b3a919c6170d9d48c6121873d0cd61f02917c0c51b8148b62cd84dea34312a435d84c523421e8a915c5810ba6489e85a9227217948a685e90b502a6489e0278178a44b16a42d583dca447003407152219232090a479cb0b243e07ac47985b908ea13ca90fc56d032e13cc90ec4b30051486e2dc81ea9a97160c6a552198a2a03046ef52178b06128a90ac047009614ea89ec6c108d612a489e87aaa27f481c89f84a5a40e07a40f381970949477e02491dea427028c08352118cf2483e4708836a41b1d940c1520b837e079a904c47501f613ca903c1bb03260792902c33d06fd46be8d7844aa14706ec85152038fea23ea900d137111244ea8ffc1bb0b7947f601f80e2a3f713f48fcc4a909c543860cb90e0a05f143c254846b205d44c6287913097831754300452f8a1e14ba59fcbc10d7e2cfa8fbcd8b056947d62c484a2a1e3178c87851f38ec61e1a8f8c4b50b793e4e188841507d23e4a8f7c0f1238f) (ReplayFast.packedGroup 6 0x17048ca547782a205e2a39c5230a4e1caa86ac18d21aa51caa3ac4e509c6153c8a9533b81fa4cec2d385ab09e615b40f15473831a07a2a38c7730f7551be5408b4d03e22b0265dc345068e0ce47238ef319763b92a36c481089551ae1e586d2a8d30a7c1115467865a0cbc00c862104855196087942716fe146c5d2546382c60fc46d645ff8b161f442ff46998d3209d2a30cba30f922e7aa2fcb350f962ccaa2ecb630f962d92a2dcb670f922d8aa2cc39f132d515e340867f219151565bb86bb16e5116e390858508b54d4e27f935289db16e427649238b1e248a8f2c57523c9460639d9180a713132c9c44cc78aee331a9a1c1372685020e2c88082a8a706ec99c538d8d324e32924c5232491479e28291e6a2ef1f148bb51a98bb646a20c1c7c9030544f627d913ca43f064c90f51a18f924682a28c67f0eb9513e38e8ffa90c3281c3e48a0290532184414544d8cfe512e237849aa893407451a54478cea4cd2a22d38705694da63849368a887192c39554418ec21e1aa1fc5290a4e0cc2a1ec55f09e548b63d4854f245950ee52087cb147d50e65a987c9169d50dea1b8baf0f962eb2a1bc7c90f8e2eaaa1ac47309e5506e80586cca7f7506c9fd8b80a837145ca0d54338b0a42faa14c575285150c61448ecea32f14448cb542f8a5a3ddaa16c4af016946fe29291bea8570a1c79854298e064792a13d42713f214745c054278a32145c50148a7901e229aa12c4ab09e943fe2f590fea847117429d542187523caaa0fc4ab23314376319901121b94fee28b93fa9b27364c76482471e2950761f58b70a83714245bd541983e2258aa0bc4730ae150561f89242a8270f8c2029243069d45c635d917120dd3ffe7ff81daa823013c24e53758b824dd2a07cb4907ce2db29aec51126b950361f5834ea8171aec548540982be14c2a03c15f16955016009802502f1500e05480e8a80342f42a0858320754ffe2559208a7fb145c2888b78a7f7140c5cb53f982a64fde02681808a6f013c29b53f58ab213ca8bcc8bd22f14fce2c8817300a54fc6107820b07314fbe92686f0a7db092c95753eb841e08341eb53e98c9a41f29f3d20921354f960f88a8e960f2c1c01453e3a29a2e52888c189083e44429f0c64d0c9642d29efca8927bb07ec51953db83e22a329ecc61f0d554f5e0c481daa7ab14345be53d38c561aaa853c46b214d22b62e488aca7a3114426b43c380d20f0a9e7c05d005109a616a8268a313462426b53cd80fe4d240a253cb8c3600a29e4c63b04394ec611a860904394d36320821c897f12fc9d8878080a7116449a9215246e014a498c81d104222e4498934ca31f13ec8c753c788a2160c37a808109394f1606e8148a78716342fe53c1814605229dfc5cd0f0e166c25f52e388464b8a713cde71ae60444713442d8e7e10b48cd53bd88da4d129ddc4a711b14ee641e87fca26744cc15a53b78d3212d29dac6150d9d08ce2c082328deb110c37a534f8b36131a499c46d0b1224cc9a753b38ff61fc29d8c4470e0634f2456c16111594ebe13e8ec0a75b1d843b18b76a75712a44b553a989fe03c49a9515b89fe03c40ed915b26a54e9e25488bd11b643f62a5906e911f223c87e53a5848611cc33584f8a70718549c144b3896616f26a6c623088618a42228d4ca74711247ea4c3d98ce30f419f8ccaa2fb01448be53a18d1e09e29cfc64d08bd4e761b4939b809a08a29ccc04d04454e5e0a98332a72b1d0439d8ff6a727187431586aca72308ec11e806b123142ee2c0823321761e229c7c19b0ae14e3605982788993082410682b48987130c2ca84c8a717054c1ab8330a713193434686a8a70f193c11453858d1e1aa29c1c61f0d514e0602e808ca6ff0ac43574395872a0cd29bec2a90d5d4dee39f87bea6f30ab435753778c32189c3545375895213f43609373a4ce1ea29b8c68f04e54dbe27e9240a6db03ec0a3518b81ee462a9b5c26b07b94da61f98782a6cf194c11453659e863cc41448e9ca6c717ac2368742a6c316e4279535f84be3cc29aec4fd172d4d6e32691e8a63311b498c4a0b8a1a282a9acc081093d4d5e12f83b88a73160c29c5355926a06c2880c6bf26a6440437753538d7e47e29a8c00d001e040a9a7c58920cd4d368cb87868f4b24244859095116a1e948cbc597232d4d2e22185250ae14d2606980d900512c1e2c3816f160d05660c58158a68f3d847b4852d1cad44ae2ac912aa68b128c24e864720f94d0e02e803f01214d0649b90f5076d25ae29085c711b125a64b4896b00514cfe35d90ed8f5243b48fc4083831e020c0d8533d8b5617f299dc5fd0ab2157427985b903c5331e2e38cc6a56f082c95b52c584164b12934c7c924d147ce2e691f289db169c276448b8aee122a491c64312454c76347931ca5971094965527f850249fa5dccbb117712ece2848bb2a07f1cbc81f53398326078a944c251251140a63e29028a65717b499553158b7e4c5229bc6510a6d069602f81a4a2e706648b950a5885642928b4c57922d10866100821887fb0a641fe53378dfa189c31086cf0dfe1f023c4c5810f1148b635d922d0f4d487627b84f508ea487299ad01d0a2e23ac48786f28e87148c3a153338a0611ac26f53318b7a13b605784ec923b12a448e532f837e17bc3b685dd0b794cb60df81e2a657149422185932643)) (q (ReplayFast.packedGroup 6 0x559649d88c3231d558e38e879e82eb05d429f5561916613128f6d1ed23e5557e0c6843503c944f63978421227951f6218937aa76b1a249da9174a3d748dc8f551c18ca2470283dd07b28f947fe29491feaabb1cdc2b8555b8e5e1d9489b888991121eaa1ecc3d907c155662e4955886c31bec1b05093830e23ba408c769212620428b0c04122c151b6018946c833b0074013819d269555662bb8530a3771ccc95491bb0f79555e2d485feaaab3b9c70d82cd1e4d554e2f692cf272255462d991829df308b477c4ee59db63b9c1d58ee4aa9f0e34967554d809e1182aa5c1ab201a1282aa4ce411dc943de87b837aaa8f06b40d385708e7b08f4967873d20ed3be618884131df1222e44590cd06f5122e03b815f0915204e40981a2aa8b1f0c893520380ae120403d92030cf5550e1dd8353065d55061df83c1064154fe3f98078aa7b191c8b7438b80760e2aa9dc05f03520232980c14d2601212e051884aaa7301148d355378ad61d72a9ac75d0e6e1cc419855338c4e1caa48dc52d0076053437b8343123554c681680caaa47548c663552fa2e616ec8b3552da1c215c288bc8bf118219f486691170a615306a609314a85319f4a14552b90ca231aa94d2710d82239c45e909522a7454c999552782be443aa92c523118a49dc02787dd234d548e46588bd231d5486399915ca28b45143c35151837e16f21e9c3d322a150262e59408aa3f1ccc8b1551d82ee014aa8dc725286554662dd81e2aa2f440c85e51058e4a4412a8ac41b126e43d49ab55138cc21a0aa88c5a50ae1543e34984b4aa1b191c3ae550b8c2a197c395875caa13163c4c353c7aa0e16e42d58d4b27a245240a8947701aa4f1c88155078b7216ac22a80db09ad4e6e2c784a28ca7194c9cd546d8c7251b2a82c1bf0ee610bc1ee501b824a406aa81c5650ab215b42af866109221a0a71acf3d1e0e0b347164e339c663a2c1278d929c67084412a8d929a4738d469184811c653d1e7a384811ab5540632186a8a9ff162c86954fd9f863d0c1678f0ca9f715d48f354f985da521aa7bc2ef0d7e0b82a7acdb5056a0d3aa79d32b137d53c6587868f01d609daa77d03d04c953b62938332a9d706340f142f3869e0bcc57d82f713c90bce17982f5140502be0578106a9d340ac06754e78232044c68a418f831e24a29ecc243035224626d1c61527b1347e68f81251b4553960c8818d0865538e2c28464884f1a0c39b8426a9c304e40f154df837a078aa6ec65f0d124c6a9b5c02921364daaa6dc07f011606a48d154d9a18216c44c354d78c66404438b8323232507169c88391038953560c6932ca9a71aec2858761189e2424a68c8bd212a41bca67c54f0f4553362e883f70f0d532e0208180a993414c8f951ef88d647baa63d00924814d06188934122754d5e0db83eb26ad0ede3b183ef036e0edaa62c91f0c65530e036823e911f1d8c18883e9111d5306a3a88e6a763174c49a90baa5771d843e287a2a5531ccc3df48958c0e184444a821c8e2318f43885075a86e2e945d487c5174d3e6e32384649d6716348694ead84f61ab2388c52d071641d43884e6d89b61b6c5cb4e658aba0e4471d4e61909e39ac43993b09c87187c34142a5854a0d8c1124e3b8726090c035857097c74aec10d47e38cba091482647d78fae1f8c5f189da8fc707bc0f88a008faf292495489e28927005c0078090889f0a7c97f420189260804227834706723992249c4930fae3afc1a18eac8faf0cec1a48eb2892738ec71e833d1c85113e1008e61068239b2100c34b068a0cfc7cd4169802e003c04640bd9ec23adc1228f02817700ec0b440b9827a00fc249400b869614b4100863d087e02ec10e80b900161f8c455880f10de03140b540b9817202f4227816a817714b421f882d106620d43eb880f1b2205ac05d886ea97f1bdc18c54bd8c7e0d2c01c821aa93f00c4a4f807a901302841e680f31012214a91cd23901c61272a5dc5bb03d552e63e28c4ea3c31f1c8f0522da12a22f435d947503b248b2a5bc05d242552d625485d10d761d842f2846b205e45ac45f854d116a249c46c84c503961e1aa59c18f01f2078a8a4c08b0b2217642288d4b27e612740b786f501aa452299fc4ff267d52c651e81fd13a1229e4f881fd169905a60b4844f914e113a482c52d0dee2412a57c76726621eeaa56c385065905960a68164a957091c1288ef4a62328849888a3ca95352a4a558e4506763ad2a55c3450672399aa54cec11cde0cfc7ce54a79b0612047d94b1b88de12821b0c361163552964f782f91665020e00680190302020a8b8c4ff22e1528e1968e4102aa06c2a50c5bf0b821714552549fa5f208625e7d391047a19945e7549d815a09e2774c2ef1dd14f2e10493cb0451526e0218649045152660568270a92f14a42918180a92b52547c686d71f0d525636f86d91fc94d562c3817326a9524e37d832ea923036c0a4548f8372062420a81daa7370dc49cd548d80ae00b4088807aa917112c451883aa4d706fc3b990c3188e0f72918d23124d6065c0f551058b0e4412029c58300a51a5e34b8276a91350fc6645475917a4254a3a5487845a0b82a42c017047d520e01981d3018d4d9e1b59366a903094c940547f80b60b041014b558a5a0d2c5aa547d9232468aa3dc72f0705202e34b827282cf202c0b354798bc6) (q (ReplayFast.packedGroup 6 0x561441b88e1106a1fd431d8c91090601ec02b8059182631a46ca92910cae325436b86788cf72f4c017821b04f60944ac2882d106e20bc83188e110d2324409a867b192a1b7c9f682ff18d20b1c6469309192618ec24192a08cf72f4c648802f04a2561441b88e1236e19ec64951b797a6324409a802f04a2561441a87f50a46197c8db820b002631a402c807b08f211fc7cd8c8ea7db0b0c9f6467b84a21b94241867aab0b086c13d8ff10c7e18ec64b87511925556e32f91b6aa8716942ab85fcaa6704f418654c186ca530210dc307190654cc10d8c972a530d9c8c4421b99060d3c1458bf50436094c1228251192631a45e9870f8cca4b0a10dc70f043541ce2968c288e1f0cdc1a594c11851086e2919037191e54a431f9533043620b4419908520e61c3c3bc955b06a60d94643954318511c3e2919037191e56141a98365190e30a437b852d0e1d56162919037191e556ea608c290a5a2d2aaa1d301074a1032a99cc8905120d3a8dbc5270a4a190c8db55298a4600f401a8c8f2a4f40dc5fa550d8d121b3aa79c52d192d534e02b811b00f553060239496a3131e6ca6044618b62148c2d2918908c14f3e01f85250a52028c9e751418af24502a60c64b28e52ed630a86170d99146628c851d176952ee2d384f089d717ac2af84eb0b7952065c18449174151d6017821525f201f2820c479234d098e34382cf04c50f4634382cf255e410413243cf87a20f3aa11c02d025201eaa04c15302f54f4651e93b7940207e454a53b188fa46ba8dac1bf2369467e22f919f2a194e9e8d5918487ff0ffc10e47118f8a534a01dc03b0e21202616a8808801700e4005526b885e49aa482c343120946be01e91ae932304cc4c8491b8c7a246a9bac4172ab54dce2bc9526a6df16049d8536d81024db2994c28b290141fe14f907ea6030d0c98053258d1242da991c3852a854c7e2bc9408871718f41c54d4d9a9a0052276c5b109d94bc60219366854f0a9c985502585624092972c0b3276d1a66059869888b7176422d51e78bc64e9a880c4ff220147562bb91e6a353161c8d451bd8b8e47522e4c5c9237949a62ec93d0a46b1bc49269314887b10f471d5217831a499489f5181807e46723bac775230146be32091af043147be03092aaa3db01341b48222a3c3012c81b84d3242e469a1adc35b078a055c6ba51ad88b211542ef517b867e0d0c76c51538bb2508a840d1ad1f213c5678a90811d4609347645081849209147c04f159e2a3bb41298e8a9d3717bc2de856303c9399630b9532939308340078023015a12924ddc00f04ed269ea4c8271037a079a4d1c5630b79264609881251bbd262e7f8860528fd25d60e6908088ef11e423b496ba5e24b923c2c5750f0918c62ad90768a773fbc3188fde86e342d41b8853a92ab1104221849a92a7176c8df46318a5a39f2260d0c30ade439a0e4d18f117e22d42e784a90bc61124a91896b0392130200ac0150b7e26ca311c8cd0d51005697b8015137647844df4015802a26ea013c56f1cc9005600a92f71346269c013862d0c62186c2f886290c462682013c4fd0b8212a44a989750e5e4dcc013895492eb009c82e898a92a7104401384fd0b82482c889895301da15f42fc88e728ea255635d8990804f13f42e086c1004e1d844e493752a521044210920b01da51d4a6088e712ea4dbc2c7857d2b0a444c4aa49c989fa17042a3854f12bf17e48bd906e928b03b4a6a494181da51d2281c8e72629009e2e084a924ce53443d188e70a8e17e200ec5c109521d849344015804e005400e93291289007628180150046007474d894092931cbc4e44503802a140c4af81fd1291272635d9152802b00544ddc5031339122633a8488931f17649914015a5ee269c2228525265e47844dd905d1332259c4df898f0e5e17c400a952903f627244ac51e18e6648d486149bb93761f1c4df4e9b820e535274bc1fd13fd273611682e71db5270e79f8f2f05123a6a4e0cf3b1e560a2474b49b7a47e45ec8c749ab8ec6178c25491ec92df25bc4a6497b8d7e47ba4b7c95903f2259a4aec431033207a24a1c43115b60664a5d45038a0616fc98f89b2928325040fd8942929f253c4bd894503fa2572281c5bf0a0625344d9802783fa259a00ac01512de17442e5802692f30fbc8f949758882270493b89c2802b170c00a45038b7e269c4e489b3088225d44dd92770c5218b431886230c36259c2819095134225e42c99585031a266489d94f28a0726cc28189ab0c5218b431886230c36239c98a89a1a63626da4bac9b3264a26842bd850312ea259a4bcc1f112f1272699289a092eb170c3b1859303e225e4ac2818d133253cc20b91e08b7f162c2df88cd134516fe25b86290c3641ac35440158b8a16fc00a49698eca1aec3d340278882273493b89c8802b110400a8027004600744b4927712e9562e2188b12a37f1db48df55898b0a1c9429f55879606458c0ce51bf8bde06fc8df41758b0e05d2ac2c7370bde06649a555838b6616bc2b8558181b6021c0a4414b8d1e052a14ac29504e155fe5cd86bf166d4ba69748ad4aafb176c85a557b8c6e12041c555798bc612a446d9560aaef4d9c3ae55759aca55ce08f8d20a447028c9119212aae334d41258e86aadf177487f556d8d765342ab5c5090d765302ab4c42126e9559e0f185b92181) (ReplayFast.packedGroup 6 0x5941b1816d055e43620b6c039188205941578c93007231040b283630abe155c84c84a12a524e6464b8c2917a600e4620816506c64264647848102da320c12b85230a5a2c020b2c16500724094620416582da320c6448bf5051a05fc01c8c4102ca087c1a741658a4614a4152817b19122fd461481d302fe05b464180391882148c1b58c970cf6323c0b29275192632443728a9682cb148c01c8c41191230a45fa81d302fe0d54643836b192e19ec647917d096e00cc0b68c83051a0cdc5e9812701a21ff440681a102c919ee2968a92854b05b46418c8917ea0a340bf8337007231042b18557033e0a94614803303a60d546438165101e1ffc56c8c13036200cc0b68c830072310410485250a520174014809912e90a960bf803906d231020bfc5b50b66149c294817f07ba0f7c1c2833082ff0a9429480391882148c9fb8bf51912149c2948333190e05fc64683a71852074c19d8a7e82ff149c2948333190e32240b68c83007231040bf82a517ea0e34634867b008601345e98c290496074c19d8a4e8cf700e49c38c4082ff05fc5fa82a58072477c620417f807231040bf8bd300864e1a0bfc0b70a4e14a41998c87191205b401c8c41054a31a40bf867b009a51148f6467b82da320c644828d016e30a40e98a69149e511412b800d25da324a152cc890a4e14a41998c8702fe05b4641824b054a324c03780391882157c2ab905b191e12842408ae8854b00e462085230c920a943a8939d191e2bac8398c96854b00e482d8c40843711e481c416d80723104154816c82ff00e4620833b067a30a43298c9682db00e46209069192e05b401c91ed188105b601c8c410b6a16cc2918c292046323c296816d1926192498590d9054a2fd41aa8c89190e0f7c0e9891b15160fb4539416d985200e46209023191e14b40b685630aae06c42af855702da19cc2508bd3191e120429181a1148905b601c8c4124ae00e41548c40807300e461492c50cf502d6291852902f500e60bf8c930c7619ec10d82110b6a14942948563007205b464b89471826078c05a8c83139e094c08f803f2b0a20b441b906311c22ab4634820b00c200a49a4849313c211e40ec92a1191a553c64a40b58b6a158c4a381e30cf616c42928529061604f4aa18bf5016a07344b5896321f12ab632d947e928f251c647816d192e05fc649867b0b62157c2d285571922126c23e8aad007e2fd426b81cd09762a72556c211043619ec556805d0121251e108821b0cf605b464b8aad007205fc649863b04f6149c2918529008a194483e8c91096e251c10e8337067e0d14a398c871912101419949478cf601140bf8c93106a40b45f1820b18d209245aa894697c719ec5f191b6955b04ec09b89cfaa520ad20b6c03902fe324c31d867b043609ec29185a50aae0d2c10e8835205a36440b6810f139e04dc5fa8c910bfa073455680d1191e12dc552c04527d1273e0b6821b04f600e40bf8c930c760d2c10e88351b22304c4e78aa5191e0e2c23e8c90954b19ec10d85b50b62149429480451f3631a410580612692431a4e7c16d021e086c13d803902fe324c31d834b043a20d4816867b027a2fd404d92b082db086c13d803902fe324c31d834b043a05b46478aa5139e31a41858f9aa36f19ec10d827b0a4a14a402e93cf00522fd404c80ca9f3705fc649867b008a20dc47085231906193423284790fd21b946484b558a4632440969526939f19ec1058c91139e04847cd49cf8a4a14a433d8045041601840148099043609ec0bf8c930c76087441a902d0a46032c5fa80d720fa18544e74aa58cf6011429184b727d1273e33d8061048602341cd89f08fd318ec124865b0cf105b610d827b007205fc649863b0696087441a8d911066203c33d852d10de0e2c23c84b70a4605b44ff417f8cf6086c13d852324ea323c01e8641154a05fc6148751192e14b44ff834b043a20d46c887e910de0e2c25b847902db0254249819f02da03048fe8bf482ff2a9433d852324ea323c320803d043609ec2da85290ac616942ab81ab008205fc04a808d27020cdc23c8061043a324463488351b22112c25d8bf5055a320c2fe81e3048a273a552c67b0a4649d46478641007a086c13d8211021e46dc5fa92c518522a9464482b5068a04ec10e8c13192220d404d84bb2a612a96648867b236e4b146148bf50a4649d464781cd0b62169425d84d716aa2a941b394f2a58b148c29481ab008205ea8dbc67b0436148c29485a50aae00fc2fe8c91056632248db8c29035605ea8dbc67b0a4649d46478641007a086c13d8345039e087441a8d912b1e2ab6296886f071614345564b558cf6148c93a8c8f0ea22d5464b4f9b98262f8e9e7812d17e919ee6488bd30cf6304c08e8057005e2f8c23c8f9b25f656127cdd1b70aae157c5f1849d0c8e086c5e985270a46091c6348665258a08fc006869f20f92f8e10d8c9117a619ec609811d00ae46dc13d8be3191e11fca4f824718d2190c86d4be3a36e1d4464b863f0cf6304c5e9802f0a46191c7cd90db0d06013c634865f1852091c64a834b17c519ee64891b70cf6320c5e9802f078e31a412380592b0a20d43fa958d021e04e403c807b034211e423f8c29191e013c230558f8ea2325aac6c67b0616320a8dbcc93192246dc5e9867b1906086c09482ad17e946de5e9802f04aa))))) (q (q (q (ReplayFast.packedGroup 6 0x81c15a816d0072083410f8245049a088210fc20d043e4c0c110d55b18ad087e19b865b043e0d4c1b38221260a303a110c2610cb651fc41d882f10e24ca46248c5d26020e94927421f989a305c1458215204e51fa103c16d00721a54106839506aa0dac1b182212a9e182465b8cdb185e33546378207029a00cc126865b043e305c04d82c100b651fc41d897d0fb5087e019820d0d2a0e5466a85250a4614a40568c4713ce087c1d280292602015402e8875062e36443fa81272af6086e03d821b199d18260b68039051a182431b8611041a1a541ca8c350cb609346068115209a1b946194637851a0dac1068695072a148c0e986110c6e0a7c5338a73058214b48118c1c8c6f308468082c1049a2932304c2212a9e05b401c836b06aa309c3048611853e311a304c1d3051a18241d2803318fa31b4608930115b240b443a4609853e493a110c36306d60d540b68039041a1a541ca83370b6a16cc2b0856307b6279c11083990c220a3431b8c73184e31b4608803303a60e9c3048ad88c6f0a342d985b507b61b0c31b8c2d053e0e9c1bb8b088d87306c6728231049a4ee4556463783a618dc60a83a706ee2a0a31bc2bf03a600cc1468ad90ffe40b41cb886d07f242341d3824d1981184665b8cdb185e33546668c170c2231ba110c695041a149c292866b0c6608849274611829a0ddc1268aad206252fa1cac5270a4a197c324863284633334618823118350d660e983f8863b0a2c1468c4c86331a2432587910d5505fe9e4821d0c7e34020b6c16d06a605fa15ac0350066309211bc5230abe155c11b42618c7618dc62e4237a7d24e7c02284a282ff0c640b6c23702fe0a0404f825d05ca02dc2938525185a05b465b8cbf025e520c816886d0d120d3c15a8221041218ccaad866b198231b437282b7049a0bfa0b6c0330502027c0b68394846f05fc140809f046e330c1308c2c846f0d54140809f046e309462d82618066184211bc2e5016e0974130833702fe08dc1a982b50502148c1ac831d0d860914129825118de31f463c8bd103a649d4539852d18e91b0e1408ad6846f0a0404f8cc318da31240b28245046d098618e826102fe0a0404f833700661b0c1aa835906a6335c6268cdb02ca18fc96f46c38502027c6618cb702ca213c7358395866e0d8c1b38c4905fa331218ec17f0502027c19b8c2d186e05941aa8359109e309461c8e6b18b10bf631f821c84c305fc140809f0d8619941308c2d186e30d415e81650db240cc43382fd04a60d5461242618502027c19b803311ca074c18e83a5072a05941308853197a40b456c8c150c170e3496643958a4e14a41ca431d87c6097419b85b50b66182c47e83df063a0af415d92cd183d1b0e2da83e302fe097419b85b30d861f9c1d283df063a23f415e82bb0486019c60f439599860e5467347e78502027c1308cc302ca214c8169483024e4b0c5eb46c387c605fc616831984ba0b9405b835529e909862938529070e0cd20bfc17f075616d41f185b304ba0c3c1ef860b0502027c19b8319184e098415e82bb186e4a44606460b8502027c19b81d314a623f417694830c13225c1fc4319866e0a040bf83ab013e0adc130c26110a20a961cb908282ff0a0404f833702fe0ecc1528035063230bc6188367187218fc10e882d105e40cc4348165186e553c6138245056e424218cc2a5006a0a0404f8205066e05343618165109e214c7358873042a087412982450c12182c31f83190fce0dd402a889506ce203a44acc6f25da3352407cd0125da31f2361c2a5101e00d4140809f066e215401a8281013e094c1228c790ea21b0c63e480f854a00d40bf83b30502027c19b880f199a0d9c3618ce8901f0a94aa7880e90ab05b4947480f806a0a0404f833719ae0d9c68386c38c7e08740b6c16d106919ee293852523710a96140809f054a19ec361868702ca213c429902d0502027c10283370a460d8c1b58c2f19b600cc0a6880f199e45f425b80cb025e3342407c6f710e610fc31e87e711ea195c47f46c382fe0ecc1b18ccd2a9e335a33dc2a502fe0ecc1d28281013e31441c684350cf60af415d8c5b230e303a33dd30918ae1e841c6867b259e316a33dc68702ca1b6432c8855113a1b0a152c17f0502027c1528c3f189a30941b3803318ba0e7433d861118b519ee01983b318a20e94140809f0cf60adc93f860d101e23dc44a8c57131a556a44ac24d086a1ed463186e31579203e0198281013e1fec4ba480d849a315a152c17f07660e941b18c2f073a0d8c63780330502027c15286118cf60592152c2b7199a082466b955b19aa093421a87b515c61b8c66f417f8502027c0bf82a50c220d8c1b58c2f18de336c15b9301210e0982308cc3f189a309415b836704c23174427887326010a96140809f066e084401a8611029a0a920bfc17f0502027c19b82a500660534308880d189a213c1b3887326023172406cc5f181e4a440b28c5a8c2322547308266854b0a0404f8337185e30941b38035187218fc10e882d20660a940b28c3682ff05fc1b18c2e82ff0a0404f803302fe05340198281013e0cdc11a861104ce19ee0b68852862f0d8c5ec42a5a0664214133826118be184415b8317046a0dd40a68c0d230e309a0bfc87502db40b44ba4165857a4a8a01cc039188205b4021816506c64e1a0b6c0391882) (ReplayFast.packedGroup 6 0x6347fa859316ae2bbc91087af1e1a08b459346378c6e284c41f8a97101e18dc5098a8105421dcc54483e90ece102c2d4839f150a0c447ce87cb224e2a52407c63714262a04150877315121d9c20585bb0f5e20fc1cf880e907f1dcc3b7839f065d203e5428f931fea29223edd38729e918de2d485ff033e16ec4b59173074510f60b08a92863b45cc4b542a185421d9c54c42a18c6e203c0c685bb054210f43b3877316ea0f9c205880f0fb61dbc3b8875f28fa0cbc5b283111f3220fc2088ffd063a2cd241fc80f058a18da407c6370ece16a44078ba7224e1d9c40787d1174d203e3b3880d83e22b4a322c6470c8a42d23ffc1ed15a518de31b876714811f6e31b87b70ece16ec52087db1fea2b4a3edc7670fb61f9e0f88ba68fb718dc3d687670b52449c520463783f61d9caab8ba68c2349a47fd80dd228d10f63b38b50872b16a42ff85bb22e60d8e1cf896a86b3246421e43359b6a0d3a18ec2311115085e10b8f06858f43e40d842c58b763fd215fc2cd05aa3c22150c7af03c908c616d82cf1c525274799421b9aca093c7b2421784aa3a1a103c52929d905fe6128247184d05b61508359043605b401c817f066a0e520bfc337042e086c15a831d040e085441a902d10660e5c0b6803902fe08c46668d8b074a420a0bfc337042e086c15a831d040e0854419839702fe05b401c82bf058a0b1c61b8cd7183e074c1b142bf82fe15842d987c1057e085c30883750b6a158c96681eb156918461ce8adc857f184419b821704360ad418e8207042a20bc434817f057e31ec63c82c711510afe15f821715bd18463ab8358866b149c29483cb070a0cd21acc2a1066e085c10d82b5063a081c0b680390c220cdc10b821b056a0c741038215105e21a40bf83590fb630da1acc337042e086c15a831d040e0854417886910660e5c0bf8637074a0d6466b87db8dba4af231bc16d00721a3c13c809904360ad419b8217063a21541034611842a20d48168833072e337c61d81d315b2308c1b1c3f9074a362a150c217063a05b41b18038840f086c0bf8c5b040e315c36c8c25042e05b401c8611054231340e98a608c230c7410b8ad6840f086c0bf8c25063a085c0b68039040e199461f8363189a074c62d82c314990d8e1508ad6863b0a2c10d816d007205fc10b827b18b616c42af814b09f2303c164814b181e1844570421b86c6086c10b817f02da00e418e829f15ad0c7613d828d204630bc66b8cd50c9e333c01986d9044e010c0a58bd9182e049c901421fa0da0bfa10dc21b02da00e483f83630b661694968421b82da00e493084b720fe087c332844f042e05fc29187950f220c746378bd9185e335c66d8127005a4fb402c883b107e228c3fa886f04350c760b68039053e085c1468ad6842f05b401c831d0d860c7410b824502da00e431b8c4d0cf70a841a7463782da00e410b8637048a092c5e6852324ea1a3c05b85b10b4a135c1f195010eae16cc2d285258ea21e7a18ec28d04f6085c125824502da00e42918317056a309431b8bcd063a0d4c1b38c4918ba49d4321868f016e16c42d28c530cf624143bc84d70d610c5e92b8316842f085c29287db051a0d8c63747db8a4a05b401c86c3853e0d3a292c2170a4630fc145825304a231e45e8927518ea149425d8c768a4b0cdc61f8c270066190410e88351b2221bc3a88c7c842f05b401c82170cca081e10685270a4a081a33dc4bb18a9184626d8c54842f085c152839d25811826626825319a90a96152825304a22f82152cbcd04ae315a10bc16d0072085c10fc20d0a4e1494347864f0c65085e10b816d0072148c332821f04ae0dac1b18d0119aa0a340e9829f204629cc2968cec843f085c0b68039043e0c5c14681d306d62f9c14f8523204629cc2968bda843f18540b682210071085e0b68039042e087c30a8665186a095c5e5822180860a7c113421f82da00e410b820d0a4e149410f8bcb04ae30d4324868f0c65087e10685250a52010c03094850051085e10685270a4a30941298c350cca081e347821682ff081c0bf8c25043e09141288c2723de2f2a10fc16d0072081c15a817f184a0a2c10f8c0d066e0854419882f072e21a43088c27044218241d28401210630ba10fc20702fe309414582b502da00e419b8c4713ce4a441d28401184e30bc12282a482ff081c0b6803902fe4a4410f820d188e279c200955b039a19ec637421f82fe074c103816d0072083462389e72ab60ad413d83a52522087c33dca550c6f091440643958e9e0dca10fc337043e30fc152c215054a20ca10fd2910d8505fe103821f07c60a340e983950c6e05fc6078c1104a219ac9618bc882ff081c15a816d00722b643fe8e6b041a556c0bf867b0cd61b0e61f825318f105fe19b837302fe30fc1c392ce8c6f0e541468207056a05b401c83370c6e2b643fe87ff1cd60e5c9478c3f0c120e941fc4637866e303c60882150c1220cc1d2839707f10e560b68039040e0ad41068395048a29521cac28d181e2b643fe883d2ab6315c1268aac843f081c15a816d0072087c1ca86370542313231bc27b066e091410a882f10d218441508c168c230b048464395843e081c0b6803905420e52304c66b290a1b4a1cac20d18de19ac33d837304c30e1c11e421f840e05b401c821f044230fc145834e844319aca4291c8843f)) (q (ReplayFast.packedGroup 6 0x4ec5e3802f021e118423c84a3078e4a0c5f9803900b2091c03d87f1105e02d45f681a1297a302ca948bff039e0a0c507407d827204ec5e3802f033e06c4027846108f2128c1e38bf300b2091c03e87f1105e0c1c291852904f6085419b8180819712f42b885230a520a54065804f016a0ad61d08180819704ec0bf81b1019505fe1549022819716949418039013e12dc2fe813b021e0ad40bf83c70946032c4548c25058a30d2454c2b5013e237445482c5850a0b1444548a998aa23940d088a891bb33d40d081cd1436287428b8a14911718ec12a8ff081970ad404f8bcd17962f8414280cb0ffa39ac9e48337068a0d2c5ec918917cd05fe15a85a5250600e404f84b70bfa04ec087817f179a2f2c5e88285039a032c3fe87f91cd640cc4498be511162f8431d82491fe1222eaad865f12da2544a8681f501fa256a0bfc5a502724a0c01c85fd0276043c445817f08c2128c32f950d01fa25aa0bfc2b5250600e404f84b700261154aad88dd00b223dc15a809f186630940bf8c35050a120c06593b3284523de0d081cd1436287450a80c90a2e1ff4719953e91bb309c63b8c7903420734454c4831429222e25b90af111623744548c7b184e23fc0d088f691bb0a1447f8c250342286c50e8509143122a602c82b5013e032c3fe87f90fe640cc4498c5b186e091c0d08078852b12f42b885a50bfa04e409d88dd002600ac02781b1052a2234291917d0276043c9418039013e08dc1e3955b111623fc06388fd0ffa1fe473587f3206622a40d08be511262f42454c52322fa2f2c61288a9184d23fe47281cd179630dc1e88c2691fb286c2888a1c91ef287450886bf1431223613d8306852b15c42d28139097a04ec46e804f0362003c291917d0bfa223454788e5052a0a1401c42958b6a25ac0e681d103ca30bc1de829491cb0734612488da506223246ec523268a1182446c10f0276223401c48a980b2091c03d8ff108f218d422f488d813e148c8be93e9273e4d6c11b8013005611e40d883c72ab6032c3fe87f90fe640cc446889317ca316c44bc059048e01ea449c687059e0992446cbd1184e06840e68a1691172f7462a8cfb07a231da25ec13b0ae2222c5ee8ceb111a04e42d885a509ae127425e8b79090233d409d8bdd027216c42d284d7093a42ac67d83c718ee4a0c01c83d118aa0aa4830861f11250f4604f8247050a0f4244ac1fb00f112f609d857111162f74675888d027216c42d284d7093a17f42919583112a12f45bf92830072148c240844919ea271c1e3955b18ee33ec1678b3a897b12f409d8bdd05ca149c29188970902112499a8cf50f86518432189a929ba1eea44bc89d133e225a44ed3db158d225e09d8bdd01fa2ca45bd86bf19f64ed4a86955b055219ac7198af0912b2e7c2248b80911715c444681390b62169426b813b093a17f4445889d17b6120c67688970a1a13ec2878bc31396225244bc13b17b6120c67681390b62169426b88971719227609d81390b62169426b84bb08fe11f45f08b8d027216c42d284d7112f145c5d989c517762256aad84f0911b04e42d885a509ae04ec24e85fd180a2f1c601847f11172de45bf8511170121d62f685eb0da121463898700901f1a9c55247718272484a3afd45f1661191e2c285708157197c34486cd0f721edc94f86470ebe078431b9351015616f43ee8d4324f11d7e323848d0ae21614232939f26a2077c3ee463780ca4192308ce05024a36622ffc4690b3b163c24e44dd8b3a167c8a284c4882b038c6c142a18f960a821accfad06b23e7218ec31106390ece006915e86b30ecc7a1431d882608b487b42c59b9e032a150c511298e47ca118c6370542203c3b787670ee616ec205831d0bfe555c11887af058a0dd41978f9306b23fd456743598f5e0fbc1888f930f861dc43b385bb0b6e1d7c3c281fd1fea278c5668f9515a2145c2888ac70c222b22162c2310f5e555c18e8637073e16ec5b081f11fea2b0a118d5570bfe0c743b38773081618dc150880f07de08c41cf8b61058a07c456142c5a8b20e7c4cc85930e661dbc3b887670ebe16cc2d485ed031a15c45b1945d0f0a2d7c32286330cc611bc7e08b590cea2bb2118d5570bfe0c742c987330ece1dcc20586370542203c1f7876f0ee216cc2f6837506220cbc20a818d09ba0b143db8f9906b23bdc1188b3289bb164c399818d06223e741ba85bb0f963fd43b887730b6617b43db835910a1105631b82a1101e0fbc3b9876f06ea0cbc3b3840b0bfe0c4465c8cb52aae06dc2e885b70ebe21d40f884151f2643a43db888d1f3220ac46e948f01da137427a8b9490eb1dcc3b7832f1f3a2b3c3e58ad0842f085c6a345ff863a164c3b38773081618dc150880f07de1dc42dd85b30b5217b42ff8b4d28de229c0c691731fea52cc5888b410f5e1edc13c8ae724422c8ca7e822d16290c7643a85bb2aae222c18e8a309117555c43a86370b7625ac0fd917316c121d61ba83a290e324840be486982c6057451d431f801e0c7a42acab903f207bc510485196c22cc41888f9904623bda41fc18d29662aea407c773101e2dca322c5850c89203e3b98b430c6e203c3b985a90bfe07c45b8480f8ee616a440785ff16e1191632287210eb9203e150863707ea0a843e5863703fa07ec3b387730b7616cc2f6840b158a27dc51991732966) (q (ReplayFast.packedGroup 6 0x1db42de88c524ee013c2c2840302e2469c82a93e12196238c01480b306ae29a2393c7cd0ece1ccc2f785230b0a176c38e88c524ee1c9c3cf875d208e0d94246818d197132fe22b853e997b17bc0df876d2a4932e61188cb595b60e8a64fcd752451325e462871d0bba1f343b386a720961e7a64ac69f1b35324e2f780fd18365094334941a992341543554c8f985217f2275c36509d5178e2f19194991b3ed475c82491e09322e2ae856f0eb902be58b80af0ae1322607e94d4990f177485c4c858ae22464a6147f181161d5c3f84c838116180c63ec757093d31ee1168f2298ef39e473e86df1cbd31ce352929698db1cf47864c698c9a127a62fc275001e089a62ec0fd2436430262cca671ed5315e83b869d21dd315670d90c51e4d314e8b1842f0ade453a628c42f037e0f824e2c6d313ce271255dcabb0fad310600c818b234530fe399916312d530de0b195228c4f18843134c35a192460a619c22d2a92391a618c5b503c530a62d581e2984f1d743398258984703bc5de4c218b1e1d7260fd04b060e394a313c6270d9d307607e9424983703f482146f18cea1bc2244c5050911305e3ac8570982b177c9984c138d7e4cca608c5110ddd303e4928786981b4694080802898131cbc99f4bf5895213fc2e786bd0bca06dc8ab876517e9301e217920a97f72f6c5ce497989fe25e435f8bfa980b175c3e78600980313fc8fc44e38dde242448588bd124e41242714bfba3ce24925e2c2451d712efe2c8808b27792cfe9e081468f4b1e946274b3d85e21af421087a50ddd2ce659f8b3d177e1af459c4b3f967e2f125fbc4ff29692cf636086bb16792fd649b893b11b2230c87e4bf38e6649cc98b4be78e5e55a25f2c5b70b720f6a5f1c5a70b6e1e7a5e5c6d71ec9218ea8a915685c30b841cf8bca85c32f6c5e582e11712218ca06818d074a2e7c1a781fd13fe2f9459789c717c6097c1d2833708123cea5f1c3a11695218e1708bcb17122d7c0db86a710c62e843b18be3165d2f9628b850916fa437c5c94be387422d2c18e8af697c316a42db84d697b707c45664bd98c5600a25e3c08b0d05218e1f78ba085c32a4c1708b6e8fdb1f2481f42e197122f240f882e120ba2b32170c3a105c217145af8b2f159a2d2c5ec911517422f1c3f68ba290bf1d842a847ed8ec210848bf8551926e139e493878685c32d7c5978acd22362e8c353834f1d2e1cbc21094d515ee03b407e822d05ce2e4c36082e110c6217c88487ed219a24ec47787ab0aa2166c2734bd987ea2e825ebc54123ba183a5e9c4f900292f4639987c0979b03548974bcb83f628ea5e4ca3b03f62a4a5e3cba10f962e7a5e1c08b0fe12d5697283ce96771d8439781890846422449b8939124e43343c092050f0d16668b5859922d912fe35d87610b9a12a4a6888b3124a12fa4b4c41d12d112262bf8077091113ae2c68460815f01a42af85bd09d602ba594c60d04c92c562f78331065a50fc37f91509613083c104820090d3501c517443d90d210f45094b0196862d441f78a8095d7360c76082551f812ba654681fb14692a0e90484ab15052b8e4d7896303f6255a570ca1524892b762d583de957b29cc7b4827d1e81298671c83491d51294e2919215280527064e08a610506294a530ca611d712aee0d794da95733094624834318b92ad696692c1027d2ab61418f289507003400b80e894ff35941418d5294e70a0c14483451ca50b2679f82c91c2529a63b683de9437111450d4a6794ce3d0c1468dd894cf0a0413f8df494c3270413f8ea294a73cec13e8f628c1f4d9430793af1ed5183e307827f1d55293e221844509e20052522c5592a6d289631987198bb61da438c879e943f3a04741827f1d0d287650e8edf04fa3b9a50ec28905063b6a50dc44309e600522a0c54124be0a241468dc08a8337d4760828b1ed50c7e18f801f001e176c91385410b06469a010c021261928662f193aa942f285c64f8bfb050e321250bca1719160a345fb4a17850209fc6004a15803e00440744a1185823b7a194c62f0e7600a41948700941f004c012818093c300640068180939f143c22484c293971f2491f49c784e252644e2c0b103c525f62ed909923d655f22a0c5db0a8125d613e828b1bb125b67558f31050a379a11cc6890471133600881570999256e6e08eab05023a724a8c04102f1251e18f947723e118c63188f56926754bc94881e892371b445da8932922f190ca8949059242060247fc621211d23f639982310f7923de2ec8585216923962c585fc91bb44ec1f794c891532adc50f8a549073118c29f47f18b22419a2b0c4f109e61ad40768fff0f5512f62dc85ab01b603f426b8045028111860c681b0858b4aec14ad11f0dd109ce3b983e083e748dc111417fa62205fc0ff81f3159d08de13a869904e6070c2de42158152245a0d0c5612016432a0bfd311140207d44f140cba96207ec9e840b5885e46d203ec0ad020d01e62b88139097a032c03c817f17dd01e609c813b178e148c294807d00f2118405a8479094609ec15583c717fe2fcc0bd8059048e2fb40d0834528e901e609c813b178e043c009804f17da068410a8079046d085609c813b178e013c5f681a100263014087845500f2301c2418255144901e69418039005e0f1caad8bf31812016412382cf00f220e495740b58272) (ReplayFast.packedGroup 6 0x249484a902914552d561cf8a428b33402c2cc8eb316a916663ab8b5503de16645b28a0517562bf4211872f24fa2e3c6008b8301162f0c8fa8b9908d245c2600cb6508462eac0eb850f0cea10ec7e545998ba21d842cc89f516c649f45ad8787124a24bc45e9095225233740ec8c0116ba1acc5e18cb8a017290c7598a43175e1d5c5d681ef140e49f4805808b23ea1acc24f935b2255402e93e8b91170a143c3598ba302c614bc2cd91bc99bb435c2a391cd0d662d7a65ccb5f16b2058c6634c018d7630025aaca41146216662e88b3a89bb07bc4fa41938b32064c1e4d06b1699064e1a7859909ba067c8358acf1752402c1d1819903262e7439b86a7171641745b883c9172a2d545bf858f29b12d560ae901b17490f2665c8b308327067c1d181991752176c2c2871d0326489c5b881bb16621a9c5c58cb919ba2e520c9c405037e1db42f785230bb6161446292770e3a0f2429c92272452013c353874903260f7c8d3936316a9406e66388cb212a455c598500b89ba166483593b69b2f1f646cb834116393ffe0fc8a029b37366c35e86bb1659366e5cb86c11665324ea2a8b6c967340446cd478382be39ba2ccc4dd069e1e0c5d38b4d159e2ea43b088ad173a16645c58c9316722d840cc873720ba4d8c5988b71172a32e65fa8ba4992716645c58b4d174e2ea43b088ad173a16142918b7f16722d840cc905d16622dc4205841b19722e543a087d5174a1af48288fc296732cc4210917f12724334495d09315f116665a68ba717521d844568b9d0b0a26cc4d785991ff6114438a944d18e516665d48ba50faa2d345d38761115a2e742ec85850a4617bc4d989af16fe07e4500859916c2066439b905d0ae22cc420586bd1f8619a447f8c728b332e945d4920116e206fc6498b950a0a16623c1c78315822b4c56a8761115a1acc56647838b161e0c5a88b530ba21d840fc89f1267623345a48b47169e13fc35d94d1181d16662bf872f0b311e0e2c5819f02ba1e0c359817d125607e4502933b119a2e645c78bab09fe1aec3688e7492571e0c3b088ad033e05f40ae858b03f227fc99d88cd17262e245cf86d1167213fc73a44bf89fe12fa2ccc6bb08d616623c1cbaf0d662e8c8b4870920be24ac3c144dd89ba41ac51e8acf1f2606345d48b4d24022dc45988421174a1af481f893b22124cb40768ffd95f23e6e17794868a031b0428080ef21d93e6690089f49f270e7c5b04c098e1224c62e88d8e8b93406423694ba89bb13742e4839f147917261cf8a2f126228cc5208a2b148628fc8ab8937124e17247c94931873e417451044dd89ba2e9c5988b6112622ea226ec4dd18123e645618ac515aa48045604f998b1a10d499e8ff4981328cc5178a312402290a59ec72f0a2a030459e44dd89ba2b0c55f8ad315aa24c639785d108421d842a890d689bb3e6489c94d5082203b426e933b24fa30242e88931175a2cdc5cd8b9115fe0bbc88044dda9aa03b489c8411031a13747cd8bab140a2cd45b2903f0d7a24ec88494f915f93e6e89c84110ba224c63b085510ec245fc3d38b250d7a2d8a26ecbad16a62ebc50385d124fa2e4428a80c109ba24c40ea815b02c62e8c2e99355203242ea7ccca41145e28ac5188a430ba21cbc21090d7126e249c6c787091f271acc51d4c0997562ebc5b28b9918122e3a7abc0c115e53d060cd93629e670664218873f25c13ca67ae833f1d553b6e97c888a9d2f005407e8a1a9cfb35940888e1a960f49945834e6181ce176492447b99fe605bc37a44458bde110c2228015269603f427c87b903d1394e3b094cc852303141484e39909e0992719c5cb0b9e2e22714cfd9232238120a3d3cd028d366e13683dc9aeb45849b74ceb8eca33aa6a5ca4f2439339e36b8ce6804f158c0134c518ee63142318c7cf0c61222e017888a90a31cc44284d25826e4602683c2a920d134062e593728b5b18ec99441738b0e05ca276c5ad09d933ee2f694ae9263173449849498f92252267ac1ad2a9533b632194dc99d7105c9a04cbb866e32ea0e4c4fb039133a62f69586936f15ec4db4ce785aa4b22672c06f1c65335e016901a915b15e44564bf78f8a2fda1b7cd4b06de3fea66ac1c3095e4372666c1151a4908ce1b2823286cf05dc8a9423386ce08ca5e9d0a3058d1d062f58741282d138625484e0858f063458882c69073110c2228bd28c330e842c9832f2926528c7208619011650cc41c40afa23602ba662c7d31241330e8c590048c8b49dc22088c50e3a176c2c285230bda1ccc58991850ece1f34322875d0f3e1a244c48cc310a218cca0281a7091a42aa661c3bb1c81138627d84e082e705cc8a94cc188da167265ec6c11a59325e2c58b0d08a23fec38a874d2896247a393c5850e4a545a03ec1bf0bde01f2057cc970e4d01f639b80ae80d301a4277807c923f148c22d85d9202253123bbc7352196404448f44598cd215c21f0d0ff0eee4044865941687b3116429f41718e6e161429181708167254c05943c98b0a148c3b685db0e3a16f49148be507c20f6420283c8816706fc29185ef0eda02cc3ee927699731b04ab2927a97b3148c9f090568a731c742ed85230bde06fc3b68cbd0f3e101482a8538896b063458885ef037e1db464494b30b7a2f6425a40b38eda06fc20191c3016505c60e28398816717bc2ed81bf0a46)))) (q (q (ReplayFast.packedGroup 6 0x91c7e18f0d0cbe082caa791bb20a144ae7b58df51f7644449308c58a22312ec09780372222034430386390ff23f04819844f21ee3d0a893c64f05524bf2888c037025e12ec8d980d0a21b045c8255101806e53a422550fd88f2360c0938037088e3eec24f84bb01a21ff43fc88a52066112c30390f724c23d0a87bc09f24fe099478682bb0cca365471850ed855228346c1844708f23eec24f90c721b218f49be871f1f89431e09484bb2515431623e844aa1773d0c04f8164a1733b043208037043216b410e82451f823c3496d83870ea2433a848c09f006e04bc85c904b0ff23f04819909102ca3f0a85cc12f21120342848c65f20c1282e0029422941328242888a0aa09711f425d86392515283604f809b20963d0a504ca0d0a2e2822847c64d22dd4236241847f1f8254f47d95089897654e47d95087a9fe2a52841c4db155141ee25d8aa51f6541ce1e88f0ca0db360c7608aeb048e190c86d8f0ca0cb09247e050638e9638ea82fc09b0222031a82bcfc320a74a4478649e393c62afc1788ad0a09b2d84598822d15f1412e9418e30a0932be45d282ef1661411e5c58b9d08922dfa821ca01174a0be457c4ffd9752108c5b04aab94ee2aac5444ff5823a3eea71ec03f2701340613d830c97772a2454d841715092ede0778a9097672a2453b84131509274e53b82f105de274a53ed40b14f92ac65d98bb70a1e2eea555c25f069d10560978123026a105253ecab114fa1afc5554cbd850a37d265cca89083a2a6a20dca771512106c54d4c9388d241ba606c5cd288130265688bad083a2dca600ca4905ae276a20ace31082a37d24bec5cf0ba22e3a498c7610a5d21c699d914317322e3c0c9c4a90d7613fc0c94859a6762e245cf8b9317ea2cba40dcb6d1926137627f94d085d3057c29081b70ba247cc492892f11b6207c89481d5097234020cfc4dd1585064e2f288d9117e24dca6784de82bb0ba40cf815d0326216440d817c90b3064c0ae830905d239bc0af8b4b103724845a6419383260c240ae82e9033e21c20aec78302ba1f4c5a6415d8f060c24174819f032609ec0ae817d0a46176c93b871d0b0a4264027922928ee312c3c5864d103505760c982e906121e0c0ae87d304f6411442c492d83da2b4240dc7dd19711e0e496881b06120ba40cf8b4d124205f43c18b4a925b064c174819f0612206c438c15d1cde21c40ae8e6f04f62be410991ed1d81206e0c9881b0fa921668218e3c9037162c466877d84f61aba2a8c761115914061258e9086130ba40cf819304f6102428083090a8f41744b545018efa0ba2184c27b20d6103a174c5511802064c51e8b4d06122e2c1748547159e06d42808b9d02c6490c40b881b0216425482f8cc716fe0e7c5b0818908461cbc0ed87a901da1ad48028cbc903b084c17a82928a032e2c0da8501174e23140ad9243102e207484a88b91f2649dc22380c50b9e4d3c8444547969a2be41cf8b610e5e48045b8911319123024a6a4501818a1d84a66892d10b22be4109829305ce2cc2174c5510fae064c13d830901ce15445c580c5169a28f46008547173a0ba420489312732518a174c18d1402031413d911320ba4cb42088b3116c20ba43978501172a040457c8305047608b46e145478a8e154451e818d14020c245c589b3135e30040c9827b0b0e176c4be8931037e3fd40f1935520ba10445988b610e5e14045ca8c0d1cc305bc462493184f6039c5c580c5169a10248244547832609ec18480e70aa22e2c062840f0faa37d2184c551180228f41848931159d0f8625593e721fd0c261f08551169a28f46008193031a151c184839f16c22be4397920116e2444c9968c891813104459880ed172a0b9c11686c1221a1ea2184cb4d173a280405f81630bba09ec5d282f718120c245b881b719d63e4a184c5ef0eda0c2464e8ddb1136395a604cba5031a1024889905d265a10445988b6101da1af481f893b22123ff22a3c551147a06341f08b4d136626bc60081730a8e2c44462839f02de2d840149201296606fc5b845478aa228f40b9819304f6161c1f0818d1402398405f944f0a8e14e42048df48a8f280405f94650f2a37b21f0c551169a28f46008ba707c22b3c2a38b9d1812249484a90f31f25151e2a8819304f6103c5a68a3d02e6116c11587d5208d0f866008551174e1d845a683e1173a473460485470aee24945bf90950f461ad4a0f8cbd972a1aec5d243e18aa228f40c685ef032609ec2078b4d136626bc60085230b0e1764825914908b60e7c57c81f316c2084c9008ec116e21d5c3a78749037e0f8499690bf0ae241ec5988b9520b206ac65e504b8aa228f40b98587031a064c13d840f169a280405f845b04563984824d0431b7139862f78e61233a5462823cec12087084c57c5031a0a65332813c1532489154660081930aa241ac13d927d0d5d406e1cf8ac28aa309ec51786b3147641ac52091cd0aee154451a500b946e12fc51c4cdd968e11245a24cb9a0aa1ab2600cb5303262ea413d906b175e1acc5d193690e12058c49791292ab22e142a8cb190d5d064e0c981ed0aa12d5633a8f8c8aa315440c98a3d175224c61cf8ba516c22be459885998e5e40fc49f91108aa341ac0c98599145e2d445a989310ec217442a890f292630e7c5a045998b320e7c5aa8a41147e1acc51d87091262) (q (ReplayFast.packedGroup 6 0x451a10fc035025e087c068449585462b5a110c64f0441124681680cc88af04bc01a90170b5910560d5925c82d700b404d948d27660322019cf6b006605ac13d902514ce1a3c181c64f18bd05ae0198d831ed6008425b8fbb026a05ac6fa802d01a21ff43fc87f320660c0c20a8fc104ae120ca11905f00b2414a20ac02100663dac6c1816b1bea00b425b8fbb026a03443fe883d0ff240cc18184151e8643dc30684571e1a016412582b70405115e32f8689252242ac227d0070d9d10563618032860737d47b58fc321763f0c7b58d831f7604d414f814b1c62050ca1284db13d905ae6c18fbb0042134c1588fb308fe4c2c24f8a6c8067360c7b58021096e3b040178251006637d42a0812701a21ff473585ad12064a1a019cf6b1d82094401784b709a63eec7d9864108fe46bc225827b0c1e22ac3fb94d3029638c2010c3030042449c0108303006637d45068ec11f7605ac22784911f8210541428f43250638c48868fb30c9a45d43f74415889e3eec0b584791d82008418180331bea283484384fd14de1054236851320f63ecc4ea8457027645d427b44919f7605ac23c8ec100420c0c0198df5141a190c931931d1f663d0c1428414889f3eec0b584791d820c0c01080331bea00d4506908719be338413d829922723d0c3fe87f91cd6237c20a8fb324c6011424a8fc10c764a041248f0d23de3f0c6738e3102763654a9d8918882b190425d910082d70c0c01080331bea421c8448a9d0a2e2a9a019c2ad027a039a010c3030042193c021822700421244181844f08f244ac7d9917d0a5637d47b58fbb082a010c327829f288a0cdc9ce83551cde3e74019814d13e61f940b5444f892237d47dd844f1f820084181903b21123ecc23e8a9c89234094010444f80423dac181844f25fe498c7a1827b05623ecc6fa8fbb225611e484840219ed60c0c8438cdf19c23b047dd80211bea150401a84911f661104931864d154a54e40228fc10b0611e4247863b0dca16b41299211106a20dc7e1902d11c21a2456c91390fd219e471880991e1a195c10591870c661cec9c744919d8200d420a8303097603443fe8e6b217100867b58fbb082a3b04181908701c600fc71880211f8218ec3728253092211e428c80e701d24c644ef451984f60a8c7a182bb01420bfc435886711f240cc594867889233dac7dd8fc10dca0c0ca9c8fb308fa2a82010c30301c63dac0108491112e42cc3218f6b1f760c0c07190870a320084248889724f2197c34484990102337c67089010a222a3a480c97312e218cc3b59349219621440aa8570912f38c47dd8fc309ee1b7c84147efa00a3f0c26d8a9080430c0c8438f6b1f76190c0718e31007e10545dc84d90fde00848ba8a151a951fbe4ee8f6b0dbe00fc7608f6b04f60a8c7a191511012091402a80931e1a0e7c97643039b060c0c3f782a9204a37d47dd8a2521da2962400c39d208900ee3bc906121b2089c8118479066e1c7c0268fb31f8a00ec73747ef8606360c7608fbb0fde37d450689011f82200423c88971f66190486349019b063eec3f78df502520c0c5068ec1209614347d9864d225d200632190db263a3c347a183d113b91fbe7dd8d831d8200bc18182ad01ce043c09c8e3100ae200423c89011f822bac24f807b009619343f780e922ea237c0538fc319ce3d0a480ce311f76421c8598fc3200a136c5518511155120067dd8d83210e423454e85111541143601792b911150c0e6c190871ed614344808df51f76289452b8fc1093e095c372844122fa160c83384a308de0c0c40084fd0d1e299a181ca2508f2049c13d8a0b10da0c0a52bc50d12023dac52b926114cd295e7dd8f6b14ae360c28689011bea289487e8a59a0463eca52bcd830a1a24046fa8fbb144a3dac093802d0c9e082413d829f13e643f47a187f91f66027c819844122fa05947e1865f24f21c647fb4a25a0763ecc25d847f153927ce13d829f018e027c7a149dda1563f0a480d0250a1920063278209144a1ac227eca6f09fa29c2286cf6b1b063b041288901021e143423c8fbb100237d42a08a0b106a16b4940890393ba3f02400cd83120214347dd8ec11ed6240c7e0849f0dca012c400827b213e183a400c63b021e0944017880092073dac8438643120609ec307868f0d59277e52c84fd14b5240e23c8ec104a200bc58f82a31e86240c94389dd8c7e1d447e24903821e20b441a90330fea534c03d8e31000a01640b290568a1b360c7dd8f6b1d82094452b8251210e143452c49019ed6421c7dd841513ba14444ef482384f6089a362c63b1f7638c400b8cdf19c23f0c27a86d709b60b543628903120223e441183cd22be0924109809102d23c342c881a9244204841cd89f2a2bf196433c8479092545467b58f430c1e476228cc03f19be338428c849109321d2c8a85153856e3c328a8d53b0ae1451e8ed882d20660f349a18e309643493491f4b1f8c863eec35691750d1a3f0c8cc86df163d28261c68fac8a3328242898518963f2c7c27e8b20a28b0aec15b9053a0a638c289cc0c70a26033a505c02d205a1fd450580c6a0bf00b482f93b329a5225e6fa8d830c9a110423c912f112e04a47dd512f9d820a1498e8f42912f37d45068ec1005a031c3fe87f91cd61fcc819888b1f8244bc71883c7112e3c32897d31d1e863b046fa948d079a) (ReplayFast.packedGroup 6 0x4a424180c9276601ea01dc65f0075015602d8033004212dc66f8ce11d8201540b28d8323de3c341248fc10c86540c85584790932125c3a58fbb1f6615c405c803d0c82112c7a188ab100605ac6fa828505fd05ae01f813d2a750596760868900de091c575906d1e1a197c1e3844e80ab3b0402d8033004212dc02a8d831f7602e47a180cf1bea00d414282ff0ffa39ac7f882190c763ecc7e084972155033e15695328173016c019802119be338414c928323ba10a405c8e311bea02642ee84d1022e4c947d9904b1f8102e6344829926e208dc3b68773176a1aaa02acec100b6008425b806f00aa3c3402c8fbb01723d0c0678df5050a0bfc0bc87fd1f821fcc321865f284604ce23c8682819f016401784b709a63ecc320847f089622ac3fb813300f502e602d80330042337c670820d05324a0c8ee84290d3238c46fa80230162033c321865f22b24c9202ac05b004219aca8684ab250a08fa018c06f0cd64a4411f90231c6201547d994a728da00c445587f71fea01ea02dc0b91f8200cc02d91271b060aa481290231bea3ecca538a0d0c72431c7dd40b98066016c32782a91f86008425b90d9044e408c0268fb31cde10fc05c8f43040a1a1c0b58f0d0cba341c1aa8fc51f3a18f40b2416b80b600cc154930e8173016c01982a90c9e089c007802120fe09c42ee876d1a0e1e7a02dcfc30066008476080b900b63f040b58f0d04ca38c49418f43050a37d426981d91f763ecc6c886d708fa23ec3f442659d82016c7e0816b1e1a09247e18033004212dc572883b0ff6228c0ec8df5141a00d442641d98c7612dc2698fbb1f6600f4862416b9f86016c7e086591d8218ec05c8033004212dc0b58f43050a37d42698fbb1f661b5c01e847d089622846c888df11f6339c33c8e31052e2baa0b5c05b1f8202e4760831b1f8600cc01084b719be338494183fd1c620e948ee84290d3237d400b8099016200d406792c3258219bc1ba84f91f76045c36b904b09b603247d987fd10061f7452d887311920f54109851f1f3a0c5423c84151cdd033e7e08021096e360c575811102d6120c7dd405b81723b0418d8fc30066008425b80cf1e1a016c7a194fd050a37d42698fbb1f66044ca998d828227190401e824700b211fca45929a80b700840198ec1063602e40678f0d1f8612dc3479283216e38c402d82db03b237d45068035022603243fc880501e6136c7dd41d98042177401992831c623f0c66f8ce1099e20c47dd9425265e0f3c26d8fad03b2292a067c6431f8612dc66f8ce1078e199486d8e3108f2507c00a80cf1e860a1416a80a11bea134c7dd8fb309b600f4320844b114220141328d832a064b6c5ea8191084d099602b811d01e5033e332820b0c861a3c1fe90b7256e4c1c80f877481733b0401084b701723f0431d80cf1e8609947868249088637d417f8dcf2501110e25b84d3092a3eea132c1791b063f0c343831b0066008425b84431bea283417f87f920660f341328e3105a628249664443899e0a5c01f813d0d8a03820bcc021096e222c41a902d1b220bfca368178819f3b0405c8fc10c760c6c7e1803300424a0c71880cf1e1a0924572883b105e086494081799f66134c6fa40cf9d823f0431d8021096e337c67091dd085237d400b800f003e026401a80cf0ffa39ac7f893c915d60cdc11f823b0cda0e1c1c88c85295206bc0bc40b99d820c6c7e18033004212dc05c8f430d0e2b5c2218f0d29fa091c6c195331bea2834a7782fe8887190c7e18021096e0f1c86d8e3108f20f344278853114a40b417f8df509a63ecc01e8641089502e60198ec11f86008425b92831c62110c3878f0d00b60b6c05c8df5141a00d406787f9100a3eec26d811701e5110e0108ec1063600cc34790b70bba08343218ce11b062b5c123906d1e1a507c1fe8665002a3354214431b9f8600cc01084b704f60ab414c8df51e86283434382ff0ffa1fe4735903304ca0f34a7e8e31078e3f044458d8302760c2a17fc03508990a5e02e8771283e4d0a10fc2972389059643786f7239500ce019821f0086193c4118f6b1f76110c7e086e5043e05940198021096e40946fa812f04423d0c8a2809f019a1fe4816903310da0c6c17f824d1e1a0184850954f070e0d62221c21f02ca3eec0198f6b25fe09ec15890ab1bea11e424b91111f65087e5eb8ec11ed6087c7e082531f76008425b8456843f3b040b286890042197c10f827b0a82183c9928c47099e1354418820d0eda1b3c3cf84f30886407a10fcf6b004200cc0b284911e1a09147dd84b7043e3d0c27e8df5006a04bc06887fd0ff239ac8198ff10c0e49fa27ecf6b09223c3412284b709a63ecc8d784792155087e0b28fbb00663dac01084b723ba37d401a812f01a21ff4735883d043e38c42488f0d048a262a248c65f2585087e1068cdf19c201744f383c704723c343b9824504323ecc220804521361f720b2c03302ca09ec92b8bd682cb3eec7b58fc3004212dc10f84fd1e8640946fa812f013e12440b244fd9f86087c7dd8f6b0dbe0a7c53a44918922214a10fcfbb1ed6008425b8ec1043e3f04129845788ae37d42698495a7623eca10fcec11f763dac7e186df043e38c409184950fc63c3224ac70f0065087e7dd8f6b1f861b7c0198021096e0f1c78682450586087c6fa84d3092a3ecc7a191af08f2))) (q (ReplayFast.packedGroup 6 0x48e0918da4817b02f4aa885ed04320afc14f926120fe17740bc42bf817a086415f8d8b0ee6460a15fc8390c0e02f410c868f041a0afc3f2831500aa1ccc8c1945728e208c413c83a106350afe8c280bc8443386c08b8f6282f31a3c15f9370817b02f40bc82210431048e6ed81231bd908863f78315044207620bcd07504320a6405e86c502f2228c3f74179841a4a0c41c92611a0e05e247dc811174922564308a008e77005c8eb46dd862a3b9c74f85191ec902f610c80bd0dba41fc2ee907f053e190c347904f044e44944dd46dd817a498410c4493825e045471540bd912a41d424986a724c6086414c82a30fde02f436e88fa8a4b169c2db85248dbb1b7424a84bb1719124e44a864304321cec33f830709264774481492999b2334c7368c189207052c0a24493892610a247dcddb1b8a09146dc48f9989a32741458bfe912b181c02a87ee8e7741d4347820d0d5a1b144d08ff88c0f086414c8306857f1db411b4125857e04ac09242bf91f6376a10dc731100a432a10cc2bf0c9e082448182190436010c83a873b0bda55443999183262e16a42db85bb19220ac4303949b149e135ca2b9275220a024a303c73308af010c44a42cf83fe4f4210dc21912060afc32790750bda55443999183262e16a42dd8c91278a086448188ab05fe0b3a10cc903057e086410d873b05e7010c3278209044e4e1c946869d074255dc04989552195086e10c918512061fbc0ecc21b03b23b9a10cc6070d4e0afc48191850c9e1fbc22b949b24c61c7c1ce86dd24ee2d8c5d283a128c24e7410c822d05e5115e8c287ef0c0e1a9c15f82b11206193c9ce8751118a45f422b94611739115e9a388f90432092c69481cd08ad181e1a78903057e409430388aa92070afc480c2a9060d09961328c9c83b3086c0ec8d4691f336b46f5852d1be5181e1678607050223e247dc1311a2d23e676f82c31e7d1b7636e86db0dce3d9a36ecf630dba3eda408c6e10db63ef20bcc69b0d423fe486581790ce11b16389881085e728b40fd8a78857f0afc3f291850fdd0afe15f94f50d8a028c6388055062a190c01f873b149e04dc9a1938109320bcc3879075279e00a40c5866118690bce8c282f28e770174362c0cd11550bce02a803f092a024482182f30dce218428986a71719024618a805518e2327404842cf9dce3c9c1678f66892b3d8c5e28f04862b0c5477392591ec9015624a80551dcd0afe15f830b060e22ac09d873b149e17dc36287e50fde260c470c6a318ad1b1636286db17490c1615681390609237e80f914a91932e942898b8c857f0afc455cb330ebe46143fd48a39146323436d803a914b1f2c50248a39e123ef41248ebc8fd31fa498347e38fc622863358bde8193032462a405b80b63a7c6b282551ec90af615e91868fd3199495f806d0fd1225e39b84fc912b4a34abb48738e7e1cf2437c5f70cb112460069312831f063c248430186024fb214ec0a7053a4082436c5bd079e02c4369484f83f628fa08cc1192ae905960fd89d0824b04946b2411982ca046470d42d985b24f42426ce2b059a3cea126c05f125103360669554824b04946ed40918e961d6ca9d88cf0121038613d80e08437086c126824b1afd20f60ac90f89077018c14b449580aa125474f4837821e008402c8894905f07347374805a6362612401c1f115a11ff659987fb966e1f2459847f9831a07aa3fbcb3103fa27ba3f9c3a112d51c3e38789b48fcb1f9457d47ef95f62be43e48afe8fd301ac21347e595f21f2c57e47e38cd64b3c11f801716061b4a3b8c7330ab51a4e32f86d10d9a2ed4349914d20f1197632e8d7c8e773c1479d82cf1f6d1c3e4d787cb13711b167848ebd048e360233cc775074519de255928482ff17bc0bf465d9d72091c782465b8cb63ec42418d7a8cb711f423f8d7e8cb33ed475c82551af9195e7de8f3d05aa38b2323c23d0476185400682268c0f37c46e282cf1ba116b62c983a28a33196c31d8677241e4a0210bc519042d156e3dd94711015146628c8249049e34d228fcd551b020b5469045199d7635fc1238f0689fb148c32342dbaaa217b49bd87bf0ab64e4215fc2bf1e123b7c16a8e10857f0b6c15f82cf1c5d0b6e79f82db1c2513e69678ee6892f1b1c4d091aa892b091c6b244919cfa376a22bca97089b2a54221c7c91535105654c87cb15290ff64e98a9687ab0d54380431b802e003c0494315862a09141268eba862b3a1c1298f0685db2bec17694a485ff410ca2f82ff05de0bc44f242ff95f60bb61768a0285931884a8542bd9606279a14bc5ef2a590a1687081ea821b02b40f0810c81a30a1408a80d0850b37bc1268dc481a338b41268e10819b033470982b71c21033615d8a108007033400180d084cb05b45ff42199e163c0c2968e4a831f063c68b81151a41063e08d81271b49024604880950b26063a0ecc25704963c1a0bcc5590eb905ae66d8ccf0a5a30ba0b2c1312ae5040e332875b20c5032616482bd057638ba05ccf3d057a3ef202dc05b1a6a095c75d405b84a609446bf4055aae209441228d46807717dc5d2403388f2118a018c10f02050086019805b0d12015489382a90c9e360c355803b1f82008412782271e1a003495540218066016c02a82a90c9e1a24355803b1f82449c6c18021096e40946fa8a0d005a00c478680591f76) (q (ReplayFast.packedGroup 6 0x1ec6fa802f204a3b02051c1350586028a05cc0911ed609ec623860f204a299a051c6df0601024604880a300ce02e41e380d102764b0c06492c081a30464068809101460f1c948819d04421fba068c09101720aa406840b98122028c05c8125259a04141cf94f50a8e362a092cd950cda019c95f8456820b04dc71e839f026e38f410593cf020a049205cc0b902330244051929120ea182c16d40b98122028c948819d00ce4afc05c805b0fdd02e604880a32522067403392bf0232182c3f788ab1aae02e47938f5f05a63d9a05cc2570171052e32d849282330a7c0a540ab8d121c2a051c0910146018405592c325824afc064c66f073e02543e3808c814702ac18581190156024418582371a9a1ff444a80a3031e477406442379626553c0ce41d9855a0c3208cc0ab02322292055c1d9046e02aa110c65910de23ea10dd01f17c5076605591dd03b2086c055902501221a2433586cf2586033402d87e52a9e2c4a10dc0ab23ba02446a680a303b3032445540cd8bd619ac1058027019903464008646817b0e7c09240ab81a202440a280ab25520c1c455819d05320aa40ec87e5071a4c24960865704aa147a055c14501a220e404890750fde0c1c455829905521a9c34e80ab0cae076412a851f25864b0433780bd09ee0e341c38391171a24a41eb817103d2203c60482be81574c1c1c380aa83b33af470682d51d2906764399076824b01842c993d882471a3c14f83028157082c332864301561ab2068c0910cd61a2436692cf0e7e553c1ca87bc819b42acaad874b0eb6261a05ec8110daa3eda055d0cb203e1c02051c20b0d1219ac5da88ff0c650246066809106160492048c0cd061602f405193250d12540406687e50156409406f82ff012102ae05e86890146540432f8643019a229438780d102461b3c24b84ab0c5a02ac8dd40cd819a049405187e5060e0a64154821702761b72092c0d101461ccc3f2831503b241fc22b805d0ebd033606880a30e661c3c2f680bd0d12190c32f95012156556c2c780cd2a1a125c2369007130e18b43b7813b237616743a8838f0fba090439c40cd817a42ac34480a32a0225c432f86cf08da306c321819d0291028e179821b01a2049411b8b130e661d9c2f680bd0d12197c85586cf08da03340518636819b477481282ed019a0154a52803f0121086e0928237204a086c11042f3824a409411b8221862a088457d42eda3ba033456f421b81a2049411b8767017a190c10d8137100a40dc02582ec846f0ab4183421b817a42ac32f86890436113c859421b817a049450d90ab0cbe190c34482a3019a1b3c8a6898d0b4e237a0cecbc712d50496092830b024a02f435a830705521a9c0ce813b046e085c4bf82f304362bec24a8fb51afa2bc45798af915ea11ec24085f31239086e4bf86a301a202f434486c901fa086c2c9896a846f04ec06883070d461a9c15487330ece17b405e86890cbe42ac40286cf0b1e11b407e8079046e004c9de82ed9a86558a11bc441017a197c35186a701a22c4c34486330e320e3c9ad843329ae22a432e85f7209a51bc54a8b9d02c6392a0cec125060e0aa414c819d046e1b744bf4237833a049406883070d461a9c1548299017a1a2411b86690d9213b429282ed0dbb240c64645258b1e1fec24d871d101d13b605e80d10d12049418386a3046e1b2435382a90532085c17982ed95f612544268ade846f286c36790e5203e24020cec0bd0d12197c85585250d9d04960ce80d1017a2c4c11b886d09da1e64399827b099202ac11082ed0dba049402e8456824b04940ec89e881571ccc344865f2156556c367858f09de261c055859d03c24d44a9d486d817a0344399886d0c2a193c325927329ea2f8c2ac91ce90db067443681230442280a436c0bd01a208dc8ba84c90d12197c8558a1b203e2f8c8a686ce8f33311c8ba864f29e9067605e80d1046e05140ce82210e66052402e8457062a2bea0cec4ed16261ccc3b385ed0d12190c32f90ab21661b3c2c784c901fa03dcaad8149178e021c0ce944513ce21b4a358ce90f3106761ce8433033a535a11bc7670bda1a242ee86a70f3e1c7c8228236882b105454b475f819a1d7a4b8c6892a02037499248a59406229450049558a4e1dbc3db87bc920717dc5d286e11c6a2cc2480cbe327e9232609b94b68c6f18dc3a8875b2a221e7a3ccc7990e0108dea7a85dd0d4e0d3c47c8236914705143eb484d909a3c12402c6890cbe42ac36784ef0b391496292914c8f6f17b43db886c8ff71ccc61046cb82aa0cb216ccffd159d0b3e16782d889273ed46be84811f5d0bce344858f12464e6c334821a81a3034424980bd20ea1fbc365823903b2017417946cb8fde08e418a40d181a21fba110c6cb0dce1b847b240d18442034424987fb06291c063b587011fed1fee81281448d973d8c3718fb4892b2ec4558421b84361d743898805203d034624987ef112a125418a902501a1125644a8493092a40940914495817a1a2432f86cb2156401c44a87ef092601540918495119200fc373809089270884249830b02761fbc18382a9042d1f1e2c780450935124e11089010fde32342fb830705322e943708e350ff5088611c80bc8247048c24982208dbb1b746ed4607808608a2068c12301a2088218dc2811bd90afe7d58de909763ea210cc7c71371) (ReplayFast.packedGroup 6 0x148c0df85e908b6325c3bb873b1076023a10dd1430481080e0c29143040506163e185f107c60ba43bc8257030a001c10d839d0fa217443bc87c307c6162c4668233053d086e0c287c303f21f442c5839d119a086a0c2c1130f861f445218761030a10041ce834f146253344929095207e28aa0c2c1130fa2290c0038a210ba21f0c1f18a33036e061499d91431472402c51b825110b106163e88a43005e1f0c1ce8a331462237451b8b190129001e3e981130f860f8c003831506a62a0450987d105fe2a6a003c7c307c6001c18687d11536450c1108a8e800f001c3e88401069e044c3e1805725d6394c4929095205200b60f68a2a800f044c3e183e3000e284c1868a89030a1f442c5876303722a6c65c88cd151e3034492810b212a076c4b487a701da2a4435a802c800f044c16b87d102264bac1f187c30226103413d840b066e450c0f68a41146e28cc60689250216221c84a800682271f4c1d0840b0f8617c41f1831524fa1f441848a8115362a3c2e6823714924174089423795362cec11b43158f8617c418a8a9886a71f0c2f883158fa20572186c7d315310c162f4878926de123c3a142f38ba64412089ca85151e044c179429f8be2057456a8ad3053e2b12098ca33227628c2095c1b51589047e08f94e71a3d047e098811f02563442181cd9b2afd0c06056837c85f728cc20b8a3085830b049568b6685db2b4c2118b6485834b8c160402f8fa20bb454d82fb142600bc54087c307c61f4c54c82ff8ec222b43598a9285f700bc17687c307c61f443e98a9b08162a642c6839f150a0bcc49b8927181a233454742f38e5e435c879841122262922176c02f0f8617c41f182e98fa20c2216dc7ff14810b4e98c8f40831f28dc1b78a34805f1f0c0c787d10fa62a645d78bab005e0e8402b8ad3059b450c99d8b8f17321aec25484ff04ae2dd43b282cd0a9615348b54257a286095a166d14312fa06dc3b2887080af07b4520402f831e1f4c502802f0fa62a64275805685871d9443142c1a5662b0a0c7d143031d089e0fc8a3e831f089c0c742bb8b36234c26342278f861f4411382bb074228da15dc22705760afe1d08a4285770f8c6068925212a43cc1ce824b874228c2003d0f30ec206d420e8969076e435c3d383b90aa61cb40ed8809079a001c96e4237873e2a12113c22703da2a3a113c1ed07c62a6c110cc0d124a4254879839d1509067e1d08a3e831f063c11087c30fa2067c11383a11441089e1f184eb2676290c51b8a390ec2303435d8236833f1f443e18203044e10041258a2115aa2b2456288dd073e067a125c3e309d6290c51b8a33181a249484a9157145508860c787c307c61f44110824104962b545648c0d124a42541ce8ac3207e2afa14fcac911ba0e74561424b8ef2092c12bc4010d5d092e1ce85d107c608ce1198b9116d62d6c42f913a84670f8c11993ad267617443c389250496206c5bb424ba67617440db824b17362e8c128c5211355092e2f282e910b109065248a8f15364cec6068761152229f411bc4dd124908863e887c30406089c200839d0441089e3bc86ae844307e410dca0713f627dc46e89f484071f443e183e3151e2a6c6068925212a0e74542903f14ed063e54b8ad109d628fc0c7933b0f861f445d68761033b0e745b1872f033a10046cd834f20621e8a0cec761073a2d8c99d8b97171a2dcc0db913b126e28643598858831f3ffc54b40d181a2482a092cf33033210c4499411988aa1672089c937124e3032068cc4706a63142066c9911ad604b468a40b992323652051c02f1409016654c805783de2b4a017ca4103f22a62016c4f709ea15642d385fc804301641838091005a3f0c0108fc100b20aa45758afb0dae3eea016c09100423f0401780591b064a44786830706160c14127827b055237d457c8ec1005a3b6c41b40218122016401792831e86360c01083c70c863c3402b8fc329fa034202bc09100b200bc1e38f0d1b060084344865f060e0c2c36782a901fa3b041238a26805f016418380911b063eec05c8fc10906016471880a300ae09ec1548ec115d6222c97c802e817302440668fc31b0601641838091055a02e46fa40cd80b2033418341058a2227ea066c65f21561a243218a1b012238c46708cdf05323d0c34987e90d9e1ccc786914d200e4c5c166898d043502e6321809119c2337c14c82a91e861fa48398ec0814702447fa40598122360c7b5813101223dac6c180cd00b23c349488fc301463f0412b86d915f5028e04880cd00b20f1c786405981223dac6c1824b15f6044c0488d831ed6092c4bf8af915f6260406686431f76028c28885091f862bcc57a86890cbe02e42558633100a432c1a78059047213444aa8f42819b02447b58d831c6204140668fc104ae2bec36c8fc30fc63d0c15d8ade819b04140488f6b1b06338466f86430cca1a0c2c780cd04a23b04812939d004e040c3a8874b028639bc246839f073a14fc21e89f0819b02447dd81051ed62bec57c86df0a123f0c0668af482273f043728fba820b02446c18f6b1e1a092c71882c115bd03260a487d680b3016404882b705f6032443588670c0a18347359033251249fc76082b11be903467dd80d1012204e481282ad1096039c760804b096e044c7d940d19bea0f4476082a9044e013441740c9a116080a017c0912846)))))) (q (q (q (q (ReplayFast.packedGroup 6 0x18b419444018f8a12fa1b7ca1d143d0bee1388db485231f2c60841a3a2163e6a048c0911ed506163e18090816302c400382fb15290496255920921fe06f40dd84bd005102c61d080b081a315bca7287bc8163001c06882fb174a28f42018b71036e101c1a783e316620bac12f812501622e2c2e780c50522216c40f81d502b6057c3f08b9c81630494068840305f6001c0c2896b147a101c058836f173a057c1a7800716e22cc412f8ba505d6307a092c007030a25ac092800705f62dfc51e80d108060bec00381a316e1061600382fb174a2ea41ce8b61000e0bec068840316e2101c1a7818516610f6646d85e3094e4f8a1c6c7c915a90b0e1618a4286cb0d9428b8b6886cb14242888b6d21be2daa1a9d23f07190c365998b37165e55ac59642fb87420bea058c7670bde2c3c18689c704e202c43cb89a285f7034417d800712d60e741a981fb1536100c20387cd061a2aac5428a77069e1cf418389cd14a90d4e06884070806290c3e6830d01a2100c5198407069e28ac12f87cd146228ac1a7873d060e273451142fb81a2100c203800712d60e743d08435134e059474b82fb03f6258c20d8a7715562a1489f800d04760d4c52a42fb81a2100c20387a1086a269c74b834f05f628ac4ab8a331462097c89f800d0476288c1a9c22d1dc10b0e51f8a2b14261f24161418f92da25d44ad40d1800e063c0688ba6830b105c39787650d7a0612068c0d1000e063c5d483a1031e001c54a8007031e2e94068907506a62dc4200834f06ca0e745b043659ca6249484a903f16610d4e003818f01a241d40038a3d174a001c5989157127243341ce892b16c1063e0c78a9907424b4a15fcb111d2e43e2125c96b20ba4f7a0c7c39d074203440c7800720ea25ac12583a1057e213c54b42bf857e2a141f185c32882249418cd0950fda29da15fc3a1057e07ec51842bf857e0d3c7298925212a1fb40fd8a2a857f10049ee424b975a0d941a9418f831e001c3f9418f800e034483a818f0632067a0c7c3e3057e1d8c1d285c3031e2eec542917f0e5e24dc49e8183124e23b454691f3151e0dbc54993150a3a10f20c7c18f03f6092a0c7c7630b861cbc89d841703f6237449e818311da0f642ba82e10742063a1ecc5c303060e841c6ca37092628d215fca9b03f60afa1a9c5c307c62a6c5218b7708020d3c0fe8a0729aa32241a98b3701da4fec5cd830305d6138a1b2c1fb15350c660fd8a9681a30e84068431585d60bd456f42cda83225da12dc7cb0829079e9ea82e081a3001c4b5812505fe001c0688af9147a1ccc0f38b7108021dcca8f842f037e430c1a78a95174a1f0c35a82f504b62dfc003904d060e48c41b2815b02be0c6434486ab059a2e7212dcaf900ee19d4375890d1086413412d41e7874a001c0688ba7081a4f4400383150b1e2a545d28a3d0e662cc48269049071a2e740af81e72aa60aac1b2c3651c8d079e00383d9172a11b486080fd09ee16e43da81e687b31f0c0038b31209a26cc4d7837d0d7e2e2c06e82ab2b022ad489f87b51de10e362c781b70ba21d8c00389b3135e148c1b788e317160e0c5ca837d0d7e13fc3e191e7089e242489a4383a1824c642d38726862b2a5451e8b7f03472e9457c867500ee15fc5b0818716624134824841304b62104423887b102a22c41c181a30a9e056c0af8487173a111cac440d181a250ec068800707190346003896b07b20c540688a32882b4c5492686ee872b145c284848d146903462008733218610bc0684315862a170c2be83d90e660e54200842f21860d3c35a81fb152e295420a81ff0bf2276c284920b083b03f4548441585ea23ac48781ff0dde276c28b85110a122a3420e8a8e87b3105451f8415142629042e183e308ae28ec2ba82a1146e11ec1ec849383fa17e44e88509091b437c51c447b944628d433a8a2b05de0ee222bc1b714821d8c2e183e30e4a161488e951b217a28dc2d38787054224942a1857b0bc628d451c81fd2182274220ac4150629113e39284418b0a1d7220ac1fb152e29541f1857d05422a3c54285c3258e08b41778415151a0f640ff85f9087b276c284841da1be2a421ecc7630b860f6220ac077203a19d412d884911e10f6627388e887a3142435f92348773170c99a43b780ee2a321cac1fb15110e360fd841486fb06dc3b185d112f10d4e1b28ff2862b07ec54c4165859e05944ed430da49e271c2b7855a85ff001c4b542e98b060f6216bc5cd13550b362c18cbe853f07e45174257969e2e0461b8b96822711242e3811284a3173c0629165248509063b181b711b508de5a887c5169d08ce0fc8a3484431f14606421ba0ba0e74205420382b6231421e4007800e53fa0dccccd1a3906761248d50830b22249ab411388d62472051c1b91511023e3e28a9a805f29f454b4007800e00bc3e98baa805f001c54b85f107c61f0c00387d102ba00bc5d6858b0ec2023c51f81f91406233499d819c811f1f442f883e30f860e840ae402f800e1f0c2f883e30fa22a5c0ae802f000e24b2017c19f000f00bc18687c30be20f8c17487d3005e028c003808f0fa21f0c1668bae814700bc08987d30145023e3e98ad2805f1de40038113005e1f0c1f1818512c6259c5098a490fa22a6c10d82031502102c2a88a93011e2a3c6ba84bf15220e8c39b819926c5023e2e9858b126a) (ReplayFast.packedGroup 6 0x2bb45928b5905de0e0a1cac6b5031a17bc5a08b4f16462b9c5a5822d05de31fc2b8866907062d147f9808b130e35445a486cf07a2185c12a939d1d210e0e80e85170cea4fba026c0b3009a26f4a2c9201072901361b380b3031a2c441d285ef0b8a164c1d0839f0706100caaf85ab0b6a16e40dd8b1521f20b1c02684e324020c4457f84e51af23ad412381c51dfd13963a487570ae20e4c6a28eb11d0a093c69944e38b8a02cc1d083a5073e557c0dd85ab0b722c5421e8383031a16d42c985ef16ce2d8c2718b5902e243045ae91a11ff212a45ad44e396ce171480e88e7212a455c592440396822d3c5a9913b0e5e105c3b2893d030623b45a284031692111607e95668807468428484a9262a2d1ca278b4a870726644df920113290d9e05983a5031a17c4205836700fe164c1cf82d707062cd45b28afd074208b45a883111dee39041968ff305410e0e05981b70ec60e0c4bf9459131a0c741cac3a113250e0e3b180b3031a17c43ea839f0b260b5c3998445074a102c2e283a10eae0e0c3c283950822100c8748887181d100e059818d162217bc5b18aed164a2d7c177926509fa1ee45ac83b98cea0ee21cac3a5240e485c1968b5f165e3be457b438396822d3c5738b23082608b46378f011e0e1ed433a8f09168a1afc4c38b4886cf0fbc1f383a116a101fe010808b00fe187431289b5133e25fc34186751f8101fe045807f010a063458885ef0b2606ac1cf83a1054243e49e5832d132a4c9c867432f83a2382216bc5ef259a30c49c8404d8ca6416c0269246854306342f781bb2146078c19780fd0c421bf42014241839e07446d941718e6a2c12059c5f102ca02cc120823102e21f0c65a417181660e8c82e81fb0482562c218819905ae02cc2f78a4104be28cc3b187851476161415080fd03d62c2c0b885ab193d0a862f7819904821cfc16b958b14821d8c3c28a3b09fa06dc0598231147e25648b38a39054228dc21881990e7e4fc48b981e9278e416216bc0b306cd0a8616b854305410d9e0fd8a2e86a70d3c204832587e20612174c40b030a2c041fa82c387ce2dd2120c1fb0481092e2ee8c1b0abe43fa120ca3f09c6290c0598a2f0b8a28ac35e824b058628c4900903f146624dc49d893d037e249c46188ed06a640742b98a3505d229042ed944f0e3a28dc913824126710ba61fa8d8f04421c0c936424b8be20ba41258199145628fc2718a430b8a455c39b893d11da0d4c80e8575146a28eca279363146e2fd451c42e98332290c27180b3145e17bc52087610f0a28ec19282e9112d0c962f883a504950ba60598a2f14820fd42f887d5147e290c51586bd09c61714519840b22ae3f0c49e86d109d223b48609448816717c4059816484bf28cc1f78a40816707ec059421997420fbc5b741978ff643044c486ce82ef08644de41318f922e42059c5f10166097c27180b1030a1f0ca8f8a3307de29042668a3b0d3a1a8c38f84e717c628fc3538a37230a25644ab81d1039e04c4310843d064a1b3c07e90c103c628d422f819708924d241ab8dae826346144ac89570f864e9c6768a390ff6475451a40b383f617c4059817702c902ce098839d0166446c1614177948204c42e28a2b072a28fc2c28725073a28c44ac89570706290c21784c1241644fc35a80fd02ee0d9c51c82e9146e26dc51a43838e4a25644ab872f0ec21fb421086bd1276060c4878a3524da00741488a3905ca0e0a1caca3b0aea04c4515839d12b2255c0df80b10bde17142f88a3f05860d4c21787732a0a130487388e7241644fc35a8563117a03b407e8c15147240541ca8bbd09ca129c23585bd146a46b4249424181da03f48fd8a38826307ec1ce824104be17144ab8959147e04c40fe8353203a27442ba8a351476176ca8e913f099a10d21c1d36d070504c651f88e711d642544878131148646143538a2b0d6a28dc28886ef05de288a120c1fb048111ee35f8b6c848328fc2f8816514560e745208a330ec60fbc2e285e108f628dc3c382a106fa24942a1857b1472090451a84a7218111ee5198395145628c41f780b10bde288c23d822d0b1e3c14668939086a740741a944ed9d2e2532275c2e7290d139e2d590d089c728fc3e48a428587171451f8a2b1462290c51d87ed0e5e1af421085750585137642f87ec898f1f245bb42dd87ee0b7212fc1fb098e097c85285c5147e28ac51880b3223628ec52185750f921fb4210872f0d7a0b0e49e909711da145c1a9425f84be131c05881fb058513363b387cd08ad0b0e183834f147e288c5158a3114660b0c17a822d07d613e48c2425f869e097c21881fb05870b0c519425f860e02c40fd834f147e28ac51982eb04bd0b761f58b7484bf0fac12f8f2705ba493c7b344c7860e07ec1a780b1148228fc51183f703fa0bd44e886af072a3d8a25fc1d11b8d0b7616e94991e4d0b767af82dd1c3509062e88240897b13fcab644b58492146224bca1b243d125650d88f286131f24ab5411389f6044a167c10f059d0436058830880cb019408644938b1e5132248ca830921123609b8e3c804f15a40134457816243aa1b9c0b106e5103e058840e881302c4204440b8162102a227c4d3211d10f63b488508837525c4a3407d833201f2206d1bf0969101e00f84cc880714a462041a18ace0682162c7c505890c5e18b90448653)) (q (ReplayFast.packedGroup 6 0xdec88b8405067a061203fc07d002a1f243d080b30be221840808b8c802300543e487a110c226d4008407d802a1e840bb801c802b07f404480b3002a164403f8119024a176c9f98105096e176c3b684ed0a460634462816f081a252c03e89f517ce0afc4fe41258112005403f87a1016617c400e87d50c4a18ac4a589b50d9a322418e83031fcd046604480b3002a01fc3d0898d003a176c9f989531cc226340df883f13dd04162ed93f30a462314a27816f081a27ea044c1fd0111039e13d80e6811300543d080b30112004c012894b056a3fca00ac1fd00fe02cc163807f0f4202cc2e293fb002a26944cf89b524e25354181894111cd005608281190bb601fc3b680b30b0e148c93b88c5002a013c0b7840d13f2280c03e8124802b041405981730232005403f81bf118a0e7c0b7883f036227e2092c2a113e904669fd87a1016606342e2801d134a267c4da89b924e245dc473410580fe1e840598089134a26a44da8945061101fe0fe804d13361e8405980890a5601fa008c0b3009a0e842f8801d01121f245b98c89002a00440ad911308225354076839f037e040408282e116be2e4c5be81e7165e2bdc89e84e10e5e1b0443f822d0b3e22fc463837b10322194187941305c609745344105816632243e48d9b04ae2e32080cc89073e535496686a701ff0d3c6cd86d116662d8c3f78307045a0b9c7784089803a02cc2e28125037e1db40cb8c8909da27bc4ff8575061a022482e89f50e5e108450181050d7a425a044c46d0bba401c87f810101fe14a4014808902310c3605982c7991227e482e81b193ea0a845014197824a02cc1cf94d5222603b4208819703620c241638b6316662f9c5c642c7861202cc1cf801d061a1b045b1872f0f5224ec88486a7069e13ac57d41b196ba2bd45968b971b36068e0d1903e8023164c0c694d522262f4c16381b107760f2c008813b026e1f6a092c0b30b260d9c026818d0b8a26744fb8b6f16860e7c0b1955f16ae16ac2da85bb03760b1c0c083b5088a04945b4918d16d50ed65b683b516d2541c5b58be7164d0ed693888e7117a42544a48b72857f48ec99642a18b8a40744739095207e27ba0cbd05d032d082e5bb8c89140d065e5978b5f05c22f9c5c9407f89da27dc5b7839f086a485a00ec1fd0be202cc02694370faa0d9c03f85c509da00745028a0713e2280c4f783f520ba13744fa401d837e0d9c2f887d5286e02cc2c9818d073e53548898c8929660b5c07684110da200740cb8bad166e2bfc1818c7a832f1b442f887d5286e366c79181970bea3f9a0cbc72f1b3602cc0c68b11286e171484b93fb01162c1c186822d15ee2b9c8e68afc803b50dc05985c516c62d945b38b5d06060074184840316b64524170407f88162dd44fb8b4307ea01fa026c1970416083c02683a5016617c41cf945907420ba44c98311054219144d48a0f131a058c724822d12fd0a860cb804d137a1f244da4197854217c402683a506ce0ba40cb87c304622b6c32242a18166065c29185f1009a0f441d294370e522314a1c816f073e0f9c1968185087a07f41cf82be832f07f402687c309ca0d9c1188adb054217c41d282e907a206dc059818d0b8a23f48c284110e7a1ad42748445032e061435383e715ce2d3c5a58b41168e2c8c5a4822d05de148428884a9076a22cc0e884c489d30e944ff8a0313e227d44f789e506160bbc0b183111865065e2f8804d074a0d9c17482a109ca0f44353804d0f8617c41e883a505d208c48c280b3031a2c44222950f032d0ed643d885d06f60b7c18883b5168e178c5a44197a30a1e6c34e819689cb02cc15085910be201341d2836705d20f440c685ef112a0e7c7f984452abe390400a85b5087a13a2150c04d0f8613941b3823115b617c41d282e907a202cc0c685ef0a320a840c286a7273e0f9c5a5899519ba2d0459185930e66461439e8ae709c608b463a85708a3301343e184e506ce08c456d85f1074a0ba41e880b313fe280c4fc89f50b2623f4399918513de1a9caa789fb233e2794185844905de08b477542a1809a1f0c1b385f1074a0ba4059823115b606342f785930e664cac8c282a109c606ac2b885b52982078c03c814889cb0d9c02685f109ca06141f3943889cb17c402683a506ce0ba4059839f2abe06ec196843d0b6a0f4415fc8950fde164c15582af031a17bc27682d7057e3fdc330889e87a30e94204940d03090a8615082c6863b144428489a522922e1a082c51d0209013602683d106ce1394059818d0b2617c40fe831d114d13e63ab889e863b27941f389f5140606dc3fb82d706160bbc18e822d1dea1d8c3e68a0487a301341b383d109cb0e7c05943d18be207f44538f99140d0e563a388ce86cf0e84059404d86ce013405983a50b8a17c42c987330742562c3e691850c8a554c1ca83e700fe10241e89459131a25fc4d48a0f045a058c72843d18b8a02cc2c987330742562c0c687cd230a1914aa983950d6a4cac1d285ef09ca3fcc0ad8e4109f20c441e88b6289f310f4a4484e982e23fda1e8c73316222bb45928b5f05de15d427481e301fa2d7428483d10bf219cc47494290ff513a62f785b5037615c44c386f508d22d74a83850912be2d6a272c6b5016606342f785c509c615c4a44831108062d8a271c18d162241640f181bb21f20b1c92281408807) (q (ReplayFast.packedGroup 6 0x1f1e3e1951f20e91f163e385f10fa61f445d587c5152d1f1e5d28a9703e20b8e54b82e315a200445d242e3952e0b8c56887c7222a2dca3e3c5f10fa62eac1d087c58f861ee60808b4e85c72a5c3e885f10f860e841718b4e8f4f3e1472c834b1d451e96a6f802886e300e41b8827f04fa31321b8cc9d050631120f9c37103e51e663cc828d04fe344a3d1cd831ac20a1c68e47999a2a0a1c6a9479793ae0c444ec478981b61bc228fc6950c6509b628f826c809b147c02642e98a3e0ba21b2c51f06c91e1e28f8bd2832f147c0cb407f8a3e01fa169c51f05a51c0628f870087c3147c1f042978a3e0a5a142c51f05091e1628f8c34828f147c0a347838a3e31ca393c51f0e4d1e0628f891e8eef147c470476f8a3e2f323b5c51f2195068628f81a08ebf147c9d347478a3e46ea39dc51f23151ce628f93c68e5b147c870472b8a3e535a394c51f28ad1c6628f90dc8e1f147c9ca470b8a3e4d220cdc51f03351be628f909a8de3147c89f44a58a3e129236ec51f23551b0628f876a8d5f147c80f46ad8a3e440a336c51f120d197628f90ee8cb7147c86446598a3e404232bc51f1ff1191e28f8ff68c67147c31940298a3e00a2322c5e31e8637641478e9c8c6f18749e9462f84fe34ba316ca611d3d18a628f81ab1079189600387950fa9188e0f88553866e154a1f9c3f31531186e3f38ad28c334fec5bf8b950a0a2e920b2c16527a1183652a8007144d182ea13946514011816903905d066231422fccca3116e30aa2face0b1bfa14b46d945f39eaa39542968f4a83bb482c74d81dd21c5178e2f182831979178e76082871b81171e00390ac8b7f147c0b8901e859b0104a08418183020b342cfc01112c50b361668181935e167c3e881808b3f264c4d78007041a083c4b1859f12ee06043e1842507ea0f9c4dc899b037e29a20c0c993124206022cfc963132626bc00380250026167c584890520d61f0c08089b88b3f26bc2cf85bf135e258c4c985d30e3a26e4aa281008b7f258c0f689568303001c10480250026083c0c0859f040113268bd92511c890cd6106820909920cd22cfc62f0c3a41ac395459d8a3e1a24333876b0c661be43cf45878c2a48ca2b9c51f041a47422b4c569169915be2f8946e8ad30044a374567830a3eb22adc30f14d10f961f28cea8aa70fc40ae455196420a42292c52518b1147e2df851e8a9b1f44a7f451f9366147c74b92f68a9715ec91e451f8a3e25ba2a1c47d1b111496533942b1bcd147e28f8593129a259c29281fd13651496314861b0c45147e835894f20d626cc00889668a330a8c84f45078ece1f34ab144f989f2079a280cb8b09fe2e52276c50b0a0e2e02136c20d04d913ae6cf82471e4113a65a683e716e10cce82e833289cb0fc41f28a8889c752547c78feb0dca3f9a233cce51b26119c3ec442580220572135ca771536109452441c3838609ac53444e18afa49ba114c0dd2b020514a2280f5045247da245c2ef0de111ee2878675091510362288492880706d49eb42298452185c13c43d794c62acc5578a87034629ea1daca4f19850e560788e368703145421082f10d7a1cbc3d243678e1205848a041b981da068a08dce270372046c0938da880fb2f9403e83d686cb404484d802907b60cac59c41718b1e05c218ec42d25222c5a186c6bd23a6447c95d41a388421af40d14309a6a654aca7b4307872a544a086c3e302190ba634e8ff721965142173c23b259a01ac0f182d70ea6139a171c3e702b90b1e7cf83ab1e890afe2dc85ab0562135a15ac4f309ea11cc5ef42a1809e469a105c3692801079e10581e72956140212bcf751b1a049c6fb420b83ce34fc1228d5083cf35cca558eaa83630a9461541a5834a15c20cbd0ef22b905de65d8e82824b08f411d862100320cc208cc18502b904168498421127e45fa080c3f50f05008e9608bce802f008c00b800f003e01fa07fc22d070102ce20f822d1dd102262e6878080ff4fac9b5407da3ba135a026c4511ff6124c38a8c72803b1a9c0c283f1069d005617c82f115bd00460fe8011009a02cc2f8801500fa06fc00e9277118a254c88d804f02de26f441f8a06803b17c4059804d0022005403e818d003901f62918593031a266c4ce89f716ee2c449329217073e0e8439982d70c320a5c5ab864505d22d0c5778b2717a62dd420583f5045a05bc78680290f6a11d45b9847b1e110056059859300220634026801500fa446c105905d17360b5c5b38b3715fe08b45d68509175a1b441818f1680fb005405985930022063402685c50be22dbc4fb8b77073e0e843e68b13230a554c5ab8b4315de104435a8b2702c608b45b9836500fa022c7f9844529462db478d83530d4e2dac03f87030ea233d488b8c9280ff1f343fd8681273a3bec78c83411d1501f6026801116ee2c9c0598aef13360e843e68b73133a0e7c5ab822d230a164caa98733031a17bc5b484e30cea15c4aad8c78802b02cc0c6804d0be2005400ed0e7002226f400e40158b2606345ba8b6f08160e7c1d082d716ae0ba45a18aef164e1c241fa822d1e161d3c7864011809a00543e4807d00221f0c29c8b72802307f42f880b3009a1e8400a87c900fa2dcc008807f0b8a21845cf911329aa417464483a11fe61044076945b0ffa2e5c9ae8d9b2872056c3f792cd23f61cbc11680ff10fe) (ReplayFast.packedGroup 6 0x238e7948e5e91c3001c06448df835625aa467c74f0ea62fca264c4c91d6a233c7d348dd858210dc7e98ec506823e7a46dc00706c5225e7e98ec5069639c225ac8db069639346d884b51ce50d0e44b8ecd1d5e0d0c71f48db9c063f8c25a8f18912f225c7d0833f1ced234e7678e79067e3e8a467c34b1ccd22de7678ec90dc63a8a44bc3410696398a289c513140214545d245138a261444501486d802221b2280c8970a0122b64568b950a162802456c51d0a1227f2455c7151ff5225e9ae8509170d22565678acb0a122b42407c00717291e8e0c681648d8b19d4790459d8e66466a1afc00701620d7c5a644e191da13821afc0b10b3a0d7c0088a808a071f24284922d0a0516760eb859c8c0b0e7c914459d816215ba1afc0b115810cbe2a291791211097e12f8a128453193c35341eb83d608a401787cd10cd08a60f5802f0412193c34488670cba17743b39163081221ac3cf41eb8552089c01781eb055e1b0ca8241eb83d6004435a829b14aa2a6454b8a770b860bbc1c1822915190a6e54c87cb152d08a620580dd041208a44079581028a020407a887e83d700bc0f580b1065e103c205829b037e10bc139835f01fa18121f6cf6f1dda0b2c795435f962e453c585856d0662306c313432f805e07ac88d88ce83d700bc0f587cd005e07ac2ee82091782089c350859d22c61b1416ed41d152907ae0f5802f05ba2f04598907f0d12219ca8286cf05521a443358091030a454c3e842dd90ce00bc10482dd00860aa4a4842dd8f6a1bc215ac2dd07d907ae01780fd0956306c904856d06be0ad43d687b503d616ac19742b5a67603f46298943274a0ad40c28691952a2dc41f78ba6856b2a5444a82b516e10d7e2559209005e17743b3824b065f06f444442b587de4134786402f805e0cbc07e84ab183648242b68473056a1b3444b869118522222197c6d1005f22ac5e0819f005e00445d4844306be41d408687a31f860fdc06e832e88871ad435d8c1d172900be22186b5183a00ba433c64f10cd110e0cf88ab17820d7c83a8209152a110c36888ad1521110e07e8443284922b62848fe68f4722ac5e0835f0aa7225454c44438da22ed447f8c1b08e6219c3c1435f91562f041af43b7a9c2035406d872c86bf110c1db8a9506be2d342a9822686bf0edc2218a95021a22b42ee88ab06be2dc4327822707d61b16417802086bf1db40df8a6906be1e7a1dbc443076e1ee411343b7844e004405888ad115608241d086c51426195c32786b114aa40944178493076e1e8a221c19f116e004422148b78bba22ac54a88b711a6089c89283d116e1234e00e8b4c916f22dc467c409044d22de05887b9080922b611385dd11562014214800f224a088a256c4d70c9e12b435348ab915a22ac0218227111a5242455c8ab115b450c3ea48ab844e193c41148a7952600445ce44e9802213a408c489b8ed613f244bc0d5037a50b244ac011174d0fb654483ed153122262f791ff041200a43b7805109ad21fe014836906aa428a439d3e5159121c6564800710df4f945c5486d83e22b22406cba70ed3004440647358b0a2f62398c7310e6a191a1a7ca9703930044401419f952e067c568834f03e207221a7c19f0f1a2b420cfca970022067a13dc769069d07ce13d81f290d709ec834486784f6427231bc27b0c6d218e13d92528387070c1a7422984520d3a17dc27b05f509b6136834e809b01341a74861992a0d3a174c2e9069d0d961b2834e857f0afc1a7485fa3ee0d3a1e8c27b07a1005e00b834e80ff01fc1a7435384f60d4a42cc27b1b45214613d91228e031c041a7417984f605e23b8c27b0ee11b1613d86c4909f09ec859484d84f6294a0a3c147069d1e0e3c1834e909709ec64847778eee0d3a214c27b0851212613d8ae0892309ec248484784f644b210ac27b0429210e13d889a908309ec692440784f6101a41fc27b29e120f613d90b6862f09ec18b483b84f64ed241cc27b264920de13d9174905f09ec97e481b84f6426240cd133069d205613d926a8d2f09ec34b480b84f6202a408c27b29311a6613d8698901f4f141a7480584f64dc2400c27b27251c3e387834e8e171c2c1a747ff84f64bfa3fbc27b26151f9e13d8c468fb709ec8ce47b984f64112358c27b20451a7e34f834e8d3b1a741a742af855e0d3a158c2b1069d0aa6154834e845709ec11542ab85560d3a159c2b3069d1016202834e855b0ab41a742a385460d3a06fc0df069d0a6e14d834e85330a641a7426f84de0d3a06bc0d7069d089613d8224844709ec111427184f609c2355c27b0d6103a613d80e884ef09ec13b427584f609d2352c6a5069d1a8e351834e8d4f09ec355440f84f6103a204c27b0811034e069834e81b303641a742278d4e0d3a0cfcba50392067c5d58a97044e07bc3ed8ad0844f089c54b419f8ef22e940e487e3152e1ee40cf81f9152d1e360f78a968ed31da43c682e88fc71f0ca7f46478c8e0d3a0e4cba50fc61f0c3f38a03175a07244908b9e83932b443e1860317024cec5cb8bc1171a2a5c8358bab0ec2366c0e447e78f862a5c75981ed147d1f8e3f18a3f174a2eb454b87e7169e05741fa87f68fcf1f9c3fbd06b17551f9e1ce8b631666041457d47e3974a41ac5d58a9707421ee23edc2e31a9d037606e834e8c0b189c30247d1830a3d0a174c6a305d1)))) (q (q (ReplayFast.packedGroup 6 0xd0e3518700866714a420341e78892079a196c5a915b90ade5d782b715350bfe53f8d3085972edc53b417b82f60dca164c2491a910ae61fb83f116a1040619b8100856f04045a942b380ba15ca157c18d191d0aae42a8c0084d3004452a40a18d0e028413442a58df20f7a139ccab195a16f212bc2f70389086e0df8408842b197c28f4207881a22ac39c878083cf13ec7ec41e589ca2d0c1f58a80836306c410a41cd96c2004454241c5940200444ed41b18bb621220d6cac316062b120d2d113074505c61cf81598b5a1d72049c479012504960cc842b0731032644f81ab0745019e7bf847d1f0d008e064802302b2019c3ca8625222a102a033c1250047032403380230cf60abc155835f01620f8c0b8840b18a218940cf842511c60ff4264864b11a61b7c0d681a51dad06b634486cd0da249e42398c1a834b31dc19f8fa482e30d7c3cd87950991056606480b1024a1e542058171064e0e8a0abd2b91fe104960648067004619ec15782ab06be04940ac81710dfa1bfc0d68157034a3a741a58f5482af05c429386fd0162055a0d6c0c902e21bfc37e835f055e008c03381250556056433d80b1187639540d28157870a0eec0ab840b0d9610d40f1879d044e33ea0d2c35f01620f8c44b87bd0572109453b417181624c8c9038333066104961c486fb06b64c8c0f240c9800e25ac0648067004619ec15782b30556049430681af03520d7c00381a50992238c0b895290fae022c0d641a5835e06a41af80b1000e06943eb808b073e50fc0d68eab02b23bd43a882491f1906b60d68e9d1b82391474881cd056e29da0d6c253048a320448b8f20834b0e1c96041258192019c01182af055602c430681e702e20e1c092417186be132461e95290ea607120acceab1cbe0d2c7c840c980460abc15586250eb217b417f8171038a05640644171834a0bfc3ca840b0e9e1d5c31280670cf60abc155835f000e157c2d885b51572183413987b5035a05c42788206835b06c4152833f193105c6003808b0fad03263a78625034a0bfc2f687490eb2008c15782ab038a06b410d81710192001c55d421b80ce0abc1af8007040f18641a141ad8eb21d2431285ed0ae202c417f81c50e9e08c40d291930f2a102c0338023055e0aac0c080072a1211cc23a87830c1a13e4a9c853f0fae177c04286f9096618a20d2c2ff11b602c431282310bda1e5420587490eb2008c15782b305560eeca1f81250f821a240ac85710cd21b3c2778007114505660d480c989f21832033c007019225ac03381590f2a086a0acc067033202c4064817d0bde086c2c28523016206043cd879d24520b22086c23115b503261cf806780460abc15982ab000e081c0d580670f2a189420591150c1a13e455a87d680cf081c0d681ab034e008c33d82af05660aac00380c90f3654a41b0840b02b203b40d285ef18a2019c0cf810d03ce067c00383e3149a0f5c5288a6514be170c26e41a585560acc10381ab11c1056609f932d0fad032610381ab05660aac0038159081606941dd9113019106961578023081619ec15982ab000e069462880c880cf019c910414786be02c40a39488834b067c0d2810d8162001c1f1810d084a17140f892d715a62b5426e8ac2834b0d7c0d2814907f906967558f9106823d720acc207035a06ac0d38023055e0acc15580b103020d7c1f184051c82056447882cb086a23740f484251766069412b8f9f01fa1e5a165c69d0d461ddc32e85710cd21c02164c69d0d461dac1f6875c840f02c41d141a5833e1b4453e8ed71f4a0d047f7415986be02c4103815882c3155ca94875c82b333240a3cc630682343201dc50f16fd008e3e182af055602c40c08007007641d42f6873302c20b2ca948753119e0cb41c794710f8e45743b983bf0fba051c2ec866d131e19a40d28022828f001c01d90750bda0b2ca94838f0f861ccc8ae83bf0162233c3b987dd0f8e0eeca3882ab055e058419687530302510c164862714d60f0401182ff035606a43f281590ae23c542779465028e22921e0c67704850e3e01d840a80471f94011889e865b001c83a87c31606102a165c03b0816001c01d816120ea1ccc3e1875d0b261f1c4b54161800e00ec83a87330f8602c40c086430ea21d1c98b869f08160f041dd8989232618ca01dc7c3016206043cd878f0f3a101411386a30d3a0b2c3bb865d0f7a00ec32f955b0e020e1421981570d9633ec0f1403b865a1e6c20280b103021a8c34e82cb0cba0e3c21c8a3f0f861e3c3de82af05660d7c2208b9f02c200ec1a18e3f070a519c25a403b800e00ea21cc7c30b261d721c7c0b10f860604351869d059619743cd838e865b02c40c086a30d3a0b2c32e879b0f860abc155835f065a0e3e1c781ad0eb90e3e3e180b103021a8c34e82cb0cba1e6c220817c85971a74351879b0f860abc15580b103020d7c0cf876b05961d742c2859302fa0cb619687a70dc2396c7c5834b1d490cb63e186e70dc60cb445b42cb8162060434e86a3000e1dac3fe819f080a1e6c33d82ab0eb60b2c17787ee859708e435188fb059610e421a8385071e17bc1f6c6610e010b2e47d88f30fd20fb436d8f731de20b2c79748fb995e1b6c65248f3a5aa3282174c58f05d10b861708b9c91e3332c63383411a1d0f163a79192865b3f8c1a58e7282af02c41e281570659) (ReplayFast.packedGroup 6 0x50541cf8b61226e2dc4202818503a2130a085cb4d02c60e7c2e5852b1ffa2d8408581ef104a159c33e808b0a66111c66041d583e21f8c83a80c30e3e2d340b1870303da28f45d4801d0262172c0da84a90d7613fc079839f16c24dd45b88405030a07440ea854523c503ce27f84a907e20942061c1ed0fc607c451e8ba9003a04c483a839f1ffa2d840c480c30a8a15dc5bf82bb06fe2e5435d84ff20de22fc07988c086ff07b43f181f1147a030c2bb8b7f003a04c41cf8b6103123ff483a852b17520aec0858825104e03ce87a88b5219a03ca15dc1d70fae2234423410b83ae100c3eb80ed0215075625486bb09fe2444837410b81162efc660804b0281030e3f181f1175207b451e839f16c21cbc0c48ffd0b26007409885cb0a4206d42f381d720ea030c46588d1021621ec44388d71172100c23487d701da03cc06289cf16fe022c15d83d881e71f0c1cf8b610e5e26bc1d08b4d226e2dc4202818503a21a7435189cf0ed605c41bf8b7f0cfe0c3c1a140c383da1f8c0f88a3d01860e845a640c38f861f8c83a801d026207c40f68a3d01862ea41cf8b610e5e3ff42c985cb0a42058c2988cc7221e07bc5bf84470ace022c07981d519822e5435d937516e21014189c1d1030907560b181890b9614840da85e703aa0f8c19e8be306fe21f444188b510561fac201846901da0aec8a68a19172903ce39781890bce205c2ff88d681872ea41cf8b610e5e06242e58521036a179c1d08b4d02c6331c887941503de2dfc22388170ace235c04585fe803b07c43f1907501861c7c5a6879b0039030e3f1907503da172c0da81d707d60f8c1af816303e22ea451e839f1ffa2d840c4872f0fae131c0ea80b70186232c079808b029208be446822681e714842f38b7f0aee443c2238c870c32203c23586bb0aaa230449c84df0b361eaa061c3eb06be058c2e583e3036a07c40f687e3147a1f0c1cf8ffd16c206245d484c703aa07bc3978593136226b4058818120ea1484085887b110e100c89b809b16e21db411380c30d361a843b5875d28f60dfc3f7822f045a0c3c18991930fbe195c403867f01e62dfc2bb90f0898f1f8c5d4839f16c2205c43d904d28f50fae3f190750bba1f0c0c2879f044e1db41f584c705b904c63f181311715080e10188688cf70e84336c20f002600940bd406d8c7e19047ee406b80da01acaae939085930bdc2b3426585920992314ca97151e13fc54845e38bc6377a276c4ed172e146c5bd45f98a9a159e28381c5055641ac2b34295852a1ea22b3c5f113b601c45028101074227c20e2c1c520d617e403889db0022281408089f1074227444ed85f9140a0044038810113e20e742b389f48bf315340e24567940e01c44f7810513c908de11b8b528ac7084c10c443f8eda1a5a1cdc39b02c90fa67038dc1049237321b6cecf051e3812176c2ed175d093e1278e80867f19743dd433b906210dc1608ec50ace0a0c7a24317862e3b8c1238d5c862f09541248d4085930b2478882471b110b2612a82c884d30db43ae42659d863a241278d3684333b54748824f1a7d05c60c0876b02e108161348af8829b05340e9c1d3185a0d1462441d386760ce4612416b8c5223e4146828f1889059e1d08230829b32dc626833f185d02ee1f483f5151101c63f185068057409401587b9055100ae291816d207216d42d9833701620da41aa836b0552048c01c83df0056074c0388ccf02d62ffc65b8c2f062e18f457b80c5029a2df403b80ba80e3148c14383eb18062fb42968b6e8057193c411802b0b6a148c0b690390b66081412e83df0432333c0b58bff196e30bc18b843f153e297404f814d00e201dc0b342198a460a1c6018bed18162ff429683ab151505b60b6905b0742148c0b6856322f905b633d83690cf60dac812855f0aae127433d912704321b8c2fc86db02da302a10cc67b224e099433680b10b6a16cc29181d30db62e2437386cb0d864a5410c426581620992373c67b224e02c40e986db0a4616942d9879f0fa6229c5fd46db8bf205b436d46e38a462a4a36dcbed0a5a300a365c523018a2e841fb8bfe8cf719ec36541d39872302c0e98cda8d97155c2af849c8d572a5c1778a768cf7157c2ab949b09350a0601c828117fe09fc5fc4281850e0a0464e466d8b62157c2d2855709ae127424d87ff0561158e2da85b30b62158c2d28b1902ca25ac58881e301f222222a3c0070a8e1022314c62911f118be6eb8de304fe37c2314cbf905122fba312c625051a1b9436c8fb68c4b178c36b8f67051e3a9a2f1cf63051e3a8a2efc1851f8916b61448dba86373cec18d8f6284e3178c1388e9d051e1f422cbc60f13821b84796459586ae4e5a2a8c2ff051215422b9c38725b115463178d308a3f00e413f8ca48a0f07143eb44f98dca1b5c4e184f91ecd13ee278905510963ab43c5832089f30a0c75344f18f2613543be44dd9c32385c36b8e14896b438c4e4872c8967039c07084d5014a02a4220c78b109510e63258836879f1a641e780ea881b1a3c32786aa84e3178c6ec40eb8d32202c0758270880f029c42843fd8852003ca3443f38ad22a021f6c0ad08510f5e6639121139d0f064848913117a23b4609859520390efe3e5855087330fc41f9438f8a0a429a1b0c03d26990856106821486b7176c28341c3880a070a15dc5970575)) (q (ReplayFast.packedGroup 6 0x2c41d1854700450dde2f8854d02b9023e00e808f003a2a621afc6ab14a90b0e05d82c315310d367b18bcb1ecd0b6630e862b0d510b063ab8ece8527192c0d8c68f0d4d0316a8485b12299001e062879b000d063e6a28e84800f001c0624171817e067a0a3c3d90581001e8388293073e0d7c05883eb0eda101420581470812084c633800707760ef4264888d031e55040d8400786be0fac20284090426102c149839f0162001c47e8ec522260b640b881a795362a142118a4882e307c420783eb080a0d7c204821308160a4c05888fd22263b146338c6518c20e7c0a3859307c62b3456a8ac30aea058c3978e45034e06ac4f081710486158c748874b06ee0de42b8834d08d2235c43b440f8b8a0fac202835f0812084c2058293016223f40cf82f51d5634048898c670eda164c0c085db0c46511c5638207109a48bc438440b87d60a4c003840b15f21fbc39991632525102e1f58293073e164c0588181000e102c05f95210e6646141dd875d087a33b2205c35f080a084c149819f16c654848c2954f111a492c59941718b260a4c05886150c3e19840b84409800e081430643eb8812008a1eccbbb002207345d4841716e100be017844c87a32d443e58b4c876b1f0c58995210a9a102c0c2869105360ed41f787cb16e50ed62a6840b030a1a441ccc76905350e361c68d871f8e12047e5438d871a36142418fc8871b11fc2a1437f9ee211f47b6435d8f6a1b421a9cf2b050e377a1a8c2f701990d3e024864f09650c9e1ae93f8862745f458c903885bf0d2c72b427984f21b4c74942bb848e3c7a15ccb61159e4b5c826904901e2107c414840285271e54062427b80222a4a01dc511007509b60d5814084bb4b5c52342578e9238ea128d11302c9092e2a68b70836f284c0088a3c82570814826801102fd028e05181b70255028e0518a4884372a4c0088bda83ab0d3c5d241d38cba1f020d2caf914aa081495a417f950a08b453b41619eae27920adc01d02b904c629081cb0325042e15c8399150103ce2f4817e819712047f240bf817e1f2400e8a9a818b103c01140bf952a007600e87e301e62b3c05f9075005e1c7c5a6835307e21c745ce81630b961c0c5d487ef042641745b0835110ee21e443d91290a6215244778b30817f03cc3f19075005e1c7c5a6871d173a058c2e58713003a2b3c2f789af1752008c113869d0c8e061427481bf16621af405f818d20920e7c2c98b31135e1c7c5a6871d173a1c0c5b08421209a03144658533088e411c33f85bf163605b4a1f81ab03a5031642e887b05be0dec12e855a817f1f8c0798ba9004600bc83a801d159e1c7c2748b310e3a2e743818a3d263e232c43d905d16c2424c3f740718d2a09b43b58458805f1f8c07990750f86042c05f802f135e0e7c2c98ba90d3a1a8c3b5875d16624c1c82682390d7a3c5a017c0bf005e1f8c07989af20ea1f0c0628b9d00e2008c18940c58b0a49dc2ed88c503aa013c231802304f61e7a038c0f30fc628f405f802f0262042c4d7801d159e41d43e180c500461a7435182e90c4201c4395867880e341d43e18be30a42173c5d48b71036e1d94abc8b95218207e403840c581e61f8c51e802f02622dfc23d87ee817f1f8c07987c320ea007456783d116e214e45ce802f026203142e7810b017e2f8c1928b4d02b622ec4e784c516fe12a45ca90c10742032a0adc7e301e60f445b89075003a2b3c05f8325169a42945b08ba911061fbc1d08a3d21262cc205fc7e301e61f0c83a801d159e0f445b88539173a00bc09880c502160f8c1af8163017e216c40e87ee817f03142e7881f117646c4921402f821600743f180f3159e17bc4d78ba920ea1f0c2ee83eb01620d7c0178b7f0b1e02fc1a9821b0d421a6c3b5875d0cfe195c38c87ef0f72149c2558213172a404c35d8eca817f1f8c1139074805f0fac01183eb06be02c43f19075021600740798acf0bde26bc5d487c306a6086c3b68539173a1a8434d81630ed600bc0388257017e05843ae867302b6242c37686bd1661056e03880bf0fc600740798acf04ae0d7c1f1885702b60a4a0b0c5570b260c840be8db0805f0fac1af87e301e641d400e8acf06a61db410d810b1752110c1258b9508d600bc25384df117a24243f7867505ea1bb2017c01d0fc603cc567802f1752110c83a869b135e1a843b5835f06a61f0c99781612ab6316c0adc2130fdd042e3f180f3003a2b3c83a810b07d60d7c0ad86190c1612ac60d82270abe4cbc1a9415b935e008c3e1858f06be02c41a986a10d361dac3ae867f0cae10f419383bb0349042e00e87e301e62b3c83a87c30262143c28984ff16fe2e548608be30962008c4918eac81e70074008838c803b07c400e81b50fc641d43e18ba9173a1c7493b85db118a056c0858b950d760944882839f169a3ff45b0818926ea2dc43b6879f080a03cc0f781310ace3fec2698b7f0c3211ac8e381ab216109463f192ee83ab193493b410b8fc6042c0f68a3c82171f8c83a801d173a49dc462804f135e05bc08581ef0ace2f0c1da873b0d25042e3f19075003a2e742ed9105169a49dc462804f0a4626bc0eb80c3044e0d4c3b683e10fad030e38e91a8803b06d43f190750a5607b400e813103e22ea451e80c30e061c7c5a6816303aa2e540858b7f208e143c66388cb11a2235444388b91042) (q (ReplayFast.packedGroup 6 0x6b42c988a925ae08b4177825906f621f4440867d108a47943818347184d09662908339067a479446588d1108a22e412c86730cea2b1c8cb8bc328f22b2a10dc35b04350f460c28789066e1f0c1e8951f15a607c414d43d185ce06121ccc18507c60e841e88399174e0fd454a439987c60e641d083d1030a1e261fa829a87c70f8c3e18c3e87a30f445a746178c2e390a1a6c2871e5d001e003834c8297001c0a545df800e177a317c0070c5d13e600384f8829b001c0a64217800e085a17fc00705fd1546003855082d7001c0b54625800e18922cbc0070b2d0c6e003831a8c8b001c3224787800e2f5a196c00706590a9600382a486e3001c1b844e9800e13a2316c0070c590d6e003835a866b001c19a42fb800e0bea3c0c00710c10246003809086cb001c1b2407d800e01f23bbc00710bd005e003801680ff001c03f4119800e0462273c00709cd061600381848043001c010476f800e2f8a02dc00700b51da60038c6c8a4b001c2924541800e1502307c0070c1d0dbe003836e8c13001c3044359800e0d6205ac00701691d2e00389c08e8f001c7724739800e206238cc0072a091c060038e348403001c10046ff800e52a237ec00710291bee00393ea8deb001c5f846e7800e310a371c0071aed1b6e0038f2c8da7001c91246cb800e433a34bc00729e91a560038c4a8cf7001c87d4679800e35ba336c0071d0d19960038dee8cc3001c7834657800e3aea324c0071e1518c6003879e8c47001c780461d800e37aa30ac0071f6518360038f388bff001c7b045e7800e3ec22f1c0071c55171e0038fb68b7f001c7de459f800e3f0a2cdc0071e1115de0038ec08adf001c75b4567800e34d22b1c0071f2d156e0038f948aab001c64e4549800e33422a3c0071cdd150e0038e6887bb001c1ee43db800e0f6a29cc0071f6914de0038d7e8a67001c7b24531800e3efa295c0071ed1144e0038ebe8a07001c77344fb800e3d8a26fc0071e0913260038dec898f001c68b44b3800e3ae2249c0071af912460038ef688d7001c6ed43eb800e35921efc00707bd0ede0038f3a875b001c79e4373800e355219dc0071c350cce0038fba85bf001c7e042c9800e3c32140c0071f8905a60038f6a82a3001c114907f0d161a3450b82810b7902fe7a782871c0900be00380bf0e3e089c2ee8151224a1e7c2738767033e0b7c269906b24ee00bc307800707420e74680866d076e0cea0a8c0bf0e3e1a84113878b02d2054416f4169800e089c16480bf0e3e134c93b867b0fa602fc113816907420594003876f0922186444689c082d3134c3ab858f0742127c24d803f02d2035437a4151a5ce14a40a884fa845f2dfc0088a8c842700445ca4151a5ce05441998372817f08bc05f8212864b163c33f870c84e312aca1a4213845e067c835827104260b7e003822705932234a7a4213800e0b241928181044e1a843c8878b09a6084c6218371138213ec235876f092218643ab9358842708bc269879124ee133c3c586a105920c940c082270bba04f409c82df042617ac904925b0ede157c23584fa8427001c3c88181075a0fac30c8eb91f72084c1a0878928a652b47ca43eb89a631f21d6c4d301aa036c1dd82130c32124c2c7849d0cae1bd4195843c8427001c75c821311510b7e09c80d501b60fc42728a9515362a4c1dd8a4905be140c54842df81b6496c2af83e084e3001c1648325045e089c322860f0272133c141819f178209c41f88a950a2e1424546914d15210b261f582c9045e089c00380bf0c1d0b26192822f044e17743c8878b07d60eb416f82c9033d0b7e003862d157a29cc16f43ad800e0eb4a7a43eb9a02089a192d06b07e508be3b382270bba08bc34d86a107d641ac3e6832488d7001c199815104010c9600394f501b6060432e83710c1e1eec0c281e507c21b3c4c48597169e0c9454b43eb87d630143eb43eb844e08bc003950503ca0fac0c287cd0c1d0f262b783c884e3001c0c28021027a09c21f5c7670f9e0fac3184463889a1f5a14fc29f15011166598801114ed11362cf89ae88872a040088b4c88731994013874b0eb6321220bc0071f7650c47c344139f0e09fc7a7440f976600440e68b3108262dc21e6c00720ca3b0208bc00724b23d941228eba80ab001c02a4001879a214c816809b09b6045c06380011011102e23c8536881319249ce44058a9a0ec20e4c1c917490fae5e084390b8d0a26003828924a90ec6047819e817f067c83580be8513001c2f18289051a36f21d7cea306723d621d6c00718860dc44214283800e3b3c7dd82831e9d0b9e1618b00831f001c0b88185076a1c7c1f582e7031e10cc52481f5073e284a173c00702e21c7c0c283b507d62a240d980a3075a0ebc218949302e20ed421887c30ece460c1d1818d29d62714948812b1db9063e38f8171076a10c41d18007030a05c41ad83b50e3e06043e1876723061c4c38d86dd03ca089ca5083eb151e2a0454b8a8914ee2a442189493039a0c442548a930a4206342c989c507621e1c9ce81ab05ce1d4452a812b031d0ec62f0850718463cd445f83b111b10fae00881f1158a0f9c56043e3800e0614348829b03e20ef614d801115a21f2c569416982d2214215dcd9d05763b4a1ddc72d26590de65d28011152d055e01a815681631b7469c4023844240244e54007800e) (ReplayFast.packedGroup 6 0x180c0988eb3145e07b48988ac126762d22060c27b168e2a042b485f1169e07bc14f80c11582353c11b82e702b6180c0574237969e445482e823716a62d041c08b2284f72a045e0856884b315d488c42518a2e04c2125c49f0261084e58c8130840b27ac80c80ae80a70b3402941ff8956079e8cc8130838b2d5407740af8a9a01de22c80af038a0de4009813101de19d403b895d02564b0416487570cc101de1bc80ef0cea00843ab80770a6d02be09880af0aa6092c1f783a50d22004c1bc85c301de0d7ca2341c5815e0de412583a503ce03f40e282f1040a1a4417381ff074206da102c13101fa03bc1bc8675061602443ab853283cf03b400983790262186410986bf071e22f4484848b040902be3e680af0a9a004c12583a503ce0de40e2845905e209440898227100a34049af42518c16004c09884b7273e3f64823844904f507ae22c876715b603bc39e812b05de3bd20f3c7670a9a460c35a81eb03ce1b242a683790ece2b6c009813101de1cf409590a90d8907ae12583a5044e07ac402802e83cf084c1bc801302624e7c08989b703ce2e72125c25104b22a24008824a84b3153488d85528427084c548425184b2092c14d854d04a101d603a80ee8537096414d854d222a04c40db8ba508b2301c07680fd172a0e3c46088af09122be214dc24b04b3004454481310be2004c217859d06f20964008835e85271bf460342598b861ad42f8838304090946217825084a70c44248423381da08be0d180ee844b24e40d2d0cd02c3424c0774131826205848358b8282c3058451a8131034a1f0c75941a5844a1de4546813102c228d42f8810107422d120b0c13102c21acc5be416184662de4098822f13f20584563933b16f612a454681a5170617442908225170a1d845c083b109fe064c25e88b3124a13140e59440845f2a34112822f003a2e02117c225026217c454681a5045e2e0a119d143026108be0808b45074208ca112c54d02610696835813082c307b4546413196fe08bc44e40ef834a295409889e503f22bec51182531632163452a813113ca2bcc185801501de07bc90c846d156e48e415740ef844a295457a86bb026205844f287a115be0c2c00a86d101de378c9118e2284a7288c52a822511ca17545798af10f421f8c2f8906b15fa1d840808ae705e614bc57b4131a0d6450c57986b315ee29541128afb0f420ec457e813115ea4cec55b87610b1607b42978a2321a61fc457841318ec2174425484ff097a1004459892515ee13140988220844b153457f421b88f212dc224939f0c29075e27d83eb08fe17fa03bc20500ee06dc0c6820500420de42c9839f0cea1d5c09582d70cc106b62aa85ef272204ac281418f822e140c129866c82f72a442858a9682ef151c1a585de82e3058c1a383451cfd058e76c8577069239120acc75702ed044e5478011171504361389051284903467b88d6709023db2012c01310d6150434b87910525004e0ac8013044e004c2ee87c302e21d9c1da91850c621c7c01286990f6e47741fe888d02d5009638f87b9005d004e08981590f8605c40098025152a46142c7810d01a206b41d0871f147a1dbc86081f914010436089802502b205c48c28a9517162e943e18013030a2e54086951f05ba2dc431383e7169a1c7c174410d876a104454a8acf036a2cc48ad81891f2625aa012c1710f86056408680138ece083c0098025041206041d0871f08ae05ea086c16302e2044c0ac87c3021a0ed4399858f031e034436386c907421c7c1ce927314261dbc39581ff086643044ed418f82e204341da8411152e2a3c2888a7702c61ad408981590f86189c54881d72a3e063c41d82e883af292407893a9118e25ac432839f150a3e6c52a410d8022200c0b88163002204340d6c1130b1e1ccc1da87c309b2034436386c9035a10cc939872a821b07c40b18171022605643e18627021a1c7c67687fa821b00440b8810d158106b6089858f030a1f0c581839d01a2503a0b1c15902e21d9c3e191828227044c5bf815902e20d6c5ce8b8b174a061454a81ad169a0f9c0b18b7123aa446c5ca8acf01a207b42c98a3c835b2a541ad8b9d074228f423d8af882271f0c0ac81d70e3e139c0b89185074206b40ea835b0d6a06148558c8b17922ba4112811302ca25ac0e7821a844b2ba4a7d83d702ca25ac0e8821b883a078a0ebc171021a0fca0d6c86d151d05de32187510cfe1b0431840d1830217ac0ac87c30ece0ed4399918506b61b1c36486af24e618c43b7875d0ebe20dc2d2843d070a0e8c85480d108da551c0bb842f0fad05de98486c9030a2f1c9de90c101b251bc0868b9d152a41340b181d11b5505661cc9074821b06b43e183b5066e08c48c1954f02b2061414d8a550d5605fc0868337044e1a84446822502ed06b60c283f1021a089c1e84159873e0614086896b076a075c21783bd09ca089a086c3d104361f0c0ea8767066e06042fb83b5230a1ccc20886b5035a2a3c086896b14920e7c54288a904b2056432188370ce626241a1830f06be05fc376837b110a245212cd1850e361c4c36e8a7702fe2a440788308821b1f0c0c283d1230a0ed42fb8767066e10bc08684e5031e18c435185a501a31ccc1d1815901a2164c4c49079130e54320d6c3b508221ccc0c287c307ce00440e781d103e2071c4b587d71592))))) (q (q (q (ReplayFast.packedGroup 6 0x39d217ecbb508be3f1c1cf843a80b32cd41488bab05ea0a3c5d782fd212a40fc8ab8b6516ea417402c42fd97560a441478baf0d7a04c428d82f505f90bfe0988bab0a0a0a3c59a8baf0d760bd48a18b8f205e22f417ec90903290bd614783b085c72c34098428f953215344064225844a40fa0cac48b01dd007e0218019003e4bc4303939d065216ec0ca4177851a0a3c75041718af2204c88741638026058c0b8817685ab043c3eb42ab8b2204c20d9c6330cb206ca13ec6fb06c905e624f817884ef21bc5644245871a092a120d47108661efa115c1f116c1088e56983f71491085e26d82d51659082e7bb84811f0107de0a0829083c70e942ca411d892604742f1418f85ba25aa08fc88d023d047608e8111099104d62d985af0b76110208fc11f026a012c26981d701cd04fe2508130826b047c0c7811f027e052c321906b0efa06c426a813503b34064098413f827e052a0ebcb3f01d104d60eb82410e9604d423f827d0add07569738222831f0154010413f8fee047a09ac60d08fe0eda097c64f0d1e09dc41f800f25ce08aa08fc149023e0a42094c54d033d049e10b80ee823f047c09384fb025211aa093c135024e132208fc3eb092604bc263411786d6082a067c64b054102566c586968107224c81e8cd680c72f443ea4061827e047c14840558eae018402a82fc80c3015415684f10eae052c227903709a647842c193790aca1e2c4264055819e0154812808300c628a404a805f00c203bc06984990556323c0b24063a04a018c06e80ef04b20bd43ab800723de034a031d02500c64e0c3ab80ef2586034e08b818f0cc1018e812803f026e03bc041805501a641ac4b5806328a61134259870b048a018426f40d389f641ac031c96b089a514c069803f0e161cb4040806303c64d8430c41378a3203a4278877d0dce0dc43c580a881070154077808303aa0a4409b82f90f1a0b8a0eac58d0bd203bc812808b04b249f42fe81310b4a175c33a93832152045c05e8660810703bc0ea81d9011604c422787570cea0bcc29c82f50a1e037404141d981de015414881f7026f0cec09084fa80ab409409b81d901de015424693431082038c2c8869f0d4a2c643eb81f703aa118c0c6855509f61dac4c388ac80ab015402d41f78522410c17c81f705c504de09c8137204a0bf40778055878e015217ed02500b603ba179c4fb0a6611f42ff414b893e052c09842dda8a61e920c5c1ef052101e644680ef152e0b9403c81310a9a004c54a822707722a6203cca77152e01e435a86bf283e2a4203ccb19111a2a540098a9712c60b9403c8a9105ba013454940798bda0c2c4b1900708da04ec07e87330b1e330403c84550e76062c4b542e9a83e1b1c803813b08da17b4399858f20ce01e432f87ad19821d34340863308aa464c0aa873a85bb142420a42b995221414314850902622c6454a42af868e0bf20bcc481026105ae34b86f502d605e2150d3850d2d0a6e236813084df204413c826f29390a462fc850684f741743eb425d8b1204c212cc19f152e15340e44185830a17344be8a8e84830bfc2a8856704fa0dca0dcc89f01dd06ce19182a4834f1a3c13a83ed001e007c6a541858ec23c748aa41838b1e538a060c52302da40e201dc7f301de29243eb896b0106008c060803b20350306406808303aa03bc06082ef04b9030607787d712d62b3c2e787c3288e04c43f88acb25ae01de17786bf077e0cbc148403b8f9a01dc83580c125d241ac04181d5007601dc0c184230842097201dc03b0a2213fc3f88b9483071cbc83580830182173c1ba81d50f8601dc0c184a90d761ea4933821a8307030403b906b03062b2c0f88b9483071cbc83580830182173c0ea87c300ee1fc40988183159e15ec84b86bd04b9060e3e1859925ad03061ba906b03aa1f3403b8083152a2a6c0d3872f018214443e192410a96151409891710fe22a4203bd06b0106164c2f7818d073e073407783a10302110c03b87c30f8a1f343a480c30e5e06142748a892abe0f6454a87650b5606cc2da85b9037617040c18b1507ca15c4098846f0e9e0d0a0c2d4d503721162061ca9b00222ea203bc39f031a41ac0418593004601dc2228629002604ac16b8f1a80ef41ac54a839f039a04c403b8a9b00262a5c2a580c18632239a041cb8b022621ca011c18529fe030c01184b70106008c060818507ce53fc0618b710eda074425b8259208e12dc3b6825929fe0724009803b1c51020e06083e716e21db41f881810b22022c009825901061c4c323867f08de2c6c67a90370481086e0e492d70d7e0ae2041c76d04b2020c045839f0b2203041f881d1030218c417491930b461694195953502061c2c0778dcd0482347412383271b81030e060818507ce07440e780230b9e53fc00881f1158a1db4061808b0392004c288821b159a09662ed871d0c61086e98a825911d2111c45a8cc1159612a426240c3802604c425b918d01862b320c2c02329fe12dc0c2827b002207c414d8131043649dc15088c48537022c010421b84362b3213dd4ff030a008c08c835b00422e7410d8237811604c2011c0c129fe20341fa8237002607240ad8021084a07c40458ad515a604c42bd8022846f53fc00981c9018208dc010808b00760cca11bc2e707ea445430d40c1969e2a042b48921169609ec5a380c113e2) (ReplayFast.packedGroup 6 0x8c40f8872503021c0c2e8841f031206d40098b4d03da223c51e8b710fae05cc2ec852322920f8409040f3883e06247fd81f1024225ac4d788f70fae134c0794121826206d45ca861912f503cea19816f11ee117439d826c807700ec567802301d21f5c08d80ef05de08b40fd8a210242223411180f32582140a090c0dd159e04840a08145258204dc0e8812e826f050426f808b04a104864bb8acf259a048409781d109be145c44a813105d204ec010412f92ee004c6e48dcd0a2e225417481308243140c0e88dc28237009411340f38446047a011c0e900462b5401d8013159e40fc49e88ed03f628840fe82910b8a40740988977096e45241709315112a08cc80340238876004c07481b50312107c0119299207e24f441581f10fae076c07680f1172a12ac803920909ea04c413893a5176a1a0c57c904d0cea3c42011d299002640fc35e893b1186243c0f8827712d61f5c9d48b950026008c09880bf0329008e3f883a1004503a60798ac3045641ac07440f381d241ac0e640e9808e03a40e680f326762d74090811b22862d6a090c0e9039a03cc99d8b5d0d7e011c2e889971632180c3598b5b0f862d7c27f837d0a422d5c0908b670da21d840c981c70b8d048699d842f016a1c6487384c10de24cdc2b68587042a021c8fa411b826202bc5fb8b6681e70a440748011039a011c2a683b102022d041d081f9146103a6561818b023603a456181ed03e228c45b0927d0a9a3acc5ad80f30fe213fc5ae411b958608ac09880e922862d6c287854d01e710ec5b386bd270641447e640e981d22b0c965854d16cd03a61158ac281cf014432a917d1a86045c82d40a582860a4202fc303033d01260228049201a1944462907c8093012455281ab0a79012602280250d462a94a9c8d430b06123c024805f0bfa059202fc39d20d62b8c26680810fc20d5c97380250d461a74356889b0386053c07a843509490126a9c848f008a00943518d43154a1c740c085830a46009485e83a30e1e0124169805f063e0a5c4b540498302009402483a280bf009434e85e90bf61e2c20d40498e1e03cc3a1831f03350096012805f0091016618d8353051a09fc6e94049911a05ac01280e9080e04dc108402f8ffe157c0b68039279e13cc098802f04fe13b42a4402f8b6a16cc6518ca508fa09ca012c049004a03a407391dd005d0126446816b004b009402480e9052222341a8819e804b0294024811b01d2223402c87670f9e009434d87d70412193c32e80af02da0484149812e824302bc0b682090c9e19742f6811f0e3207940b2818d0b2215c423783d50c650296024811f01d20a44446926113221e62024c0e901ce012408d811f01d20a44446828b10c64b9c3c580e10fb60d3c052812102da147c09886190a361f3c0cf411b81d2068414e81a120d603a4148888d00b2004c012811b0c6202b421f41a1911a40940d08524851703a414e421181d2039a0d9c6f920aa06ca105cf4708fa120c6ac41f39e9a3d2423f8d5c83af127c09881d703e6082c6b541f388fa120c6b441d7893e075c098417783e605dc2d68ddc83e718742b7828b0bfd075e7c08d6d08fe3de20acc58303e503a610880e901aa10a40ac80e8826f409401740e9842204dc01f80e90a32409444680590dce0dc4054878b0c1e1804009413784220a3c09b815983ae00ba09bc1a1026e05640988211111a03a4024860f0eae096408f888d02aa3bf209bc211111a003c06a81d7026e068430741d7a04a08420acc211111a0564269804b03ad05661088159051f029c2144159893e08443fb802f02b10a0e3a586db08fa0bcc5568ea084230844327888d105e0522108c88d02d701640b541a1a0d6004a0aec49f02ba04c20acc80100b205620bcc2c1048e1d5c78d415d823e057402b82871e8d057629c8dff050e3d320aac67501dd0486ab784ab2879032e548850915290166065864f0bba01642eb85a7106e09642809199017d032e06585d700261e4c3c340cb80b2175c00985dd0b4e1e4c06582590a0202fc8cc914d106e213c09d8c6881970a440738645250604840968da8817f04c49fe850f1715017e327882e80b3016405b85d7002617743c9833306da498405f40598bba01642eb80130bb6017c09891910f263f6419991dd0506104c10882a7224e032c3ec405f8f26016402f85d7204a004c20b405f8bba039c2eb80130bb604f43c99037093e0a9c321931d050501662eb80130f26381202bcdf91a3205e46ff4047953220345d5828f175e015c5cc86bb153201645c784ff166a1b442e3805f05ea2fd45ba81cf03a223943598e751c020cb402394090742409a02fc28f00ae2eac5cc86d115322ebc02c8b8f09fe1aec2e381d123ba380202bc0570b92015c02c858b0be20bd41478a9913722ed416d8d2b2006169c2d885b70b7212c40d086cd2a1219fc386805f123624d43938497033600a40ae82e7087605541ed42db851e2ed459a805700b20b6c359891a85b703b402b846d175617a417a828f175e2a6433f80ef03462d9480c85a5084e06640c882da80b32c6402bca9905fe2e6402c933b15a60bb493e805685db2a6417f8b9900b24cec569805705fe2e6402c933b051e0bf41cf82ec85fb0bfc5cc805915321acc99d8bab051e2ebc5c794810262143c59a86bd05fa171c7eb81cf2a9a)) (q (ReplayFast.packedGroup 6 0x3a62298130818b19fc0984081810204c2061c583026102be2388130812f11bc098408b8b1e04c203ec0250e61014e012864680770bec3c040238cf601f200ec21909d609540ce401180460e7c00e801112d500768358023073a025c00e85f104b21534023815b07ea07b4517401d808e17c40088ac107ea02ba008c08b0076025c029933b052215340cf82f1003a004466287d3040605f41858e5e802300ec04b80530a9a067c00e933b052200440238101053d02be2a680ae80a700ec00880530046081482e940f015f056c0cf4097873e008a01dc0230076562c01180af0736004404b80c2815f014c0088b95004603f458b80f116e1025e008844307ce046201dc0230e6e011c0298011172a004c0cc808b0886040405784310462163c4c38c5d0b4a16c40ee803b00221a44011873706f2014c5ca81990522025c178858f0aaa261a01dc0110d2200ea04bc013015e182c3ea83328077008c39b837900a600445ca8013033203bc18580fd018a04c4057803b0cea1f5435e82df0d26167a029c053004603cc04b8291059e1f5c13d83a109d1025e04b80f30522014c011876701d203ac56d81ef159d03ae3e6809781e6014c3eb80f300a6136401185ef033200441bc905d0d7e1a44075873f015e10c48b98d5f03d216d42c78097020d03ce07980e9802203a2079c053135e096435f801309b2008c074905d16e203cc023869106fa03ac5c580af086245cca8386f081e7014c01180e92b1603c61d2839d09d103ae00986d10faa167a074c05306c6008a061d05d16e1014e2a684d902521b4400e805309fe1afc2f8906b0b8e33e402380b301160ada059c4ff0952173c3b08193097a072cab0408b873a008a035c06b047d01a62828fe080a7450c0268b8d0be2008c3bc854d003a04041ce8b468047008c0e48023025100ee05780c2804703c401193c301d200ec011854d00d2014c21d858b01de08b404581310cea03c4835804724fa03ac07985e90b4a16a42d593911e2202cc3118f0f0c2e0fbc090850f043e0f745b5408b81e203a401d80230a9a01a421d858b01d617a407f82911d664064641808b0b4a0c4c07793910eae099207fc0e9004600ec02980eb0a9a10ec07881ef01e703cc09880ff16322b2207fc54d15aa1af403481131d661fc407f84ff1595044e2a68ad5207e24ec48786bd0522278ca5c9107008d03fe2a68eb30fe21b447e640f38a9a2b54566906b24fa011c4988ac881e3008c2a68053007603a40788a21044a2b52078c0e90076008c2a6806900a603cc09881ed148640fc49e882b0806406407680f10b4e400c51c40f3804603ac02981ed0b16153451d8a43119a41ac51b8931008d03ae3598022817f0fd41bb40698842107c56a405380a6008a01dc0230076014e2a6801c8077008c01d804da0d6011a01dc03b052207e4011805302622c64011854d00760a442f880e9009a290c59e8a36809b4354076822f0ef20132029c03b05221de401185f10a9a03a402990d504660132029c51b0a9a290c3978155061901361d082b68077008c2a68023007640642eb80470c061f0c3599143267617c407483030da204040268b9b169240fc1d08939034a28e2026c047020238cc026872f207e24dc49c8927219a014c5a383a102c228da029c7611d1e0744110404d808e38cc15b8b9117460e8425484ff0a42290c2e3857902be07440e391e30ef655e201dc02322864cec0748131015e0554181801d00762e6c5c3872f0842143c14a403b803a00ec48488bd212a463c81f8b908077007428281948047008c008801301d200ec061903f1272433457c9093034606dc07690d4807700ec14882f1004602bc2c78733002217bc095830b035a01343488c070e32430c966806918d61e8c2b8404d80261f340f5403b804602bc2c7801101d200ec0c6911501160e8416b8b71294604ac22183e704a500ee0748023007602bc2c78011089a17bc51e818700a6148c1ad8af9209204ac9c880bf009a17641038451111a0564075836e817f011c0088b950d7e004c089850106fa1bbc5b88909016a21ec45e830f20de153c07f40538046004451e8b9d02be172c074818700762e5435f80af089a03cc029812f015e19fc05f412f8b1e4e6c24d806f088e05c2029c12b002228f45ce815f015e163c399844d072611bc029817d281202d420780bf04d21f34348862306ba166a079c03b015e021c00680af064a090c0088a3d173a057c226812b00a6013c24f80bf8e52543439987570f75014ea868e4e807702bc2c787330022113400980fd08da430480280c50b4e04ac967818d092e014c51e8087059a2e740af90670eae3942011c03b03e203cc074803b083e06240da8023002626bc5c5915b172a412482680bf004a1f348c28b130e7a1da477a86c70d9210cc35786a305523c94748872b068e0f2205fc0e9007606240da841f01e62e2c8ad8b95017e07bc148802303da28f45e187330d021fc498b40bf81e6011c826904915f2008c2f68013026202fc33a86f3121622d433e892712d6164c097852307424e445a683f50cc24e0c854412f82622e2c0098b9d208e331c0e793be81e703a401d8023096e03cc17081f10fae25ac08d80470026413410d8b9527fe08ec1d08b4d0e120fd4324874f0591048625f862281e7046c02380f30e4a) (q (ReplayFast.packedGroup 6 0x3fc0db8d2d015e08fa06ec0dd03fe0354077801301d2092c030811f00f2017c76b8da104aa3faa08fc07901e3046c3ea40e981aa03740ff802501e201840748757002603bc03c811380be342c68487e9022503c65f082730552004c0ff80ef011603c42b6856b0aca32143ab87bb00be044e76b8f23048e3682085c65f2a190376077825903a201e436881e5021e03f4076811b04260ec40d1896b073e07ba06ac88d004a096418a80d501ba001c0ff81f51bc63e24143862502463cba06ec025023254340a08689021e1a5c07b827481ab096418a86430226053c0ff86970ffe047c0fa834d0c5d009601280d503b2037412c810b022607fc06d410b81ba0094109825903b2044c13640db862a04e2012c0d503b2037406d802504b20c5427d8ca5194e04ac08586430226048408c84d523ba057c7c181b301f607d20afc3150226509409cc1f51f05009606e8025008e096428b81391082047c8a181a48273037413f81d881ab076406e80d501b604e409e8259023e065c0fd83bb02be0a2410f810f095613cc28b8559119a06b2144c1d1022650940f881f5072909fe12c821f022650920ecc0dd111a03748ee81d90d6206820ecd1dd01ba09640ec81d105d6409414141d981ba036c446821b0242135426981d7036a2104040817305ba07644b540598512048c02c427b82d20b7c372833284ef0aac0b980f084e716942d884d684db06b428b81ff019509ae28285171729019e0338f8c84d305042a04177851205dc23e86e284cb09341e180a4818b022c062425384a23e2423e8f8284a33f6c7bd86e51fad093e6528cab0dae32ba11dc47501f613ca11bcecf1e3609247f2404982360122119c4e304b108c62c58757200108be7e88f750dbe3f3a114c21305a9080e0f681f10e2207920fac1d10d7e07c20e5c3171a5e093c74c41878742083a0aac7f3041d045e0fa81ce81cf080c0e740c383a21af40f2408f8a9a023a060c03300960a8203bc1e503da10040f840078396001c37286df0b7d018682d83a100c2039c0778047022e01dc0c3819b01ce45f432a80510066030c06080ef25ce0d541ce817f2722086c0aa8746830f03bc4b581e900260e741aa81cd016a04160e8810503c901de0d681e90afa07b407380470caa014401982e5059e09640e883bf00ee1ad40f8818701fa25aa0cac32d0335060e217819a822f01848be85d3022d0186028865500c2058c114406185520e844b5822f01ba014432a82090462051407a872d01824b9c06e80510caa060c0308209032a21fa030c24d01f20182118c69f0ed508be1d082ce845308a4109422d8a3619d47c0422984520402115c05d012508a69b3939d217d089e87f84ab201e1be2112c51d0a162e52053c0a701c1082e1e1803080a7060402941f38496082c0f9401180224bca111c01125e9087e00882b880f3004403c40cb8022032a0bdc01102f50006008800082af00440ab417f802205fa10dc01106bd0866008862884230044165420f80222a02103c01104d50816008850c8407004465c41fd80220ffa0fdc01112c507e600883f8818f004406340038022000a0f8c011152107be0088a8483db004454741eb80222a4a0f4c011142507960088a9a83bb00444b241db802225820e8c01114ed073e0088a48825f193409741cb800e14e436c85c68393083c10686fb03360d640e483a9074e3cda0e4c20f041a1bec0cd82c706b1058e12e85810201050e3ab875b2002058a05fc08b01e502ce0088a81292e0532016c6790a6239ec1a28ed2802302cc0168011164502ce0598779039200b405f8142839310140a141c389561a9426b8045020102ce0e48046805b00440598abf074200b2059c143038602cc02641c382861acc0088b2e8167073c0e581430a42162c2a681d103861de49c18259076200445958b372a1a017c27f80b30b8d07462fe85a701fa13cc2b68c8e839f0e8400881f91455072e8a18142839341ac0a141c7a0ba066a0a1c01108b2050a0e1c011165904760cd811d163a2f741d585bd271a356a0dbc09701fd06d62ae856d01e506c632f8132835b2cc40088a94834f04cc331865f215d06961fb8a948343134c34b419f885a066a066c0cd0291067612680928317054c0d5835712a10316062818a821f12ac087419b951200445934199890204fa0cbc12b023d065607a82dc832711a4242829a8317025c0794187853613da0bec08b053603fa046c24d0119043e14d84f281c3043c070408d821e0232083c10f020d0426087810882f3043c680414982920a420a2c1450521021e0438290810302041484173846e0a4206ec0dd0521036e06d8290827304e4148413d827a0a4207cc0f9052103ee07d829081fb03f414840f581ea0a4206cc0d90521035606a8290810b021414840f781ee0a4209dc13b052105c60bc8ce482a300940a8416f823612b20b6cd23049505ae1d784fa82cb08340d34161804a0d0a09ac5a90269057e012822281630834058415b841a12d20acc6fb032d055620686c2829f00940d8406d8c7601b20a1c01125ad05060128866826f00941144131804a20f2097c0250d4d042e012810a8257009415a4129804a1df2090c0250c6d046601288588227009441c410188f2119207fc4a3026103ce24d813081e3127409840eb88aa04c2043c0870261) (ReplayFast.packedGroup 6 0xb8c05a40f9802e15c40c6822881ef17a42f687d481eb005c0bc82a881d7450c07540f184ba03ca075c2cf002d039e1d280e681d30e9408e40dd874a4e8204ac3a50129036e1d2814681ab0e9416140a3874a028a05dc3a501750346092819a81730e9412f40b5874a1a42058c31d033502ae1d2877681270e94173408f874a279a042c719033501fea38819a80f31b4c0cd4071a186066a037c1c1033501a60df819a80cf0f7c0cd4065a1c6066a028c42b033501161d28436808717b4990403b85aa005a00dc01b0ed60932015c5270a5206ac1d08187073e0cc40a6400f801e041a012d1430025007e8c1805f1f1d005e0128673003e005c12c82e501aa07440fa81f10a0a1bb48a18013078206b2012c01f002e035412c80ef0cea01e40fa81f10da201a200fc01f01aa190c0d3401f8956046c023801704b20b9406a80252286007c26b85d90056010c154803a8087052c0d281eb0a2e057412d86b502c900ae00b813b00f2043200fc0d5002e096400f802b01de19d4255823b008a024c09d8271284a4144279855f08d247bc35a806f088e450c009811b05ca193426882990dd6244c45884870af626bc59883a10cb6089c17387008057223400b401f895608ec2f5801709a200ec10480610056046400f403ba28612ac11d825901aa00ec07792ab08ce145c0d6403b804a07dc8a185eb215e15642b6855f04b203bc05c826d08cd008e02281630bf9005e8a18016803f1934030812300a2206c0d98196802f007c00b811b0762035407880230c9a00ea011c01701e2007c012811b07620cd406a82690da223fc43a8061021a13bc3c184d1015608e403281b90cce070c4b581af0a4606a42b8401f802e046c1d880d5228603c400f823900cd007e00b914301e2007c08d83b104b2010c103822e803f450c0128023003e1a94139801702360ec406a80f100ca10ec4b58071007708cc01d90af08e604ca038c1910da2414405582390e8206bc0dc4065802e010c368905101fa09c2021c01701e2046c1d880d5007603f4a12403b84b2017c1358fe68047007c352811b002e0ec406a914301e203a411c821b02663e3c33190af00bd007e012801702360ec406a80dd0d2e149405881510baa03c200bc025003e0cd400b8145029203e407a804500521cb40dd90e7012a13440a88060802f009419a80d500461a5c06e86a517c21a3c02181d30cba096400f8017001e09e40df803b01fa042c69c9173043603bc33a817f1ddd00ee34b83350d1e19743de81d301ba09640528041043603bc0d886750e9e00b47bc8ea51bc238847c5863d0445005e012833501aa008c34b80dd0d4a1a3c021865d003e0194137803b037a1fe400b406580860094011869702b6007a00bc02517c20cd401186970d1e035406e86a50cba010c3de81d304e6007c2f6875904ca019405a801700fe0cac396807080cb00945f0833500461a5c34780d501ba1a9432e80430f7a1d6413985ed04de06740524043804a0354011869701ba007c21787770289008e012825904e6007c06a864f0246008c04280fd2286010c0a080648087009408d801f0292450c0f080430e3209642f680d501d61ed404780070eaa0c1a047c2e7074208aa042c0250289008e01280b10246007c19a80230086021404740b18b5605bc15f408fa85a0a12042c05d01ea481c0144023804a052200fc02501aa007c0478085014a008c0cd80d103a1008e19a86a50d3e19740ac8773233602c401180db057e1b0c1ee40db8d2e1d5c0dc8d390cee0e1c85040b18ee60cd4352869f0cba466c0ac85ed09a2132c030869701b606e469c8677016242843a7877481b7556c10a83d30e9a464a068c3350d4a1a7c1d2877700c22f840e98061039e086c0d8841901a102160128335011e1a9434f801f01aa021434b8061057e2f841ee81d3033606c40e881cf0832086c1bf8f6e810b009419a808f0d4a1a7c32e801f010a05142ea80d5004a02b435981c3254902160a2826f00ba02b48cd92a50d9209f4042896a811f007c12c80250236035407b80db011e037429240f781ba1a5c3278141026a2f4206ec68f024604c40978176803f03540128259003e03742a6801301ee086c0e240f792d6009419a86a50d3e197406a81b1073e0902075c0250d4a1a7c19a80d50d2e01845f0833f036203a6030801300cf086c03340dd84b217b408d80db0baa40040478557079e149206dc01304d21dc4292401f84b200943da854d003e09b402c406584d6036a00fc0250f6a1ecc12c85ed01aa007c032869700c21d5c10d81f504a501963ab802500ca048c19a80d501ba1e0c074866f03724a9c0a240e9804a19c4180814481bb149c06e8c1680cb01940a240dd8a4e18842ac826508ed007e01287b50f5e0cd4a1290af08e61e0c00f8d8b07960f1200fc025066a42bc2398783284a03dc07d86a50d2e05240218029003e10cc19582a481ab086c10980d501ba09640ff81f501963e0a06ac21301aa009406e86a5066a03a408784ab053603ec07e80f712d60aac0b9827701fe01840d080eb09a2197caad82390eee1edc13e40e981aa03bc0748061018a5432074c0250216096406e86971a72032c78a40dd81ba04ec08780e900f21b4208fc3cd059103a606e8213002604ec087825900f2017c07880cb1fcd037610980dc815f)))) (q (q (ReplayFast.packedGroup 6 0x101400940098c96035a002c21b000704a4091829900063a8c09482a30532000c6ef81290546048c3478299000619cc01a800909f6075c6b580a5001619344458255000a035c41988350ef200f41cb87f51f0601ec00b80e500660fec027815a801718ec339820502ae004444f834506720d1c6938d631ae2054c1c382d0801304a41518123053200240678029001641ac048400b824604a415182990012033c3bc80350c76000c005809b03fa048c0948299068a012470f8e5900820aca024c16b02a63962005c1290532048c15180090052033c31d800302ae004402c8249066e0ce40b98eed0ce60e8c39b83870722022c0298c99193615c2004c63b02520a6400180090136088c0ab833700b209240b983a309f60d1c19c8ef3070e3d6a004c1290532000c27d800302520a6434780491eee00d431d80091c4a0d1c1578011106602641cb80dd03f1002601a81290546048c14c820d015a3e141a382af002220b40028009210a002a014c791019d002e02e800b1cb2010401481531eb21bdc04a82348007029c05480e1000604a414c868f02460a8c0ae80490bfe3dfc7bd8ddd1d4204b431d803502be088c10e8e1d1066023c1cb81f882bf17fc1a3874f1ef9057609482a3053202a4066403d824604a414c820d0372228433582bd230e1ec43c8838702c1000e23e86390152029c09482990546000c6f18129054602a409182990c7211f40018db7007a11ac070815f02ba1de43c88de5068e07f2001c12d097600dc001415f9bce3aac01a812d0976000e225902b00050576339844708fa0454a86829b017d03c614d80f08093012432680d682b7056c1a283471cbe1e4472e415b9d561e44316415980b203ba04bc64d271204040f34053948a025c38f871300a5054613d8258829f094412c400f84b2003c101414d83ea0962061c0c304b1030600780c080ef003c03b82588067003c0194007800e0962067c00f019d05260078184828f003c15040cb819609620a2c00f05b1050e00782188283137412c413f801e1cd2094c00f025104e61df8258826f122c12c413583460962098c00f060904be11082588257166412c4125939e0962090c7ed04b104760078aa482370b1412c4119801e540208bd49504b10456007938282234ea412c410f801e4dda086c00f26fd042e00793788213468412c4107989e0962081c00f24c5038e00780e28203003c93c40ff801e47a207ed15704b103ee80e825881f3003c80640f58d6e0962075c6d904b103a617c825881cb1b5412c40e18dc2096206fc6b904b1035e00786a88157143c12c40a98dca0962053c6d704b101d6288825880cf145412c40658dd20962031c6ef04b1016633a825880af0bbc12c40438de6096201dc00f238100c62af8be919de0664681402f873e07a2015c00f03d9009608b81ac8037003c82040178156029200ac39325b204fa007c259002e003c07f801711320054007802503fe006c0774025802e226400a8139001f005c44c8017002a03bc007801b81ea08b400b400f802e450c167802f0d3e046c00d87d50f62003c43a80250cd20a6c36740258b2600bc07080f900c200aa00dd1430026005c07e80631132005a007c00f2286005c16782d50b261182007c0f5001e022c0be81b72a19003e00b851b2286004c00d8611001e450c08d87d500a200c400b8015004900c6027864d0201009601282d4801f005c28d914310ea006c01785230bb2116c2c28043030200ec38a840b09ae00c434f8783095e12ac084800f0ed619a414b40438bb2005c88282ce8077005c28d820f00ea365a018c01b005e03d400b8be109ae05b402b85b9022a044407481d701ca0a640334025805e03d40eb824505320092007c00d001d009607a814b010a0ea40f9401ba286096408d8017006200943ea803b05aa0b3c2c98015031a029c7b78ca500860194106802f003619a406f80592029019627d94210109016627784948077046c01287d50e6603dc01780d701be03d400b851b0a3a089414d810f011605f44d793cf00b1009601880a7005e009406b80df0076072439680a901f60192054c015002d00c600d80a70236009400b805100620894031c0151f0d00c601d8017002a00c2028c7b50fa900c6053811b005e009400b84b700621f547c380fb0a3614745d482b109a601440878b311d563dfc5b080ed034646ba018c01b014e1ed407d81828037029c08d802f004a035c07a801704661a9412c869f09a603dc00a824f03ae03ac2c980a900c6006c3ea87af0642040ca1281df0061040e05380f504b2005c00a80eb0152134c0eb88c9044a084470f4063814e03d408d8025046602a43ea816700c502a626a93c2814f0ab4017c01702f200bc12c4059852e082a017c059002e0bdc07a84d303ae00fc0538059002e0bdc07a84d303ae00fc26a8119005e165c14186e706e21d2c36d84f901c20a6c94e87ad0151038607a80be805f016400b82f701ea134c0eb803f099e1354090813703aa00bc34580a98152038202cc01700b2146c08181410d2e1f9c087817a8207005c07fc51b03fe05ea07ac0f5002e08c416740f584b203bc012801705f203fc1cf875701fa33fc7c38cfd1b3203d4081817081ff06ac1d08751030e526c0a140fd802e147428d82e3035903ee08d8025002e3e1c0b4851d0a36) (q (ReplayFast.packedGroup 6 0x640f5853f0356119a016c005001a03bc02c802d012e0532016c0ef00b2022c079829b0299008e19b8009012607ac2c29035216a01e40ca8385271500860c5938b070e049a007c003066e001435a810f0016002400784b301260d2419e80c31c7e3abc0cf938a801f0cdc1a3834b06820ccc2a1855b0eb203fc29a8605271500160068003001e193408080050042008c01685c68047193408080ef00b2022c04b80af019604742e98022804316fc1a38ed0800b003c32681012712001400681150042083a019c067005500861ce823d01de2264696813b023a13d435980cb02fe3c5a007c00505ca00340058047001200fc0158067020e244c4588033041e061c01d802103d20b3c07781eb0af215342c5807300b2003c0c980f2806700240238129000600fc002802b00ce0a6438481eb1a7a1614019403f800a042c0948299001a000c0058009005607440fd80ef05ca00a40318909117a006c02c824b036a0204043808b02760b7407981cf053604440f8401b80623b24036801a805300a401540358c7a005200dcf4d1bfe3b2400ac09f002100160068003022a04a400580470012006c15181470c6a193401a820f002a001401580290b9a37fc29c80651d9233cc7ea8cf700221dec01ec90f097202742d040158056019c01d83a1073a03bc16780591e2a162c00a403b87420e7416781ef0a9a0794397811a806b1c2409482a3006200140f58d3d0b0a14fc16781ab04360332018c031068e00ac6df8ec909763b1a018c6790296195c0c580278682158a00ec00d0016009a00dc697003a006c02380030e120034004802b03d606b42c28075006200ce29f90b5001a000c019814b0966062c1a0855a80670cdc0058093068e01e476780511d9500c63268101000e00b61a38eca8037011c0018709001215340f580771a7a012c00d8096804f01540a8401d841e0034015801d020219340138029815601d40a180f10359009e1ce80ef259e3c5200ec0470056173434b80b70252002c004801d00ce009c01488b50e72129c25481e703e100a601580671216018c07480ee804f00ac0338027116a242c0ac8064804f00ac0338125098607ac223802182ea34f4167401d80561a5c05b81290016011c00480d9003a006c0e88021116a04940f581751a7a07a40d6857f043604e2010c02b0156242c09b80ee803b011c01585cd001a002c00e801f83ce0a6c9c480be803b00ac09481f1028612a439c88b51216005e10d8062801b045400581190c861a24345868d001a042c3ab821b003e04cc0f3400d82321a34344868f0c56190c00181150252002c02381330eae1e1400682e50552008400b81e700be3d4c704859f1dae3f7c04f8641068e004200bc0ef0206079c089400d822a046434786890c56190c3ab8785026603bc34280030252002c0238009028e10240309035001a005c02b81eb03b607740f287070e0a14ec2f985f501be23d404f8e38802f379c0b48f311cbe3dfc04f838b2056520a006c0e9210207aa001c0ef00560074094800b0012000c08c868f0d121d5c6878e0b1a1a0a047f78f550872027c792889310a640b40068ed908120aa473f8f9101d2520a006c035018e019c7f44003843604a40058009001a00a400187d51fda3e4479282a904923b62001c0090052003401680270062005c1678002806300241cf81ad00ea05fc78c4027801200a4006802d02523e2c1548299002e009c0c340178016011c4b58085002e02d405c892f00ea1382014c54d0012003401680290062083c1ce8047001607a408281ee806317a4005804700120cdc06a81e90a9a07943b0836703d648ac2e9806f027d00a62a6839f005100b6094852b0a62192415482490a2500a6005804703ca07bc39780c30291009e01681ab0575003608a8009004e17a42c58261001a32c4035400d82520aa411e823f00d60e7400680b2804f043c08a800b0012009c00cc593073e0e840c38243001a00649c383310d2a1b2c0598256804f04540948009004e0aa411e823f073a0e1c1d98201041d009e00580091f2214ac6598cb112d61f543a487591c7602c41ce8092803b04540058009021604340a2801d01de086c7c88cb319623aa43a487590eae3e2c12a82491ae23bcc01f80e3049a02f4013818e803b00ac0058009003a02ac7f48757001205647f1401d803a09742f4810d0216045400480ef043632c47548f8b00d60924779401d8016042c004875704363e4200bc763011200aa004c00b00120dac1ce874f0ea21d149738753002e00a4077801d022a38ea014c01700121c8c392871706d60e743a787510e8a0e849738753007600a401f819d011a04f40a28233018a1a24319402981de1c9401d92e7272200ac0bf83e9046e12ec789402183ce003a00bc0090e4a0dac1ce874f0ea21d4c6318017007603bc6818c630492016463f81150029005e6818be904aa03ba004c009002e002c3a2874f0e4204044908021012601fc01581ad018601d47f3401780121d3c005801725e21d143a8820f01de1bfc1c48131022a15cc01581ad00ea08da004ce650011005e00587510e9e1d4c07c8029002e14a429194cb006100a62f785e911be3414678856503322faa00bc64b01ae39943a7861f0ea61d14329800b0ea201ac077801d023e06ac0c5809307460344490896a8017) (ReplayFast.packedGroup 5 0x3ec47390952276002c0f7400d805617042548108801300240e7800503a2004c00581ef025603ba005c007005d0026034800503a2001c0f4801329d6071c07681cd026a03ba003c00120d600940158005002606b403a857d2482239c84a81d1035a004c09080fd038e0732002c04d00071de4000c0010c9e04040948061055200340018009000e00141078369206a07ac014800b001e14b473980eb1ce9003e0a780eb1fa9002ea178e58800b04a400080610246000c08780470e12008a000c00d0006043c08a8129000a1ad4016800b2712193406b868f0002195c0038539021600640084001800a002c10d864d005a003400080c11f02025c065854d00bd0006005864d01ae1a3c0948005271200b40068003022a042c44c800f00020d1c00840019d3236fc000809f1c1e04ec6ca8d3b01063a32008c89901de1ad431f80111baa00546d384f5042d005609d8d951a36091c6e540118446004404f8141027636540e5400f8252002c44c810b0c9a035c347802d001a000c7648f4d1bfe003c31f8014803319e41a080210ac5002e0168005001a0454094800b01de007c00d80190546045c07b87590faa1d24013801d041e0e7401880b5005601d411e8f14806314cc3048e3b01a5007600f801b02520064151800b001a001408b87d5004e011c05d801c804f03bc01680050d6a00340018115004e067c107823d019219e2013c00d00161fcc04287d504363e3200cc01b003e00b400286b5001a000c005801904363e342998ea50faa1d241a3807102a90066016800d0006043c02380190cf202ec0f180270cad006600d80ef001a0454107801901a6016c1ce92d88033011c3b1801b003e000c006802d006e0064094800b0efe02d401585e100ea086c6548f791d4a3784021803d0021006e00f8019005a0034001812905ca0a640858031006600d405a802b00ea006a018c10b005a00340188002806b042c094829901de000c006802d006e00640028115001600d410740378c7e18f47634035806a3b1c6fd80151e9100d601c8dbf1d32027c01b8035207a031a01cd2e706c220b4819803500723d446ea875904460e749c88e170276072a01ac68704c60284133809f1b4e36546e540338bce195c1d680350cc9007e0168005001a002469e801e80370064016800d000604a40048f810532042c00d401f8d6a00ac0f5854d00be007c01493a2803300b4002800d0006043c08a81290016011c004802b0066076c0ee80ef01d2010c484890b1226425449388ed003234f42a681eb03ca1c1c382870901ea037c097820f0c260e7444881ef227607e200cc0ef006606b416793150b26))) (q (ReplayFast.packedGroup 2 0x44ec0c48ce3126e4eec2b040018056002400281ad001a07c4005829b0bd601d42e08013000207ec00381e90f42063400781ef01b61cbc906857503d601f427e400f800e07a40c681d10056002400281ad001a07c4005829b0bd601d400980fd127a23b439b84fd262a07aa005c02b0012001400981ad0b82) (q (ReplayFast.packedGroup 1 0x46140f586b5262a23ac4878016800300ac2f287a1000e00243b281e9000a004c0d685c100ea00340f8800b053600040e780e701460e7c0f780450e5e) (ReplayFast.packedGroup 0 0x5005600040f28013035a01d4001804706b6)))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok35784 : (runProg 6 (evenMask 217) (s35784,get4 s35784 0) p35784).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H4_R1_H1_R1_H1_R1_H3_R1.H1 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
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
  have Z151 := (m.upC 3 0 [2, 19, 35] (by decide))
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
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
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z192 := (m.lowC 3 1 [2, 7, 11, 19, 35] (by decide))
  have Z193 := (m.lowC 3 1 [1, 7, 11, 19, 35] (by decide))
  have Z194 := (m.sepC 4 (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z199 := (m.upC 4 0 [5, 0, 12] (by decide))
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
  have Z255 := (m.upC 5 0 [4, 13, 21] (by decide))
  have Z256 := (m.upC 5 0 [4, 13, 37] (by decide))
  have Z257 := (m.upC 5 0 [4, 21, 37] (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z264 := (m.upC 5 0 [1, 13, 21] (by decide))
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
  have Z310 := (m.upC 6 0 [7, 22, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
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
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z362 := (m.upC 7 0 [6, 15, 39] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z366 := (m.upC 7 0 [5, 3, 39] (by decide))
  have Z367 := (m.upC 7 0 [5, 15, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z369 := (m.upC 7 0 [5, 23, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z385 := (m.upC 7 1 [6, 3, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z400 := (m.lowC 7 1 [6, 5, 3, 15, 23] (by decide))
  have Z401 := (m.lowC 7 1 [6, 5, 3, 15, 39] (by decide))
  have Z402 := (m.lowC 7 1 [6, 5, 3, 23, 39] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z406 := (m.sepC 8 (by decide))
  have Z414 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z437 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z440 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z446 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z449 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z455 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z471 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z472 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z475 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z478 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z480 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z485 := (m.lowC 9 0 [11, 13, 1, 25, 41] (by decide))
  have Z489 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z495 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z505 := (m.upC 9 1 [1, 25, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z509 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z511 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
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
  have Z589 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z599 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z607 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z611 := (m.upC 11 1 [3, 27, 43] (by decide))
  have Z613 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z622 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z628 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z634 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z657 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z659 := (m.upC 12 1 [14, 4, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z663 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z664 := (m.upC 12 1 [4, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z674 := (m.upC 13 0 [12, 15, 29] (by decide))
  have Z676 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z679 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z682 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z683 := (m.upC 13 0 [15, 9, 29] (by decide))
  have Z685 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z688 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z696 := (m.lowC 13 0 [12, 9, 5, 29, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z732 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z750 := (m.lowC 14 0 [12, 10, 6, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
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
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z905 := (m.lowC 17 0 [16, 19, 21, 25, 49] (by decide))
  have Z906 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z908 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z926 := (m.upC 17 1 [21, 25, 1] (by decide))
  have Z927 := (m.upC 17 1 [21, 25, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z944 := (m.upC 18 0 [19, 26, 2] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z958 := (m.lowC 18 0 [19, 16, 22, 26, 50] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z984 := (m.lowC 18 1 [19, 16, 22, 26, 50] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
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
  have Z1011 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z1014 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1063 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1076 := (m.upC 20 1 [21, 28, 4] (by decide))
  have Z1077 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1078 := (m.upC 20 1 [21, 4, 52] (by decide))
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
  have Z1121 := (m.lowC 21 0 [23, 17, 29, 5, 53] (by decide))
  have Z1123 := (m.upC 21 1 [20, 23, 29] (by decide))
  have Z1124 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1125 := (m.upC 21 1 [20, 23, 53] (by decide))
  have Z1126 := (m.upC 21 1 [20, 17, 29] (by decide))
  have Z1127 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1128 := (m.upC 21 1 [20, 17, 53] (by decide))
  have Z1130 := (m.upC 21 1 [20, 29, 53] (by decide))
  have Z1131 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1132 := (m.upC 21 1 [23, 17, 29] (by decide))
  have Z1133 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1136 := (m.upC 21 1 [23, 29, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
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
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1170 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1174 := (m.lowC 22 0 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1204 := (m.upC 23 0 [22, 21, 7] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1207 := (m.upC 23 0 [22, 19, 7] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1213 := (m.upC 23 0 [21, 19, 7] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1222 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1223 := (m.lowC 23 0 [22, 21, 19, 31, 55] (by decide))
  have Z1224 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1226 := (m.lowC 23 0 [22, 19, 31, 7, 55] (by decide))
  have Z1227 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1248 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1257 := (m.upC 24 0 [25, 26, 8] (by decide))
  have Z1275 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1283 := (m.upC 24 1 [25, 26, 8] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1290 := (m.upC 24 1 [25, 8, 56] (by decide))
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
  have Z1334 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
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
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1358 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1371 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1377 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1381 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1382 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1383 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1384 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1385 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1392 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1397 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1443 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1449 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1455 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1460 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1474 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1475 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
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
  have Z1503 := (m.upC 28 1 [30, 24, 20] (by decide))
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
  have Z1568 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1569 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1571 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1583 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1584 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1585 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1586 := (m.upC 30 0 [28, 22, 14] (by decide))
  have Z1587 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1588 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1589 := (m.upC 30 0 [26, 22, 14] (by decide))
  have Z1590 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1591 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1592 := (m.upC 30 0 [22, 14, 62] (by decide))
  have Z1593 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1594 := (m.lowC 30 0 [31, 28, 26, 22, 62] (by decide))
  have Z1610 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1611 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1614 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1617 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1619 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1621 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1622 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1623 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1624 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1714 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1720 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1723 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1731 := (m.sepC 33 (by decide))
  have Z1742 := (m.upC 33 0 [35, 37, 41] (by decide))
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
  have Z1815 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1818 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1819 := (m.upC 34 1 [35, 42, 2] (by decide))
  have Z1827 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 34 1 [38, 42, 2] (by decide))
  have Z1833 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1837 := (m.sepC 35 (by decide))
  have Z1847 := (m.upC 35 0 [34, 51, 3] (by decide))
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1861 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1873 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1878 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1883 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1884 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1885 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1886 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1887 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1888 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1889 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1890 := (m.sepC 36 (by decide))
  have Z1892 := (m.upC 36 0 [37, 38, 44] (by decide))
  have Z1918 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1924 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1925 := (m.upC 36 1 [37, 44, 4] (by decide))
  have Z1930 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1931 := (m.upC 36 1 [38, 44, 4] (by decide))
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1961 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1975 := (m.upC 37 1 [36, 33, 53] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1986 := (m.upC 37 1 [33, 45, 53] (by decide))
  have Z1988 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1989 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1991 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1996 := (m.sepC 38 (by decide))
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2012 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2022 := (m.lowC 38 0 [36, 34, 46, 54, 6] (by decide))
  have Z2034 := (m.upC 38 1 [36, 34, 54] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2051 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2053 := (m.upC 39 0 [38, 37, 7] (by decide))
  have Z2054 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2057 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2060 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2063 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2064 := (m.upC 39 0 [37, 47, 7] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2066 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2067 := (m.upC 39 0 [35, 47, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2069 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2072 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2129 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2139 := (m.upC 40 1 [42, 44, 32] (by decide))
  have Z2140 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2141 := (m.upC 40 1 [42, 44, 8] (by decide))
  have Z2155 := (m.sepC 41 (by decide))
  have Z2175 := (m.upC 41 0 [33, 57, 9] (by decide))
  have Z2177 := (m.lowC 41 0 [40, 43, 45, 33, 9] (by decide))
  have Z2178 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 0 [43, 10] (by decide))
  have Z2216 := (m.upC 42 0 [40, 34] (by decide))
  have Z2217 := (m.upC 42 0 [40, 58] (by decide))
  have Z2222 := (m.upC 42 0 [34, 58] (by decide))
  have Z2223 := (m.upC 42 0 [34, 10] (by decide))
  have Z2224 := (m.upC 42 0 [58, 10] (by decide))
  have Z2225 := (m.lowC 42 0 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2226 := (m.upC 42 1 [43, 40] (by decide))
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
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2322 := (m.upC 44 1 [40, 36] (by decide))
  have Z2323 := (m.upC 44 1 [40, 60] (by decide))
  have Z2324 := (m.upC 44 1 [40, 12] (by decide))
  have Z2325 := (m.upC 44 1 [36, 60] (by decide))
  have Z2326 := (m.upC 44 1 [36, 12] (by decide))
  have Z2327 := (m.upC 44 1 [60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [45, 46, 40, 36, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2451 := (m.upC 47 0 [45, 63, 15] (by decide))
  have Z2453 := (m.upC 47 0 [43, 39, 15] (by decide))
  have Z2455 := (m.upC 47 0 [39, 63, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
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
  have Z2653 := (m.lowC 51 0 [50, 55, 59, 35, 19] (by decide))
  have Z2654 := (m.lowC 51 0 [49, 55, 59, 35, 19] (by decide))
  have Z2662 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2668 := (m.upC 51 1 [49, 59, 35] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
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
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2789 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2792 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2809 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2862 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2893 := (m.sepC 56 (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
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
  have Z2983 := (m.upC 57 1 [59, 61, 49] (by decide))
  have Z2984 := (m.upC 57 1 [59, 61, 41] (by decide))
  have Z2985 := (m.upC 57 1 [59, 61, 25] (by decide))
  have Z2986 := (m.upC 57 1 [59, 49, 41] (by decide))
  have Z2987 := (m.upC 57 1 [59, 49, 25] (by decide))
  have Z2988 := (m.upC 57 1 [59, 41, 25] (by decide))
  have Z2989 := (m.upC 57 1 [61, 49, 41] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3011 := (m.upC 58 0 [56, 62, 42] (by decide))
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
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3082 := (m.upC 59 1 [58, 57, 27] (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3115 := (m.upC 60 0 [61, 44, 28] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3165 := (m.upC 61 0 [60, 57, 29] (by decide))
  have Z3171 := (m.upC 61 0 [63, 57, 29] (by decide))
  have Z3177 := (m.upC 61 0 [57, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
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
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3267 := (m.upC 63 0 [62, 61, 47] (by decide))
  have Z3272 := (m.upC 63 0 [62, 55, 47] (by decide))
  have Z3278 := (m.upC 63 0 [61, 55, 47] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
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
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3493 := (m.bitC 17 3 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3528 := (m.bitC 21 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3533 := (m.bitC 21 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3539 := (m.bitC 22 2 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3542 := (m.bitC 22 4 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3601 := (m.bitC 29 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3637 := (m.bitC 33 3 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3794 := (m.bitC 51 1 (by decide))
  have Z3795 := (m.bitC 51 2 (by decide))
  have Z3799 := (m.bitC 51 4 (by decide))
  have Z3800 := (m.bitC 51 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3976 := (m.poolC true [7, 11] [32] 0 1 (by decide))
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z3984 := (m.poolC true [7, 14] [32] 0 1 (by decide))
  have Z3986 := (m.poolC true [7, 19] [16] 1 0 (by decide))
  have Z4008 := (m.poolC true [7, 28] [32] 0 1 (by decide))
  have Z4010 := (m.poolC true [7, 31] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4032 := (m.poolC true [7, 47] [32] 0 1 (by decide))
  have Z4050 := (m.poolC true [11, 13] [16] 1 0 (by decide))
  have Z4068 := (m.poolC true [11, 22] [32] 0 1 (by decide))
  have Z4076 := (m.poolC true [11, 26] [32] 0 1 (by decide))
  have Z4082 := (m.poolC true [11, 31] [16] 1 0 (by decide))
  have Z4084 := (m.poolC true [11, 31] [32] 0 1 (by decide))
  have Z4122 := (m.poolC true [13, 14] [16] 1 0 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4148 := (m.poolC true [13, 28] [32] 0 1 (by decide))
  have Z4149 := (m.poolC true [13, 31] [16] 0 0 (by decide))
  have Z4150 := (m.poolC true [13, 31] [16] 1 0 (by decide))
  have Z4151 := (m.poolC true [13, 31] [32] 0 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4166 := (m.poolC true [13, 41] [16] 1 0 (by decide))
  have Z4168 := (m.poolC true [13, 41] [32] 0 1 (by decide))
  have Z4170 := (m.poolC true [13, 47] [16] 1 0 (by decide))
  have Z4172 := (m.poolC true [13, 47] [32] 0 1 (by decide))
  have Z4174 := (m.poolC true [13, 55] [16] 1 0 (by decide))
  have Z4176 := (m.poolC true [13, 55] [32] 0 1 (by decide))
  have Z4184 := (m.poolC true [13, 61] [32] 0 1 (by decide))
  have Z4214 := (m.poolC true [14, 31] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4236 := (m.poolC true [14, 47] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4274 := (m.poolC true [19, 31] [16] 1 0 (by decide))
  have Z4276 := (m.poolC true [19, 31] [32] 0 1 (by decide))
  have Z4294 := (m.poolC true [19, 47] [16] 1 0 (by decide))
  have Z4300 := (m.poolC true [19, 55] [32] 0 1 (by decide))
  have Z4330 := (m.poolC true [21, 31] [16] 1 0 (by decide))
  have Z4332 := (m.poolC true [21, 31] [32] 0 1 (by decide))
  have Z4376 := (m.poolC true [22, 26] [32] 0 1 (by decide))
  have Z4382 := (m.poolC true [22, 31] [16] 1 0 (by decide))
  have Z4384 := (m.poolC true [22, 31] [32] 0 1 (by decide))
  have Z4408 := (m.poolC true [22, 55] [32] 0 1 (by decide))
  have Z4430 := (m.poolC true [25, 31] [16] 1 0 (by decide))
  have Z4432 := (m.poolC true [25, 31] [32] 0 1 (by decide))
  have Z4474 := (m.poolC true [26, 31] [16] 1 0 (by decide))
  have Z4476 := (m.poolC true [26, 31] [32] 0 1 (by decide))
  have Z4514 := (m.poolC true [28, 31] [16] 1 0 (by decide))
  have Z4516 := (m.poolC true [28, 31] [32] 0 1 (by decide))
  have Z4554 := (m.poolC true [31, 35] [16] 1 0 (by decide))
  have Z4556 := (m.poolC true [31, 35] [32] 0 1 (by decide))
  have Z4560 := (m.poolC true [31, 37] [32] 0 1 (by decide))
  have Z4562 := (m.poolC true [31, 38] [16] 1 0 (by decide))
  have Z4564 := (m.poolC true [31, 38] [32] 0 1 (by decide))
  have Z4566 := (m.poolC true [31, 41] [16] 1 0 (by decide))
  have Z4568 := (m.poolC true [31, 41] [32] 0 1 (by decide))
  have Z4569 := (m.poolC true [31, 47] [16] 0 0 (by decide))
  have Z4570 := (m.poolC true [31, 47] [16] 1 0 (by decide))
  have Z4571 := (m.poolC true [31, 47] [32] 0 0 (by decide))
  have Z4572 := (m.poolC true [31, 47] [32] 0 1 (by decide))
  have Z4574 := (m.poolC true [31, 55] [16] 1 0 (by decide))
  have Z4576 := (m.poolC true [31, 55] [32] 0 1 (by decide))
  have Z4582 := (m.poolC true [31, 61] [16] 1 0 (by decide))
  have Z4584 := (m.poolC true [31, 61] [32] 0 1 (by decide))
  have Z4586 := (m.poolC true [31, 62] [16] 1 0 (by decide))
  have Z4588 := (m.poolC true [31, 62] [32] 0 1 (by decide))
  have Z4600 := (m.poolC true [35, 41] [32] 0 1 (by decide))
  have Z4616 := (m.poolC true [35, 61] [32] 0 1 (by decide))
  have Z4630 := (m.poolC true [37, 47] [16] 1 0 (by decide))
  have Z4674 := (m.poolC true [41, 47] [16] 1 0 (by decide))
  have Z4676 := (m.poolC true [41, 47] [32] 0 1 (by decide))
  have Z4694 := (m.poolC true [47, 55] [16] 1 0 (by decide))
  have Z4704 := (m.poolC true [47, 61] [32] 0 1 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4753 := (m.poolC true [7, 13, 21] [] 0 0 (by decide))
  have Z4756 := (m.poolC true [7, 13, 26] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 37] [] 0 0 (by decide))
  have Z4764 := (m.poolC true [7, 13, 55] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4794 := (m.poolC true [7, 19, 47] [] 0 0 (by decide))
  have Z4795 := (m.poolC true [7, 19, 55] [] 0 0 (by decide))
  have Z4803 := (m.poolC true [7, 21, 31] [] 0 0 (by decide))
  have Z4806 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4828 := (m.poolC true [7, 25, 31] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4849 := (m.poolC true [7, 28, 31] [] 0 0 (by decide))
  have Z4859 := (m.poolC true [7, 31, 35] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4862 := (m.poolC true [7, 31, 41] [] 0 0 (by decide))
  have Z4863 := (m.poolC true [7, 31, 47] [] 0 0 (by decide))
  have Z4864 := (m.poolC true [7, 31, 55] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4867 := (m.poolC true [7, 31, 62] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 35, 37] [] 0 0 (by decide))
  have Z4872 := (m.poolC true [7, 35, 55] [] 0 0 (by decide))
  have Z4879 := (m.poolC true [7, 37, 55] [] 0 0 (by decide))
  have Z4906 := (m.poolC true [11, 13, 21] [] 0 0 (by decide))
  have Z4907 := (m.poolC true [11, 13, 22] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4912 := (m.poolC true [11, 13, 35] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4914 := (m.poolC true [11, 13, 38] [] 0 0 (by decide))
  have Z4916 := (m.poolC true [11, 13, 47] [] 0 0 (by decide))
  have Z4917 := (m.poolC true [11, 13, 55] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4942 := (m.poolC true [11, 19, 31] [] 0 0 (by decide))
  have Z4943 := (m.poolC true [11, 19, 35] [] 0 0 (by decide))
  have Z4947 := (m.poolC true [11, 19, 47] [] 0 0 (by decide))
  have Z4956 := (m.poolC true [11, 21, 31] [] 0 0 (by decide))
  have Z4969 := (m.poolC true [11, 22, 31] [] 0 0 (by decide))
  have Z4975 := (m.poolC true [11, 22, 55] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z5002 := (m.poolC true [11, 28, 31] [] 0 0 (by decide))
  have Z5012 := (m.poolC true [11, 31, 35] [] 0 0 (by decide))
  have Z5013 := (m.poolC true [11, 31, 37] [] 0 0 (by decide))
  have Z5014 := (m.poolC true [11, 31, 38] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5016 := (m.poolC true [11, 31, 47] [] 0 0 (by decide))
  have Z5017 := (m.poolC true [11, 31, 55] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5020 := (m.poolC true [11, 31, 62] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5074 := (m.poolC true [13, 19, 22] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5076 := (m.poolC true [13, 19, 26] [] 0 0 (by decide))
  have Z5077 := (m.poolC true [13, 19, 28] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5079 := (m.poolC true [13, 19, 35] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5081 := (m.poolC true [13, 19, 38] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5083 := (m.poolC true [13, 19, 47] [] 0 0 (by decide))
  have Z5084 := (m.poolC true [13, 19, 55] [] 0 0 (by decide))
  have Z5086 := (m.poolC true [13, 19, 61] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5088 := (m.poolC true [13, 21, 22] [] 0 0 (by decide))
  have Z5089 := (m.poolC true [13, 21, 25] [] 0 0 (by decide))
  have Z5092 := (m.poolC true [13, 21, 31] [] 0 0 (by decide))
  have Z5093 := (m.poolC true [13, 21, 35] [] 0 0 (by decide))
  have Z5094 := (m.poolC true [13, 21, 37] [] 0 0 (by decide))
  have Z5095 := (m.poolC true [13, 21, 38] [] 0 0 (by decide))
  have Z5096 := (m.poolC true [13, 21, 41] [] 0 0 (by decide))
  have Z5098 := (m.poolC true [13, 21, 55] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5111 := (m.poolC true [13, 22, 55] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5117 := (m.poolC true [13, 25, 31] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5136 := (m.poolC true [13, 26, 61] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5148 := (m.poolC true [13, 31, 35] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5150 := (m.poolC true [13, 31, 38] [] 0 0 (by decide))
  have Z5151 := (m.poolC true [13, 31, 41] [] 0 0 (by decide))
  have Z5152 := (m.poolC true [13, 31, 47] [] 0 0 (by decide))
  have Z5153 := (m.poolC true [13, 31, 55] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5157 := (m.poolC true [13, 35, 37] [] 0 0 (by decide))
  have Z5159 := (m.poolC true [13, 35, 41] [] 0 0 (by decide))
  have Z5161 := (m.poolC true [13, 35, 55] [] 0 0 (by decide))
  have Z5165 := (m.poolC true [13, 37, 38] [] 0 0 (by decide))
  have Z5166 := (m.poolC true [13, 37, 41] [] 0 0 (by decide))
  have Z5168 := (m.poolC true [13, 37, 55] [] 0 0 (by decide))
  have Z5174 := (m.poolC true [13, 38, 55] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5178 := (m.poolC true [13, 41, 47] [] 0 0 (by decide))
  have Z5188 := (m.poolC true [13, 55, 61] [] 0 0 (by decide))
  have Z5189 := (m.poolC true [13, 55, 62] [] 0 0 (by decide))
  have Z5192 := (m.poolC true [13, 61, 62] [] 0 0 (by decide))
  have Z5194 := (m.poolC true [14, 19, 22] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5203 := (m.poolC true [14, 19, 47] [] 0 0 (by decide))
  have Z5212 := (m.poolC true [14, 21, 31] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5248 := (m.poolC true [14, 26, 31] [] 0 0 (by decide))
  have Z5258 := (m.poolC true [14, 28, 31] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5269 := (m.poolC true [14, 31, 37] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5271 := (m.poolC true [14, 31, 41] [] 0 0 (by decide))
  have Z5272 := (m.poolC true [14, 31, 47] [] 0 0 (by decide))
  have Z5273 := (m.poolC true [14, 31, 55] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5317 := (m.poolC true [19, 21, 31] [] 0 0 (by decide))
  have Z5321 := (m.poolC true [19, 21, 41] [] 0 0 (by decide))
  have Z5327 := (m.poolC true [19, 22, 25] [] 0 0 (by decide))
  have Z5328 := (m.poolC true [19, 22, 26] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5333 := (m.poolC true [19, 22, 38] [] 0 0 (by decide))
  have Z5336 := (m.poolC true [19, 22, 55] [] 0 0 (by decide))
  have Z5339 := (m.poolC true [19, 22, 62] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5343 := (m.poolC true [19, 25, 35] [] 0 0 (by decide))
  have Z5346 := (m.poolC true [19, 25, 41] [] 0 0 (by decide))
  have Z5353 := (m.poolC true [19, 26, 31] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5373 := (m.poolC true [19, 31, 35] [] 0 0 (by decide))
  have Z5374 := (m.poolC true [19, 31, 37] [] 0 0 (by decide))
  have Z5375 := (m.poolC true [19, 31, 38] [] 0 0 (by decide))
  have Z5376 := (m.poolC true [19, 31, 41] [] 0 0 (by decide))
  have Z5377 := (m.poolC true [19, 31, 47] [] 0 0 (by decide))
  have Z5378 := (m.poolC true [19, 31, 55] [] 0 0 (by decide))
  have Z5380 := (m.poolC true [19, 31, 61] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5418 := (m.poolC true [21, 22, 25] [] 0 0 (by decide))
  have Z5421 := (m.poolC true [21, 22, 31] [] 0 0 (by decide))
  have Z5433 := (m.poolC true [21, 25, 31] [] 0 0 (by decide))
  have Z5443 := (m.poolC true [21, 26, 28] [] 0 0 (by decide))
  have Z5444 := (m.poolC true [21, 26, 31] [] 0 0 (by decide))
  have Z5454 := (m.poolC true [21, 28, 31] [] 0 0 (by decide))
  have Z5464 := (m.poolC true [21, 31, 35] [] 0 0 (by decide))
  have Z5465 := (m.poolC true [21, 31, 37] [] 0 0 (by decide))
  have Z5466 := (m.poolC true [21, 31, 38] [] 0 0 (by decide))
  have Z5467 := (m.poolC true [21, 31, 41] [] 0 0 (by decide))
  have Z5468 := (m.poolC true [21, 31, 47] [] 0 0 (by decide))
  have Z5469 := (m.poolC true [21, 31, 55] [] 0 0 (by decide))
  have Z5471 := (m.poolC true [21, 31, 61] [] 0 0 (by decide))
  have Z5472 := (m.poolC true [21, 31, 62] [] 0 0 (by decide))
  have Z5484 := (m.poolC true [21, 37, 55] [] 0 0 (by decide))
  have Z5490 := (m.poolC true [21, 38, 55] [] 0 0 (by decide))
  have Z5511 := (m.poolC true [22, 25, 31] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5542 := (m.poolC true [22, 31, 35] [] 0 0 (by decide))
  have Z5543 := (m.poolC true [22, 31, 37] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5545 := (m.poolC true [22, 31, 41] [] 0 0 (by decide))
  have Z5546 := (m.poolC true [22, 31, 47] [] 0 0 (by decide))
  have Z5547 := (m.poolC true [22, 31, 55] [] 0 0 (by decide))
  have Z5549 := (m.poolC true [22, 31, 61] [] 0 0 (by decide))
  have Z5550 := (m.poolC true [22, 31, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5572 := (m.poolC true [22, 41, 47] [] 0 0 (by decide))
  have Z5573 := (m.poolC true [22, 41, 55] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5588 := (m.poolC true [25, 26, 31] [] 0 0 (by decide))
  have Z5598 := (m.poolC true [25, 28, 31] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5612 := (m.poolC true [25, 31, 47] [] 0 0 (by decide))
  have Z5613 := (m.poolC true [25, 31, 55] [] 0 0 (by decide))
  have Z5615 := (m.poolC true [25, 31, 61] [] 0 0 (by decide))
  have Z5616 := (m.poolC true [25, 31, 62] [] 0 0 (by decide))
  have Z5626 := (m.poolC true [25, 37, 41] [] 0 0 (by decide))
  have Z5653 := (m.poolC true [26, 28, 31] [] 0 0 (by decide))
  have Z5663 := (m.poolC true [26, 31, 35] [] 0 0 (by decide))
  have Z5664 := (m.poolC true [26, 31, 37] [] 0 0 (by decide))
  have Z5665 := (m.poolC true [26, 31, 38] [] 0 0 (by decide))
  have Z5666 := (m.poolC true [26, 31, 41] [] 0 0 (by decide))
  have Z5667 := (m.poolC true [26, 31, 47] [] 0 0 (by decide))
  have Z5668 := (m.poolC true [26, 31, 55] [] 0 0 (by decide))
  have Z5670 := (m.poolC true [26, 31, 61] [] 0 0 (by decide))
  have Z5671 := (m.poolC true [26, 31, 62] [] 0 0 (by decide))
  have Z5708 := (m.poolC true [28, 31, 35] [] 0 0 (by decide))
  have Z5709 := (m.poolC true [28, 31, 37] [] 0 0 (by decide))
  have Z5710 := (m.poolC true [28, 31, 38] [] 0 0 (by decide))
  have Z5711 := (m.poolC true [28, 31, 41] [] 0 0 (by decide))
  have Z5712 := (m.poolC true [28, 31, 47] [] 0 0 (by decide))
  have Z5713 := (m.poolC true [28, 31, 55] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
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
  have Z5773 := (m.poolC true [31, 38, 62] [] 0 0 (by decide))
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
  have Z5791 := (m.poolC true [35, 37, 47] [] 0 0 (by decide))
  have Z5792 := (m.poolC true [35, 37, 55] [] 0 0 (by decide))
  have Z5797 := (m.poolC true [35, 38, 47] [] 0 0 (by decide))
  have Z5798 := (m.poolC true [35, 38, 55] [] 0 0 (by decide))
  have Z5818 := (m.poolC true [37, 38, 47] [] 0 0 (by decide))
  have Z5819 := (m.poolC true [37, 38, 55] [] 0 0 (by decide))
  have Z5839 := (m.poolC true [38, 41, 55] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5843 := (m.poolC true [38, 47, 55] [] 0 0 (by decide))
  have Z5859 := (m.poolC true [41, 55, 62] [] 0 0 (by decide))
  have Z5954 := (m.poolC false [3, 5] [40] 1 0 (by decide))
  have Z5958 := (m.poolC false [3, 6] [40] 1 0 (by decide))
  have Z5962 := (m.poolC false [3, 9] [40] 1 0 (by decide))
  have Z5970 := (m.poolC false [3, 17] [40] 1 0 (by decide))
  have Z5972 := (m.poolC false [3, 17] [46] 0 1 (by decide))
  have Z5974 := (m.poolC false [3, 18] [40] 1 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5984 := (m.poolC false [3, 23] [46] 0 1 (by decide))
  have Z5986 := (m.poolC false [3, 24] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6002 := (m.poolC false [3, 33] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6008 := (m.poolC false [3, 39] [46] 0 1 (by decide))
  have Z6010 := (m.poolC false [3, 51] [40] 1 0 (by decide))
  have Z6012 := (m.poolC false [3, 51] [46] 0 1 (by decide))
  have Z6018 := (m.poolC false [3, 54] [40] 1 0 (by decide))
  have Z6022 := (m.poolC false [3, 57] [40] 1 0 (by decide))
  have Z6026 := (m.poolC false [3, 63] [40] 1 0 (by decide))
  have Z6028 := (m.poolC false [3, 63] [46] 0 1 (by decide))
  have Z6034 := (m.poolC false [5, 9] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6044 := (m.poolC false [5, 17] [46] 0 1 (by decide))
  have Z6046 := (m.poolC false [5, 18] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6052 := (m.poolC false [5, 20] [46] 0 1 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6056 := (m.poolC false [5, 23] [46] 0 1 (by decide))
  have Z6058 := (m.poolC false [5, 24] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6068 := (m.poolC false [5, 29] [46] 0 1 (by decide))
  have Z6074 := (m.poolC false [5, 33] [40] 1 0 (by decide))
  have Z6078 := (m.poolC false [5, 39] [40] 1 0 (by decide))
  have Z6082 := (m.poolC false [5, 51] [40] 1 0 (by decide))
  have Z6090 := (m.poolC false [5, 54] [40] 1 0 (by decide))
  have Z6094 := (m.poolC false [5, 57] [40] 1 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6110 := (m.poolC false [6, 17] [40] 1 0 (by decide))
  have Z6114 := (m.poolC false [6, 18] [40] 1 0 (by decide))
  have Z6118 := (m.poolC false [6, 20] [40] 1 0 (by decide))
  have Z6126 := (m.poolC false [6, 24] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6136 := (m.poolC false [6, 29] [46] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 30] [40] 1 0 (by decide))
  have Z6142 := (m.poolC false [6, 33] [40] 1 0 (by decide))
  have Z6158 := (m.poolC false [6, 54] [40] 1 0 (by decide))
  have Z6162 := (m.poolC false [6, 57] [40] 1 0 (by decide))
  have Z6166 := (m.poolC false [6, 63] [40] 1 0 (by decide))
  have Z6174 := (m.poolC false [9, 17] [40] 1 0 (by decide))
  have Z6178 := (m.poolC false [9, 18] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6186 := (m.poolC false [9, 23] [40] 1 0 (by decide))
  have Z6190 := (m.poolC false [9, 24] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6202 := (m.poolC false [9, 30] [40] 1 0 (by decide))
  have Z6210 := (m.poolC false [9, 39] [40] 1 0 (by decide))
  have Z6214 := (m.poolC false [9, 51] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6226 := (m.poolC false [9, 57] [40] 1 0 (by decide))
  have Z6230 := (m.poolC false [9, 63] [40] 1 0 (by decide))
  have Z6232 := (m.poolC false [9, 63] [46] 0 1 (by decide))
  have Z6294 := (m.poolC false [17, 18] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6300 := (m.poolC false [17, 20] [46] 0 1 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6304 := (m.poolC false [17, 23] [46] 0 1 (by decide))
  have Z6306 := (m.poolC false [17, 24] [40] 1 0 (by decide))
  have Z6308 := (m.poolC false [17, 24] [46] 0 1 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6316 := (m.poolC false [17, 29] [46] 0 1 (by decide))
  have Z6318 := (m.poolC false [17, 30] [40] 1 0 (by decide))
  have Z6322 := (m.poolC false [17, 33] [40] 1 0 (by decide))
  have Z6326 := (m.poolC false [17, 39] [40] 1 0 (by decide))
  have Z6330 := (m.poolC false [17, 51] [40] 1 0 (by decide))
  have Z6332 := (m.poolC false [17, 51] [46] 0 1 (by decide))
  have Z6338 := (m.poolC false [17, 54] [40] 1 0 (by decide))
  have Z6342 := (m.poolC false [17, 57] [40] 1 0 (by decide))
  have Z6344 := (m.poolC false [17, 57] [46] 0 1 (by decide))
  have Z6345 := (m.poolC false [17, 63] [40] 0 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6347 := (m.poolC false [17, 63] [46] 0 0 (by decide))
  have Z6348 := (m.poolC false [17, 63] [46] 0 1 (by decide))
  have Z6350 := (m.poolC false [18, 20] [40] 1 0 (by decide))
  have Z6354 := (m.poolC false [18, 23] [40] 1 0 (by decide))
  have Z6358 := (m.poolC false [18, 24] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6368 := (m.poolC false [18, 29] [46] 0 1 (by decide))
  have Z6370 := (m.poolC false [18, 30] [40] 1 0 (by decide))
  have Z6374 := (m.poolC false [18, 33] [40] 1 0 (by decide))
  have Z6378 := (m.poolC false [18, 39] [40] 1 0 (by decide))
  have Z6382 := (m.poolC false [18, 51] [40] 1 0 (by decide))
  have Z6390 := (m.poolC false [18, 54] [40] 1 0 (by decide))
  have Z6394 := (m.poolC false [18, 57] [40] 1 0 (by decide))
  have Z6398 := (m.poolC false [18, 63] [40] 1 0 (by decide))
  have Z6400 := (m.poolC false [18, 63] [46] 0 1 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6404 := (m.poolC false [20, 23] [46] 0 1 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6416 := (m.poolC false [20, 29] [46] 0 1 (by decide))
  have Z6418 := (m.poolC false [20, 30] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6426 := (m.poolC false [20, 39] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6438 := (m.poolC false [20, 54] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6450 := (m.poolC false [23, 24] [40] 1 0 (by decide))
  have Z6452 := (m.poolC false [23, 24] [46] 0 1 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6460 := (m.poolC false [23, 29] [46] 0 1 (by decide))
  have Z6464 := (m.poolC false [23, 30] [46] 0 1 (by decide))
  have Z6466 := (m.poolC false [23, 33] [40] 1 0 (by decide))
  have Z6470 := (m.poolC false [23, 39] [40] 1 0 (by decide))
  have Z6472 := (m.poolC false [23, 39] [46] 0 1 (by decide))
  have Z6473 := (m.poolC false [23, 51] [40] 0 0 (by decide))
  have Z6474 := (m.poolC false [23, 51] [40] 1 0 (by decide))
  have Z6476 := (m.poolC false [23, 51] [46] 0 1 (by decide))
  have Z6482 := (m.poolC false [23, 54] [40] 1 0 (by decide))
  have Z6486 := (m.poolC false [23, 57] [40] 1 0 (by decide))
  have Z6488 := (m.poolC false [23, 57] [46] 0 1 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6500 := (m.poolC false [24, 29] [46] 0 1 (by decide))
  have Z6502 := (m.poolC false [24, 30] [40] 1 0 (by decide))
  have Z6510 := (m.poolC false [24, 39] [40] 1 0 (by decide))
  have Z6514 := (m.poolC false [24, 51] [40] 1 0 (by decide))
  have Z6522 := (m.poolC false [24, 54] [40] 1 0 (by decide))
  have Z6526 := (m.poolC false [24, 57] [40] 1 0 (by decide))
  have Z6528 := (m.poolC false [24, 57] [46] 0 1 (by decide))
  have Z6530 := (m.poolC false [24, 63] [40] 1 0 (by decide))
  have Z6532 := (m.poolC false [24, 63] [46] 0 1 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6578 := (m.poolC false [29, 39] [40] 1 0 (by decide))
  have Z6580 := (m.poolC false [29, 39] [46] 0 1 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6592 := (m.poolC false [29, 54] [46] 0 1 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6596 := (m.poolC false [29, 57] [46] 0 1 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6600 := (m.poolC false [29, 63] [46] 0 1 (by decide))
  have Z6605 := (m.poolC false [30, 39] [40] 0 0 (by decide))
  have Z6610 := (m.poolC false [30, 51] [40] 1 0 (by decide))
  have Z6618 := (m.poolC false [30, 54] [40] 1 0 (by decide))
  have Z6622 := (m.poolC false [30, 57] [40] 1 0 (by decide))
  have Z6630 := (m.poolC false [33, 39] [40] 1 0 (by decide))
  have Z6634 := (m.poolC false [33, 51] [40] 1 0 (by decide))
  have Z6650 := (m.poolC false [33, 63] [40] 1 0 (by decide))
  have Z6652 := (m.poolC false [33, 63] [46] 0 1 (by decide))
  have Z6653 := (m.poolC false [39, 51] [40] 0 0 (by decide))
  have Z6654 := (m.poolC false [39, 51] [40] 1 0 (by decide))
  have Z6655 := (m.poolC false [39, 51] [46] 0 0 (by decide))
  have Z6661 := (m.poolC false [39, 54] [40] 0 0 (by decide))
  have Z6662 := (m.poolC false [39, 54] [40] 1 0 (by decide))
  have Z6670 := (m.poolC false [39, 63] [40] 1 0 (by decide))
  have Z6672 := (m.poolC false [39, 63] [46] 0 1 (by decide))
  have Z6682 := (m.poolC false [51, 57] [40] 1 0 (by decide))
  have Z6686 := (m.poolC false [51, 63] [40] 1 0 (by decide))
  have Z6688 := (m.poolC false [51, 63] [46] 0 1 (by decide))
  have Z6702 := (m.poolC false [54, 57] [40] 1 0 (by decide))
  have Z6706 := (m.poolC false [54, 63] [40] 1 0 (by decide))
  have Z6708 := (m.poolC false [54, 63] [46] 0 1 (by decide))
  have Z6710 := (m.poolC false [57, 63] [40] 1 0 (by decide))
  have Z6712 := (m.poolC false [57, 63] [46] 0 1 (by decide))
  have Z6713 := (m.poolC false [3, 5, 6] [] 0 0 (by decide))
  have Z6718 := (m.poolC false [3, 5, 20] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6736 := (m.poolC false [3, 6, 23] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6747 := (m.poolC false [3, 6, 63] [] 0 0 (by decide))
  have Z6752 := (m.poolC false [3, 9, 23] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6782 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6785 := (m.poolC false [3, 17, 30] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 18, 20] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 18, 24] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 18, 30] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6805 := (m.poolC false [3, 18, 63] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6810 := (m.poolC false [3, 20, 30] [] 0 0 (by decide))
  have Z6811 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6815 := (m.poolC false [3, 20, 54] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6818 := (m.poolC false [3, 23, 24] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6822 := (m.poolC false [3, 23, 33] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6826 := (m.poolC false [3, 23, 54] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6828 := (m.poolC false [3, 23, 63] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6834 := (m.poolC false [3, 24, 51] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 63] [] 0 0 (by decide))
  have Z6849 := (m.poolC false [3, 29, 33] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6853 := (m.poolC false [3, 29, 54] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 30, 33] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6858 := (m.poolC false [3, 30, 51] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 30, 54] [] 0 0 (by decide))
  have Z6862 := (m.poolC false [3, 30, 63] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6867 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6873 := (m.poolC false [3, 39, 63] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6876 := (m.poolC false [3, 51, 57] [] 0 0 (by decide))
  have Z6877 := (m.poolC false [3, 51, 63] [] 0 0 (by decide))
  have Z6882 := (m.poolC false [3, 54, 63] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6900 := (m.poolC false [5, 6, 63] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6911 := (m.poolC false [5, 9, 39] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6939 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 18, 30] [] 0 0 (by decide))
  have Z6953 := (m.poolC false [5, 18, 39] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 30, 63] [] 0 0 (by decide))
  have Z7016 := (m.poolC false [5, 33, 39] [] 0 0 (by decide))
  have Z7017 := (m.poolC false [5, 33, 51] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7025 := (m.poolC false [5, 39, 57] [] 0 0 (by decide))
  have Z7026 := (m.poolC false [5, 39, 63] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7035 := (m.poolC false [5, 54, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7077 := (m.poolC false [6, 17, 51] [] 0 0 (by decide))
  have Z7086 := (m.poolC false [6, 18, 29] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7101 := (m.poolC false [6, 20, 39] [] 0 0 (by decide))
  have Z7102 := (m.poolC false [6, 20, 51] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7111 := (m.poolC false [6, 23, 33] [] 0 0 (by decide))
  have Z7112 := (m.poolC false [6, 23, 39] [] 0 0 (by decide))
  have Z7113 := (m.poolC false [6, 23, 51] [] 0 0 (by decide))
  have Z7115 := (m.poolC false [6, 23, 54] [] 0 0 (by decide))
  have Z7116 := (m.poolC false [6, 23, 57] [] 0 0 (by decide))
  have Z7117 := (m.poolC false [6, 23, 63] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7140 := (m.poolC false [6, 29, 51] [] 0 0 (by decide))
  have Z7142 := (m.poolC false [6, 29, 54] [] 0 0 (by decide))
  have Z7144 := (m.poolC false [6, 29, 63] [] 0 0 (by decide))
  have Z7152 := (m.poolC false [6, 33, 39] [] 0 0 (by decide))
  have Z7158 := (m.poolC false [6, 39, 51] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7196 := (m.poolC false [9, 17, 39] [] 0 0 (by decide))
  have Z7197 := (m.poolC false [9, 17, 51] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7204 := (m.poolC false [9, 18, 24] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7209 := (m.poolC false [9, 18, 39] [] 0 0 (by decide))
  have Z7212 := (m.poolC false [9, 18, 54] [] 0 0 (by decide))
  have Z7214 := (m.poolC false [9, 18, 63] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7237 := (m.poolC false [9, 23, 63] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7242 := (m.poolC false [9, 24, 39] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7259 := (m.poolC false [9, 29, 39] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7271 := (m.poolC false [9, 30, 63] [] 0 0 (by decide))
  have Z7278 := (m.poolC false [9, 39, 51] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7281 := (m.poolC false [9, 39, 57] [] 0 0 (by decide))
  have Z7282 := (m.poolC false [9, 39, 63] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7291 := (m.poolC false [9, 54, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7400 := (m.poolC false [17, 18, 24] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7403 := (m.poolC false [17, 18, 30] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
  have Z7435 := (m.poolC false [17, 24, 29] [] 0 0 (by decide))
  have Z7438 := (m.poolC false [17, 24, 39] [] 0 0 (by decide))
  have Z7439 := (m.poolC false [17, 24, 51] [] 0 0 (by decide))
  have Z7442 := (m.poolC false [17, 24, 57] [] 0 0 (by decide))
  have Z7443 := (m.poolC false [17, 24, 63] [] 0 0 (by decide))
  have Z7454 := (m.poolC false [17, 29, 33] [] 0 0 (by decide))
  have Z7455 := (m.poolC false [17, 29, 39] [] 0 0 (by decide))
  have Z7456 := (m.poolC false [17, 29, 51] [] 0 0 (by decide))
  have Z7458 := (m.poolC false [17, 29, 54] [] 0 0 (by decide))
  have Z7459 := (m.poolC false [17, 29, 57] [] 0 0 (by decide))
  have Z7460 := (m.poolC false [17, 29, 63] [] 0 0 (by decide))
  have Z7463 := (m.poolC false [17, 30, 51] [] 0 0 (by decide))
  have Z7467 := (m.poolC false [17, 30, 63] [] 0 0 (by decide))
  have Z7469 := (m.poolC false [17, 33, 51] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7477 := (m.poolC false [17, 39, 57] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7481 := (m.poolC false [17, 51, 57] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7496 := (m.poolC false [18, 20, 51] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [18, 23, 24] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7505 := (m.poolC false [18, 23, 33] [] 0 0 (by decide))
  have Z7506 := (m.poolC false [18, 23, 39] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7509 := (m.poolC false [18, 23, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [18, 23, 57] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [18, 23, 63] [] 0 0 (by decide))
  have Z7513 := (m.poolC false [18, 24, 29] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [18, 24, 30] [] 0 0 (by decide))
  have Z7516 := (m.poolC false [18, 24, 39] [] 0 0 (by decide))
  have Z7517 := (m.poolC false [18, 24, 51] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [18, 24, 63] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [18, 29, 30] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7540 := (m.poolC false [18, 30, 39] [] 0 0 (by decide))
  have Z7541 := (m.poolC false [18, 30, 51] [] 0 0 (by decide))
  have Z7551 := (m.poolC false [18, 33, 63] [] 0 0 (by decide))
  have Z7552 := (m.poolC false [18, 39, 51] [] 0 0 (by decide))
  have Z7554 := (m.poolC false [18, 39, 54] [] 0 0 (by decide))
  have Z7555 := (m.poolC false [18, 39, 57] [] 0 0 (by decide))
  have Z7556 := (m.poolC false [18, 39, 63] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7559 := (m.poolC false [18, 51, 57] [] 0 0 (by decide))
  have Z7560 := (m.poolC false [18, 51, 63] [] 0 0 (by decide))
  have Z7565 := (m.poolC false [18, 54, 63] [] 0 0 (by decide))
  have Z7566 := (m.poolC false [18, 57, 63] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7575 := (m.poolC false [20, 23, 54] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7582 := (m.poolC false [20, 24, 39] [] 0 0 (by decide))
  have Z7587 := (m.poolC false [20, 24, 63] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7611 := (m.poolC false [20, 30, 63] [] 0 0 (by decide))
  have Z7612 := (m.poolC false [20, 33, 39] [] 0 0 (by decide))
  have Z7613 := (m.poolC false [20, 33, 51] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7618 := (m.poolC false [20, 39, 51] [] 0 0 (by decide))
  have Z7622 := (m.poolC false [20, 39, 63] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7631 := (m.poolC false [20, 54, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7637 := (m.poolC false [23, 24, 39] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [23, 24, 57] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [23, 24, 63] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7660 := (m.poolC false [23, 30, 33] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7666 := (m.poolC false [23, 30, 63] [] 0 0 (by decide))
  have Z7667 := (m.poolC false [23, 33, 39] [] 0 0 (by decide))
  have Z7668 := (m.poolC false [23, 33, 51] [] 0 0 (by decide))
  have Z7670 := (m.poolC false [23, 33, 54] [] 0 0 (by decide))
  have Z7671 := (m.poolC false [23, 33, 57] [] 0 0 (by decide))
  have Z7672 := (m.poolC false [23, 33, 63] [] 0 0 (by decide))
  have Z7673 := (m.poolC false [23, 39, 51] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7677 := (m.poolC false [23, 39, 63] [] 0 0 (by decide))
  have Z7679 := (m.poolC false [23, 51, 54] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7686 := (m.poolC false [23, 54, 63] [] 0 0 (by decide))
  have Z7687 := (m.poolC false [23, 57, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7699 := (m.poolC false [24, 29, 39] [] 0 0 (by decide))
  have Z7700 := (m.poolC false [24, 29, 51] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 30, 63] [] 0 0 (by decide))
  have Z7721 := (m.poolC false [24, 39, 57] [] 0 0 (by decide))
  have Z7722 := (m.poolC false [24, 39, 63] [] 0 0 (by decide))
  have Z7731 := (m.poolC false [24, 54, 63] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
  have Z7776 := (m.poolC false [29, 33, 39] [] 0 0 (by decide))
  have Z7777 := (m.poolC false [29, 33, 51] [] 0 0 (by decide))
  have Z7781 := (m.poolC false [29, 33, 63] [] 0 0 (by decide))
  have Z7782 := (m.poolC false [29, 39, 51] [] 0 0 (by decide))
  have Z7784 := (m.poolC false [29, 39, 54] [] 0 0 (by decide))
  have Z7785 := (m.poolC false [29, 39, 57] [] 0 0 (by decide))
  have Z7786 := (m.poolC false [29, 39, 63] [] 0 0 (by decide))
  have Z7788 := (m.poolC false [29, 51, 54] [] 0 0 (by decide))
  have Z7789 := (m.poolC false [29, 51, 57] [] 0 0 (by decide))
  have Z7790 := (m.poolC false [29, 51, 63] [] 0 0 (by decide))
  have Z7795 := (m.poolC false [29, 54, 63] [] 0 0 (by decide))
  have Z7796 := (m.poolC false [29, 57, 63] [] 0 0 (by decide))
  have Z7797 := (m.poolC false [30, 33, 39] [] 0 0 (by decide))
  have Z7798 := (m.poolC false [30, 33, 51] [] 0 0 (by decide))
  have Z7803 := (m.poolC false [30, 39, 51] [] 0 0 (by decide))
  have Z7805 := (m.poolC false [30, 39, 54] [] 0 0 (by decide))
  have Z7807 := (m.poolC false [30, 39, 63] [] 0 0 (by decide))
  have Z7816 := (m.poolC false [30, 54, 63] [] 0 0 (by decide))
  have Z7817 := (m.poolC false [30, 57, 63] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7820 := (m.poolC false [33, 39, 54] [] 0 0 (by decide))
  have Z7822 := (m.poolC false [33, 39, 63] [] 0 0 (by decide))
  have Z7824 := (m.poolC false [33, 51, 54] [] 0 0 (by decide))
  have Z7825 := (m.poolC false [33, 51, 57] [] 0 0 (by decide))
  have Z7831 := (m.poolC false [33, 54, 63] [] 0 0 (by decide))
  have Z7834 := (m.poolC false [39, 51, 54] [] 0 0 (by decide))
  have Z7835 := (m.poolC false [39, 51, 57] [] 0 0 (by decide))
  have Z7836 := (m.poolC false [39, 51, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7842 := (m.poolC false [39, 57, 63] [] 0 0 (by decide))
  have Z7847 := (m.poolC false [51, 54, 63] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h32 h78 h84 h87 h92 h96 h104 h118 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u87 := negOk (f:=f) (i:=87) (fun eq => h87 ((cell (p:=z) (x:=22) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u104 := negOk (f:=f) (i:=104) (fun eq => h104 ((cell (p:=z) (x:=39) (s:=1) (by decide) (by decide)).mp eq))
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := posOk (f:=f) (i:=124) ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mpr h124)
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u49 := Z2488
  have u113 := Z2489
  have u54 := (R u118 Z2734 118)
  have u60 := (R u124 Z3052 124)
  have good : Claims4 f s35784 := ⟨⟨⟨⟨⟨⟨(R u1 Z3 1),Z3378,(R u1 Z3 1),(R u1 Z3 1)⟩,⟨(R u49 (R u1 Z840 1) 49),(R (R Z4863 u32 32) u96 96),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1550,Z6068,Z1550,Z1550⟩,⟨(R (R Z2485 u80 80) u104 104),(R Z7024 u104 104),(R (R Z2485 u80 80) u104 104),(R (R Z2485 u80 80) u104 104)⟩⟩,⟨⟨Z174,Z3577,Z174,Z174⟩,⟨Z1098,(R (R (R Z5117 u32 32) u78 78) u96 96),Z1098,Z1098⟩,⟨Z1853,Z6400,Z1853,Z1853⟩,⟨(R u124 Z2668 124),Z7398,(R u124 Z2668 124),(R u124 Z2668 124)⟩⟩,⟨⟨Z344,Z3820,Z344,Z344⟩,⟨(R Z1226 u32 32),(R Z5384 u84 84),(R Z1226 u32 32),(R Z1226 u32 32)⟩,⟨Z2053,Z6682,Z2053,Z2053⟩,⟨Z2942,Z7531,Z2942,Z2942⟩⟩,⟨⟨(R Z510 u78 78),(R (R (R Z4276 u32 32) u84 84) u96 96),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1384 u28 28),(R (R (R Z5757 u32 32) u96 96) u120 120),(R Z1384 u28 28),(R Z1384 u28 28)⟩,⟨(R u107 Z2269 107),Z6853,(R u107 Z2269 107),(R u107 Z2269 107)⟩,⟨(R Z3179 u54 54),(R Z7673 u104 104),(R Z3179 u54 54),(R Z3179 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z29 65),Z3458,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z927,(R (R Z4927 u32 32) u96 96),Z927,Z927⟩,⟨Z1590,Z6162,Z1590,Z1590⟩,⟨(R u113 Z2512 113),Z7113,(R u113 Z2512 113),(R u113 Z2512 113)⟩⟩,⟨⟨(R u1 Z206 1),Z3632,(R u1 Z206 1),(R u1 Z206 1)⟩,⟨(R u118 Z1130 118),(R (R Z5161 u78 78) u120 120),(R u118 Z1130 118),(R u118 Z1130 118)⟩,⟨Z1887,Z6464,Z1887,Z1887⟩,⟨(R u118 Z2777 118),Z7427,(R u118 Z2777 118),(R u118 Z2777 118)⟩⟩,⟨⟨(R u16 Z362 16),Z3866,(R u16 Z362 16),(R u16 Z362 16)⟩,⟨Z1286,(R Z5490 u120 120),Z1286,Z1286⟩,⟨(R u45 (R u43 Z2103 43) 45),Z6739,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,⟨(R u124 Z2986 124),Z7560,(R u124 Z2986 124),(R u124 Z2986 124)⟩⟩,⟨⟨(R u16 Z576 16),(R (R Z4556 u32 32) u96 96),(R u16 Z576 16),(R u16 Z576 16)⟩,⟨(R u124 (R u92 Z1455 92) 124),(R (R Z5777 u32 32) u96 96),(R u124 (R u92 Z1455 92) 124),(R u124 (R u92 Z1455 92) 124)⟩,⟨(R u45 Z2312 45),Z6882,(R u45 Z2312 45),(R u45 Z2312 45)⟩,⟨Z3211,(R Z7721 u104 104),Z3211,Z3211⟩⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3508,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨(R Z986 u84 84),(R (R Z5019 u32 32) u96 96),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6298,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u49 Z2532 49),Z7197,(R u49 Z2532 49),(R u49 Z2532 49)⟩⟩,⟨⟨Z262,Z3683,Z262,Z262⟩,⟨Z1154,(R (R Z5237 u32 32) u96 96),Z1154,Z1154⟩,⟨Z1965,Z6514,Z1965,Z1965⟩,⟨Z2807,Z7460,Z2807,Z2807⟩⟩,⟨⟨(R (R Z401 u80 80) u104 104),Z3976,(R (R Z401 u80 80) u104 104),(R (R Z401 u80 80) u104 104)⟩,⟨Z1316,(R (R Z5588 u32 32) u96 96),Z1316,Z1316⟩,⟨Z2206,Z6793,Z2206,Z2206⟩,⟨(R u107 Z3045 107),Z7603,(R u107 Z3045 107),(R u107 Z3045 107)⟩⟩,⟨⟨(R u109 Z663 109),Z4600,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1496,Z5842,Z1496,Z1496⟩,⟨(R u45 Z2331 45),Z6945,(R u45 Z2331 45),(R u45 Z2331 45)⟩,⟨Z3263,Z7790,Z3263,Z3263⟩⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3540,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨Z1063,(R (R (R Z5084 u78 78) u84 84) u120 120),Z1063,Z1063⟩,⟨Z1779,Z6345,Z1779,Z1779⟩,⟨(R u113 Z2603 113),Z7239,(R u113 Z2603 113),(R u113 Z2603 113)⟩⟩,⟨⟨(R Z294 u78 78),Z3738,(R Z294 u78 78),(R Z294 u78 78)⟩,⟨Z1173,(R (R Z5333 u84 84) u87 87),Z1173,Z1173⟩,⟨Z2018,Z6600,Z2018,Z2018⟩,⟨Z2857,Z7493,Z2857,Z2857⟩⟩,⟨⟨Z475,(R (R (R Z4149 u32 32) u78 78) u96 96),Z475,Z475⟩,⟨Z1343,(R (R Z5667 u32 32) u96 96),Z1343,Z1343⟩,⟨(R u107 Z2233 107),Z6817,(R u107 Z2233 107),(R u107 Z2233 107)⟩,⟨(R u45 Z3108 45),Z7653,(R u45 Z3108 45),(R u45 Z3108 45)⟩⟩,⟨⟨Z767,(R Z4768 u84 84),Z767,Z767⟩,⟨Z1518,Z6010,Z1518,Z1518⟩,⟨(R u45 (R u43 Z2383 43) 45),Z6977,(R u45 (R u43 Z2383 43) 45),(R u45 (R u43 Z2383 43) 45)⟩,⟨Z3322,(R Z7834 u104 104),Z3322,Z3322⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z12 1),Z3388,(R u1 Z12 1),(R u1 Z12 1)⟩,⟨(R u113 (R u65 Z866 65) 113),Z4868,(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨(R (R Z1566 u78 78) u96 96),Z6090,(R (R Z1566 u78 78) u96 96),(R (R Z1566 u78 78) u96 96)⟩,⟨(R u49 Z2492 49),Z7035,(R u49 Z2492 49),(R u49 Z2492 49)⟩⟩,⟨⟨Z182,Z3591,Z182,Z182⟩,⟨Z1106,(R (R (R Z5138 u32 32) u78 78) u96 96),Z1106,Z1106⟩,⟨Z1862,Z6414,Z1862,Z1862⟩,⟨(R u118 (R u113 Z2708 113) 118),Z7403,(R u118 (R u113 Z2708 113) 118),(R u118 (R u113 Z2708 113) 118)⟩⟩,⟨⟨(R Z350 u87 87),Z3826,(R Z350 u87 87),(R Z350 u87 87)⟩,⟨(R (R (R Z1251 u87 87) u96 96) u120 120),Z5443,(R (R (R Z1251 u87 87) u96 96) u120 120),(R (R (R Z1251 u87 87) u96 96) u120 120)⟩,⟨Z2057,Z6706,Z2057,Z2057⟩,⟨Z2965,Z7536,Z2965,Z2965⟩⟩,⟨⟨(R u43 Z531 43),(R (R Z4332 u32 32) u96 96),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R u92 Z1389 92),(R (R Z5762 u32 32) u96 96),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨(R u107 Z2273 107),Z6858,(R u107 Z2273 107),(R u107 Z2273 107)⟩,⟨(R Z3184 u54 54),Z7679,(R Z3184 u54 54),(R Z3184 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3464,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨(R Z933 u84 84),(R (R Z4956 u32 32) u96 96),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R Z1594 u32 32),Z6182,(R Z1594 u32 32),(R Z1594 u32 32)⟩,⟨(R u113 Z2516 113),Z7119,(R u113 Z2516 113),(R u113 Z2516 113)⟩⟩,⟨⟨(R u65 Z227 65),Z3639,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨(R u118 Z1134 118),(R (R Z5174 u78 78) u120 120),(R u118 Z1134 118),(R u118 Z1134 118)⟩,⟨(R u45 Z1892 45),Z6473,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R (R u118 Z2781 118) u120 120),Z7432,(R (R u118 Z2781 118) u120 120),(R (R u118 Z2781 118) u120 120)⟩⟩,⟨⟨Z366,Z3875,Z366,Z366⟩,⟨Z1296,(R (R (R Z5542 u32 32) u87 87) u96 96),Z1296,Z1296⟩,⟨(R u109 (R u107 Z2141 107) 109),Z6755,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,⟨Z2991,Z7571,Z2991,Z2991⟩⟩,⟨⟨(R u92 Z599 92),(R (R Z4566 u32 32) u96 96),(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1468,(R (R Z5782 u32 32) u96 96),Z1468,Z1468⟩,⟨(R u109 Z2316 109),Z6900,(R u109 Z2316 109),(R u109 Z2316 109)⟩,⟨Z3236,Z7769,Z3236,Z3236⟩⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3515,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨Z993,(R (R (R Z5063 u32 32) u78 78) u96 96),Z993,Z993⟩,⟨Z1742,Z6306,Z1742,Z1742⟩,⟨(R u113 Z2552 113),Z7204,(R u113 Z2552 113),(R u113 Z2552 113)⟩⟩,⟨⟨Z269,Z3696,Z269,Z269⟩,⟨Z1158,(R (R Z5269 u32 32) u96 96),Z1158,Z1158⟩,⟨(R Z1969 u54 54),Z6530,(R Z1969 u54 54),(R Z1969 u54 54)⟩,⟨Z2830,(R Z7474 u104 104),Z2830,Z2830⟩⟩,⟨⟨(R (R Z405 u80 80) u104 104),Z4008,(R (R Z405 u80 80) u104 104),(R (R Z405 u80 80) u104 104)⟩,⟨Z1326,(R (R Z5610 u32 32) u96 96),Z1326,Z1326⟩,⟨(R u43 Z2214 43),Z6798,(R u43 Z2214 43),(R u43 Z2214 43)⟩,⟨(R u124 (R u92 Z3085 92) 124),Z7613,(R u124 (R u92 Z3085 92) 124),(R u124 (R u92 Z3085 92) 124)⟩⟩,⟨⟨Z676,Z4676,Z676,Z676⟩,⟨Z1500,Z5958,Z1500,Z1500⟩,⟨(R u45 Z2335 45),(R Z6953 u104 104),(R u45 Z2335 45),(R u45 Z2335 45)⟩,⟨Z3272,Z7798,Z3272,Z3272⟩⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3546,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨Z1068,(R Z5089 u78 78),Z1068,Z1068⟩,⟨Z1784,Z6350,Z1784,Z1784⟩,⟨(R u113 Z2613 113),(R Z7259 u104 104),(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R Z298 u78 78),Z3759,(R Z298 u78 78),(R Z298 u78 78)⟩,⟨Z1204,(R Z5343 u84 84),Z1204,Z1204⟩,⟨Z2034,Z6622,Z2034,Z2034⟩,⟨(R Z2861 u54 54),Z7504,(R Z2861 u54 54),(R Z2861 u54 54)⟩⟩,⟨⟨Z483,(R Z4166 u78 78),Z483,Z483⟩,⟨(R u92 Z1347 92),(R (R Z5708 u32 32) u96 96),(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u107 Z2237 107),Z6822,(R u107 Z2237 107),(R u107 Z2237 107)⟩,⟨(R u109 Z3137 109),Z7658,(R u109 Z3137 109),(R u109 Z3137 109)⟩⟩,⟨⟨(R Z775 u80 80),(R (R Z4795 u84 84) u120 120),(R Z775 u80 80),(R Z775 u80 80)⟩,⟨Z1526,Z6026,Z1526,Z1526⟩,⟨(R u109 (R u107 Z2409 107) 109),Z7001,(R u109 (R u107 Z2409 107) 109),(R u109 (R u107 Z2409 107) 109)⟩,⟨Z3326,(R Z7842 u104 104),Z3326,Z3326⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3418,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z883,(R (R Z4907 u78 78) u87 87),Z883,Z883⟩,⟨Z1572,Z6114,Z1572,Z1572⟩,⟨(R u49 Z2499 49),Z7086,(R u49 Z2499 49),(R u49 Z2499 49)⟩⟩,⟨⟨(R Z190 u84 84),Z3598,(R Z190 u84 84),(R Z190 u84 84)⟩,⟨(R Z1119 u54 54),(R (R (R Z5150 u32 32) u78 78) u96 96),(R Z1119 u54 54),(R Z1119 u54 54)⟩,⟨Z1873,(R Z6426 u104 104),Z1873,Z1873⟩,⟨(R u113 Z2718 113),Z7410,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨Z354,Z3830,Z354,Z354⟩,⟨Z1255,(R (R Z5465 u32 32) u96 96),Z1255,Z1255⟩,⟨Z2063,Z6713,Z2063,Z2063⟩,⟨(R Z2972 u60 60),Z7541,(R Z2972 u60 60),(R Z2972 u60 60)⟩⟩,⟨⟨(R u107 Z548 107),(R (R Z4408 u87 87) u120 120),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u92 Z1394 92),(R (R Z5767 u32 32) u96 96),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u107 Z2277 107),Z6867,(R u107 Z2277 107),(R u107 Z2277 107)⟩,⟨(R u118 Z3195 118),Z7687,(R u118 Z3195 118),(R u118 Z3195 118)⟩⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3491,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨Z957,(R (R Z4992 u32 32) u96 96),Z957,Z957⟩,⟨Z1617,Z6202,Z1617,Z1617⟩,⟨(R u113 Z2520 113),Z7144,(R u113 Z2520 113),(R u113 Z2520 113)⟩⟩,⟨⟨(R u65 Z237 65),Z3658,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨(R u118 Z1140 118),(R (R Z5189 u78 78) u120 120),(R u118 Z1140 118),(R u118 Z1140 118)⟩,⟨(R u109 Z1930 109),Z6486,(R u109 Z1930 109),(R u109 Z1930 109)⟩,⟨(R u118 Z2785 118),Z7439,(R u118 Z2785 118),(R u118 Z2785 118)⟩⟩,⟨⟨(R u16 Z370 16),Z3879,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨Z1304,(R (R (R Z5546 u32 32) u87 87) u96 96),Z1304,Z1304⟩,⟨Z2178,Z6781,Z2178,Z2178⟩,⟨(R u124 (R u107 Z3028 107) 124),Z7577,(R u124 (R u107 Z3028 107) 124),(R u124 (R u107 Z3028 107) 124)⟩⟩,⟨⟨(R Z613 u80 80),(R (R Z4571 u32 32) u96 96),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1475,Z5789,Z1475,Z1475⟩,⟨(R u109 Z2322 109),(R Z6911 u104 104),(R u109 Z2322 109),(R u109 Z2322 109)⟩,⟨Z3242,Z7777,Z3242,Z3242⟩⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3522,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨Z1001,(R (R Z5076 u78 78) u84 84),Z1001,Z1001⟩,⟨Z1768,Z6318,Z1768,Z1768⟩,⟨(R u113 Z2556 113),Z7214,(R u113 Z2556 113),(R u113 Z2556 113)⟩⟩,⟨⟨Z273,Z3712,Z273,Z273⟩,⟨Z1162,(R (R (R Z5273 u32 32) u96 96) u120 120),Z1162,Z1162⟩,⟨(R u118 Z1986 118),(R Z6578 u104 104),(R u118 Z1986 118),(R u118 Z1986 118)⟩,⟨(R (R Z2837 u87 87) u120 120),Z7480,(R (R Z2837 u87 87) u120 120),(R (R Z2837 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z437 65),(R Z4050 u78 78),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R Z1333 u28 28),(R (R Z5615 u32 32) u96 96),(R Z1333 u28 28),(R Z1333 u28 28)⟩,⟨(R u43 Z2223 43),Z6805,(R u43 Z2223 43),(R u43 Z2223 43)⟩,⟨(R u124 (R u92 Z3093 92) 124),Z7626,(R u124 (R u92 Z3093 92) 124),(R u124 (R u92 Z3093 92) 124)⟩⟩,⟨⟨(R u16 Z685 16),(R (R Z4741 u32 32) u96 96),(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1507,Z5974,Z1507,Z1507⟩,⟨(R u45 Z2339 45),Z6962,(R u45 Z2339 45),(R u45 Z2339 45)⟩,⟨(R u124 Z3296 124),Z7816,(R u124 Z3296 124),(R u124 Z3296 124)⟩⟩⟩,⟨⟨⟨Z151,Z3555,Z151,Z151⟩,⟨(R Z1089 u87 87),(R Z5095 u78 78),(R Z1089 u87 87),(R Z1089 u87 87)⟩,⟨(R u107 Z1819 107),Z6368,(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2626,Z7271,Z2626,Z2626⟩⟩,⟨⟨Z320,Z3764,Z320,Z320⟩,⟨Z1211,(R (R (R Z5373 u32 32) u84 84) u96 96),Z1211,Z1211⟩,⟨(R Z2043 u104 104),Z6652,(R Z2043 u104 104),(R Z2043 u104 104)⟩,⟨Z2865,Z7509,Z2865,Z2865⟩⟩,⟨⟨Z495,(R (R Z4174 u78 78) u120 120),Z495,Z495⟩,⟨Z1353,(R (R Z5712 u32 32) u96 96),Z1353,Z1353⟩,⟨(R u107 Z2241 107),Z6827,(R u107 Z2241 107),(R u107 Z2241 107)⟩,⟨(R u109 Z3145 109),Z7662,(R u109 Z3145 109),(R u109 Z3145 109)⟩⟩,⟨⟨(R u16 Z781 16),(R (R Z4828 u32 32) u96 96),(R u16 Z781 16),(R u16 Z781 16)⟩,⟨Z1536,Z6044,Z1536,Z1536⟩,⟨Z2435,Z7006,Z2435,Z2435⟩,Z3352⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3452,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨Z906,(R Z4914 u78 78),Z906,Z906⟩,⟨Z1586,Z6136,Z1586,Z1586⟩,⟨(R u113 Z2508 113),Z7104,(R u113 Z2508 113),(R u113 Z2508 113)⟩⟩,⟨⟨Z194,Z3606,Z194,Z194⟩,⟨(R u118 Z1125 118),(R (R (R Z5155 u32 32) u78 78) u96 96),(R u118 Z1125 118),(R u118 Z1125 118)⟩,⟨Z1883,Z6450,Z1883,Z1883⟩,⟨(R u113 Z2726 113),Z7418,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R u16 Z358 16),Z3847,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1278,(R (R (R Z5469 u32 32) u96 96) u120 120),Z1278,Z1278⟩,⟨Z2067,(R Z6725 u104 104),Z2067,Z2067⟩,⟨Z2978,(R Z7555 u104 104),Z2978,Z2978⟩⟩,⟨⟨(R u107 Z557 107),(R (R Z4476 u32 32) u96 96),(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1412,(R (R Z5772 u32 32) u96 96),Z1412,Z1412⟩,⟨(R u45 Z2306 45),(R Z6873 u104 104),(R u45 Z2306 45),(R u45 Z2306 45)⟩,⟨(R u118 Z3201 118),Z7702,(R u118 Z3201 118),(R u118 Z3201 118)⟩⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3498,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨Z962,(R (R Z5014 u32 32) u96 96),Z962,Z962⟩,⟨(R (R Z1622 u87 87) u96 96),Z6226,(R (R Z1622 u87 87) u96 96),(R (R Z1622 u87 87) u96 96)⟩,⟨(R u49 Z2525 49),Z7190,(R u49 Z2525 49),(R u49 Z2525 49)⟩⟩,⟨⟨Z255,Z3675,Z255,Z255⟩,⟨Z1150,(R Z5203 u84 84),Z1150,Z1150⟩,⟨Z1950,Z6499,Z1950,Z1950⟩,⟨Z2792,(R Z7455 u104 104),Z2792,Z2792⟩⟩,⟨⟨Z382,Z3883,Z382,Z382⟩,⟨Z1312,(R Z5566 u87 87),Z1312,Z1312⟩,⟨Z2202,(R Z6787 u104 104),Z2202,Z2202⟩,⟨(R u107 Z3037 107),Z7598,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨(R u45 Z634 45),(R (R Z4582 u32 32) u96 96),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨Z1490,(R Z5798 u120 120),Z1490,Z1490⟩,⟨(R u109 Z2326 109),Z6937,(R u109 Z2326 109),(R u109 Z2326 109)⟩,⟨Z3255,(R Z7785 u104 104),Z3255,Z3255⟩⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3531,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R Z1011 u28 28),(R (R Z5080 u78 78) u84 84),(R Z1011 u28 28),(R Z1011 u28 28)⟩,⟨Z1772,Z6332,Z1772,Z1772⟩,⟨(R u49 Z2576 49),(R Z7232 u104 104),(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z285,Z3719,Z285,Z285⟩,⟨Z1166,(R Z5321 u84 84),Z1166,Z1166⟩,⟨Z1996,Z6592,Z1996,Z1996⟩,⟨Z2847,Z7488,Z2847,Z2847⟩⟩,⟨⟨Z455,(R (R Z4084 u32 32) u96 96),Z455,Z455⟩,⟨(R u92 Z1337 92),(R (R Z5663 u32 32) u96 96),(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u107 Z2228 107),Z6811,(R u107 Z2228 107),(R u107 Z2228 107)⟩,⟨(R u124 (R u92 Z3097 92) 124),(R Z7637 u104 104),(R u124 (R u92 Z3097 92) 124),(R u124 (R u92 Z3097 92) 124)⟩⟩,⟨⟨(R u16 Z732 16),(R Z4757 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1514,Z5994,Z1514,Z1514⟩,⟨(R u109 Z2360 109),Z6970,(R u109 Z2360 109),(R u109 Z2360 109)⟩,⟨Z3318,(R Z7822 u104 104),Z3318,Z3318⟩⟩⟩,⟨⟨⟨Z162,Z3569,Z162,Z162⟩,⟨(R Z1094 u87 87),(R (R (R Z5111 u78 78) u87 87) u120 120),(R Z1094 u87 87),(R Z1094 u87 87)⟩,⟨Z1837,Z6382,Z1837,Z1837⟩,⟨Z2651,(R Z7282 u104 104),Z2651,Z2651⟩⟩,⟨⟨Z331,Z3795,Z331,Z331⟩,⟨Z1220,(R (R (R Z5377 u32 32) u84 84) u96 96),Z1220,Z1220⟩,⟨Z2048,(R Z6661 u104 104),Z2048,Z2048⟩,⟨(R u113 Z2921 113),Z7514,(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z506 u78 78),(R (R Z4216 u32 32) u96 96),(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1377,(R (R Z5753 u32 32) u96 96),Z1377,Z1377⟩,⟨(R u43 Z2246 43),Z6838,(R u43 Z2246 43),(R u43 Z2246 43)⟩,⟨Z3158,Z7668,Z3158,Z3158⟩⟩,⟨⟨(R u16 Z788 16),(R (R Z4859 u32 32) u96 96),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨(R Z1540 u32 32),Z6054,(R Z1540 u32 32),(R Z1540 u32 32)⟩,⟨Z2456,(R Z7016 u104 104),Z2456,Z2456⟩,Z3372⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z4 1),Z3380,(R u1 Z4 1),(R u1 Z4 1)⟩,⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z4864 u32 32) u96 96) u120 120),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1552,Z6074,Z1552,Z1552⟩,⟨(R (R Z2486 u80 80) u104 104),(R Z7025 u104 104),(R (R Z2486 u80 80) u104 104),(R (R Z2486 u80 80) u104 104)⟩⟩,⟨⟨Z176,Z3578,Z176,Z176⟩,⟨Z1100,(R Z5127 u78 78),Z1100,Z1100⟩,⟨Z1856,Z6402,Z1856,Z1856⟩,⟨(R (R Z2677 u84 84) u120 120),Z7399,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨(R Z347 u87 87),Z3821,(R Z347 u87 87),(R Z347 u87 87)⟩,⟨(R Z1227 u32 32),(R Z5418 u87 87),(R Z1227 u32 32),(R Z1227 u32 32)⟩,⟨Z2054,Z6686,Z2054,Z2054⟩,⟨Z2946,Z7532,Z2946,Z2946⟩⟩,⟨⟨(R Z511 u78 78),(R Z4294 u84 84),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1385 u28 28),(R (R Z5759 u32 32) u96 96),(R Z1385 u28 28),(R Z1385 u28 28)⟩,⟨(R u107 Z2270 107),Z6855,(R u107 Z2270 107),(R u107 Z2270 107)⟩,⟨(R Z3180 u54 54),(R Z7675 u104 104),(R Z3180 u54 54),(R Z3180 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z30 65),Z3460,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨(R Z930 u84 84),(R (R (R Z4942 u32 32) u84 84) u96 96),(R Z930 u84 84),(R Z930 u84 84)⟩,⟨Z1591,Z6166,Z1591,Z1591⟩,⟨(R u113 Z2513 113),Z7115,(R u113 Z2513 113),(R u113 Z2513 113)⟩⟩,⟨⟨(R u65 Z221 65),Z3633,(R u65 Z221 65),(R u65 Z221 65)⟩,⟨(R u118 Z1131 118),(R Z5165 u78 78),(R u118 Z1131 118),(R u118 Z1131 118)⟩,⟨(R Z1888 u104 104),Z6466,(R Z1888 u104 104),(R Z1888 u104 104)⟩,⟨(R u118 Z2778 118),(R Z7428 u104 104),(R u118 Z2778 118),(R u118 Z2778 118)⟩⟩,⟨⟨Z363,Z3868,Z363,Z363⟩,⟨Z1287,(R (R (R Z5511 u32 32) u87 87) u96 96),Z1287,Z1287⟩,⟨(R u109 (R u107 Z2129 107) 109),(R Z6742 u104 104),(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,⟨(R u124 Z2987 124),Z7565,(R u124 Z2987 124),(R u124 Z2987 124)⟩⟩,⟨⟨(R Z589 u28 28),(R (R Z4560 u32 32) u96 96),(R Z589 u28 28),(R Z589 u28 28)⟩,⟨(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R Z5778 u32 32) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96),(R (R u92 (R Z1460 u84 84) 92) u96 96)⟩,⟨(R u109 Z2313 109),Z6889,(R u109 Z2313 109),(R u109 Z2313 109)⟩,⟨Z3232,(R Z7722 u104 104),Z3232,Z3232⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3510,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R Z988 u87 87),(R (R Z5020 u32 32) u96 96),(R Z988 u87 87),(R Z988 u87 87)⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6300,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u118 (R u113 Z2549 113) 118),Z7200,(R u118 (R u113 Z2549 113) 118),(R u118 (R u113 Z2549 113) 118)⟩⟩,⟨⟨Z264,Z3684,Z264,Z264⟩,⟨Z1155,(R (R Z5248 u32 32) u96 96),Z1155,Z1155⟩,⟨(R Z1966 u54 54),Z6522,(R Z1966 u54 54),(R Z1966 u54 54)⟩,⟨Z2809,Z7463,Z2809,Z2809⟩⟩,⟨⟨(R Z402 u104 104),(R Z3980 u78 78),(R Z402 u104 104),(R Z402 u104 104)⟩,⟨Z1317,(R (R Z5598 u32 32) u96 96),Z1317,Z1317⟩,⟨(R u43 Z2210 43),Z6794,(R u43 Z2210 43),(R u43 Z2210 43)⟩,⟨(R u124 Z3080 124),Z7604,(R u124 Z3080 124),(R u124 Z3080 124)⟩⟩,⟨⟨(R u109 Z664 109),Z4616,(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1497,(R Z5843 u120 120),Z1497,Z1497⟩,⟨(R u45 Z2332 45),Z6947,(R u45 Z2332 45),(R u45 Z2332 45)⟩,⟨Z3264,Z7795,Z3264,Z3264⟩⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3542,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨Z1064,(R (R Z5086 u78 78) u84 84),Z1064,Z1064⟩,⟨Z1780,Z6346,Z1780,Z1780⟩,⟨(R u113 Z2604 113),(R Z7242 u104 104),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z295 u78 78),Z3739,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨Z1174,(R (R (R Z5336 u84 84) u87 87) u120 120),Z1174,Z1174⟩,⟨Z2020,(R Z6605 u104 104),Z2020,Z2020⟩,⟨Z2858,Z7496,Z2858,Z2858⟩⟩,⟨⟨Z478,(R (R (R Z4150 u32 32) u78 78) u96 96),Z478,Z478⟩,⟨(R u92 Z1344 92),(R (R (R Z5668 u32 32) u96 96) u120 120),(R u92 Z1344 92),(R u92 Z1344 92)⟩,⟨(R u107 Z2234 107),Z6818,(R u107 Z2234 107),(R u107 Z2234 107)⟩,⟨(R u45 Z3115 45),(R Z7654 u104 104),(R u45 Z3115 45),(R u45 Z3115 45)⟩⟩,⟨⟨(R Z772 u80 80),(R (R Z4774 u32 32) u96 96),(R Z772 u80 80),(R Z772 u80 80)⟩,⟨Z1519,Z6012,Z1519,Z1519⟩,⟨(R u45 (R u43 Z2393 43) 45),Z6979,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,⟨Z3323,(R Z7835 u104 104),Z3323,Z3323⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z18 1),Z3412,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨(R u113 (R u65 Z872 65) 113),(R Z4872 u120 120),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨(R (R Z1568 u78 78) u96 96),Z6094,(R (R Z1568 u78 78) u96 96),(R (R Z1568 u78 78) u96 96)⟩,⟨(R u49 Z2493 49),Z7036,(R u49 Z2493 49),(R u49 Z2493 49)⟩⟩,⟨⟨Z185,Z3593,Z185,Z185⟩,⟨Z1107,(R Z5142 u78 78),Z1107,Z1107⟩,⟨Z1863,Z6416,Z1863,Z1863⟩,⟨(R u118 (R u113 Z2712 113) 118),(R Z7405 u104 104),(R u118 (R u113 Z2712 113) 118),(R u118 (R u113 Z2712 113) 118)⟩⟩,⟨⟨(R Z351 u87 87),Z3827,(R Z351 u87 87),(R Z351 u87 87)⟩,⟨(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R Z5444 u32 32) u96 96),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1252 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2059,Z6708,Z2059,Z2059⟩,⟨(R Z2968 u60 60),Z7537,(R Z2968 u60 60),(R Z2968 u60 60)⟩⟩,⟨⟨(R u107 Z542 107),(R Z4376 u87 87),(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R u92 Z1390 92),(R (R Z5763 u32 32) u96 96),(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u124 (R u107 Z2274 107) 124),Z6860,(R u124 (R u107 Z2274 107) 124),(R u124 (R u107 Z2274 107) 124)⟩,⟨(R u118 Z3186 118),Z7680,(R u118 Z3186 118),(R u118 Z3186 118)⟩⟩⟩,⟨⟨⟨Z35,Z3465,Z35,Z35⟩,⟨Z934,(R (R (R Z4969 u32 32) u87 87) u96 96),Z934,Z934⟩,⟨Z1610,Z6186,Z1610,Z1610⟩,⟨(R u113 Z2517 113),(R Z7139 u104 104),(R u113 Z2517 113),(R u113 Z2517 113)⟩⟩,⟨⟨(R u65 Z231 65),Z3641,(R u65 Z231 65),(R u65 Z231 65)⟩,⟨(R u118 Z1136 118),(R Z5177 u78 78),(R u118 Z1136 118),(R u118 Z1136 118)⟩,⟨(R u109 Z1918 109),Z6474,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R (R u118 Z2782 118) u120 120),Z7433,(R (R u118 Z2782 118) u120 120),(R (R u118 Z2782 118) u120 120)⟩⟩,⟨⟨(R u16 Z367 16),Z3876,(R u16 Z367 16),(R u16 Z367 16)⟩,⟨Z1299,(R (R (R Z5543 u32 32) u87 87) u96 96),Z1299,Z1299⟩,⟨Z2155,(R Z6758 u104 104),Z2155,Z2155⟩,⟨Z2997,(R Z7572 u104 104),Z2997,Z2997⟩⟩,⟨⟨(R u92 Z605 92),(R (R Z4568 u32 32) u96 96),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1471,(R (R (R Z5784 u32 32) u96 96) u120 120),Z1471,Z1471⟩,⟨(R u109 Z2317 109),Z6903,(R u109 Z2317 109),(R u109 Z2317 109)⟩,⟨Z3237,(R Z7770 u104 104),Z3237,Z3237⟩⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3517,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨Z995,(R Z5066 u78 78),Z995,Z995⟩,⟨Z1754,Z6308,Z1754,Z1754⟩,⟨(R u118 (R u113 Z2553 113) 118),Z7206,(R u118 (R u113 Z2553 113) 118),(R u118 (R u113 Z2553 113) 118)⟩⟩,⟨⟨Z270,Z3707,Z270,Z270⟩,⟨Z1159,(R (R Z5270 u32 32) u96 96),Z1159,Z1159⟩,⟨(R u118 Z1975 118),Z6532,(R u118 Z1975 118),(R u118 Z1975 118)⟩,⟨(R Z2834 u120 120),(R Z7476 u104 104),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z406,(R (R Z4010 u32 32) u96 96),Z406,Z406⟩,⟨Z1327,(R (R Z5611 u32 32) u96 96),Z1327,Z1327⟩,⟨(R u43 Z2216 43),(R Z6800 u104 104),(R u43 Z2216 43),(R u43 Z2216 43)⟩,⟨(R u124 (R u92 Z3087 92) 124),Z7617,(R u124 (R u92 Z3087 92) 124),(R u124 (R u92 Z3087 92) 124)⟩⟩,⟨⟨Z679,(R Z4694 u120 120),Z679,Z679⟩,⟨Z1503,Z5962,Z1503,Z1503⟩,⟨(R u45 Z2336 45),Z6954,(R u45 Z2336 45),(R u45 Z2336 45)⟩,⟨Z3278,(R Z7803 u104 104),Z3278,Z3278⟩⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3547,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨Z1076,(R (R (R Z5092 u32 32) u78 78) u96 96),Z1076,Z1076⟩,⟨(R u43 Z1789 43),Z6354,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2614 113),Z7260,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R Z299 u78 78),Z3761,(R Z299 u78 78),(R Z299 u78 78)⟩,⟨Z1205,(R Z5346 u84 84),Z1205,Z1205⟩,⟨Z2035,(R Z6630 u104 104),Z2035,Z2035⟩,⟨(R Z2862 u54 54),Z7505,(R Z2862 u54 54),(R Z2862 u54 54)⟩⟩,⟨⟨Z484,(R Z4168 u78 78),Z484,Z484⟩,⟨(R u92 Z1348 92),(R (R Z5709 u32 32) u96 96),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨(R u107 Z2238 107),(R Z6823 u104 104),(R u107 Z2238 107),(R u107 Z2238 107)⟩,⟨(R u109 Z3139 109),Z7659,(R u109 Z3139 109),(R u109 Z3139 109)⟩⟩,⟨⟨Z776,(R (R Z4803 u32 32) u96 96),Z776,Z776⟩,⟨Z1527,Z6028,Z1527,Z1527⟩,⟨(R u109 (R u107 Z2419 107) 109),Z7002,(R u109 (R u107 Z2419 107) 109),(R u109 (R u107 Z2419 107) 109)⟩,⟨Z3327,Z7847,Z3327,Z3327⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3433,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z894,(R (R (R Z4911 u32 32) u78 78) u96 96),Z894,Z894⟩,⟨Z1583,Z6118,Z1583,Z1583⟩,⟨(R u49 Z2505 49),Z7098,(R u49 Z2505 49),(R u49 Z2505 49)⟩⟩,⟨⟨(R Z191 u84 84),Z3601,(R Z191 u84 84),(R Z191 u84 84)⟩,⟨(R Z1121 u54 54),(R (R (R Z5151 u32 32) u78 78) u96 96),(R Z1121 u54 54),(R Z1121 u54 54)⟩,⟨Z1877,Z6430,Z1877,Z1877⟩,⟨(R u113 Z2719 113),Z7411,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R u16 Z355 16),Z3831,(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1257,(R (R Z5466 u32 32) u96 96),Z1257,Z1257⟩,⟨Z2064,Z6718,Z2064,Z2064⟩,⟨(R u124 Z2973 124),Z7551,(R u124 Z2973 124),(R u124 Z2973 124)⟩⟩,⟨⟨(R u107 Z551 107),(R (R Z4430 u32 32) u96 96),(R u107 Z551 107),(R u107 Z551 107)⟩,⟨(R u92 Z1395 92),(R (R Z5768 u32 32) u96 96),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u124 (R u107 Z2278 107) 124),(R Z6869 u104 104),(R u124 (R u107 Z2278 107) 124),(R u124 (R u107 Z2278 107) 124)⟩,⟨(R u118 Z3198 118),Z7697,(R u118 Z3198 118),(R u118 Z3198 118)⟩⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3493,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z958,(R (R Z5002 u32 32) u96 96),Z958,Z958⟩,⟨(R (R Z1619 u87 87) u96 96),(R Z6210 u104 104),(R (R Z1619 u87 87) u96 96),(R (R Z1619 u87 87) u96 96)⟩,⟨(R u113 Z2521 113),(R Z7152 u104 104),(R u113 Z2521 113),(R u113 Z2521 113)⟩⟩,⟨⟨(R u65 Z239 65),Z3671,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨(R u118 Z1141 118),(R Z5192 u78 78),(R u118 Z1141 118),(R u118 Z1141 118)⟩,⟨(R u109 Z1931 109),Z6488,(R u109 Z1931 109),(R u109 Z1931 109)⟩,⟨(R (R u118 Z2786 118) u120 120),Z7442,(R (R u118 Z2786 118) u120 120),(R (R u118 Z2786 118) u120 120)⟩⟩,⟨⟨(R u16 Z371 16),Z3880,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨Z1305,(R (R (R (R Z5547 u32 32) u87 87) u96 96) u120 120),Z1305,Z1305⟩,⟨Z2180,Z6782,Z2180,Z2180⟩,⟨(R u124 (R u107 Z3031 107) 124),Z7579,(R u124 (R u107 Z3031 107) 124),(R u124 (R u107 Z3031 107) 124)⟩⟩,⟨⟨Z618,(R (R Z4572 u32 32) u96 96),Z618,Z618⟩,⟨Z1477,Z5791,Z1477,Z1477⟩,⟨(R u109 Z2323 109),Z6916,(R u109 Z2323 109),(R u109 Z2323 109)⟩,⟨Z3244,Z7781,Z3244,Z3244⟩⟩⟩,⟨⟨⟨Z87,Z3524,Z87,Z87⟩,⟨Z1002,(R (R Z5077 u78 78) u84 84),Z1002,Z1002⟩,⟨Z1769,Z6322,Z1769,Z1769⟩,⟨(R u113 Z2557 113),Z7215,(R u113 Z2557 113),(R u113 Z2557 113)⟩⟩,⟨⟨Z276,Z3713,Z276,Z276⟩,⟨Z1163,(R (R Z5275 u32 32) u96 96),Z1163,Z1163⟩,⟨(R u118 Z1988 118),(R Z6580 u104 104),(R u118 Z1988 118),(R u118 Z1988 118)⟩,⟨(R (R Z2838 u87 87) u120 120),Z7481,(R (R Z2838 u87 87) u120 120),(R (R Z2838 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z440 65),(R Z4068 u87 87),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1334 92),(R (R Z5616 u32 32) u96 96),(R u92 Z1334 92),(R u92 Z1334 92)⟩,⟨(R u43 Z2224 43),Z6806,(R u43 Z2224 43),(R u43 Z2224 43)⟩,⟨(R u124 (R u92 Z3094 92) 124),Z7631,(R u124 (R u92 Z3094 92) 124),(R u124 (R u92 Z3094 92) 124)⟩⟩,⟨⟨Z688,(R (R Z4752 u78 78) u84 84),Z688,Z688⟩,⟨Z1509,Z5978,Z1509,Z1509⟩,⟨(R u109 Z2356 109),(R Z6965 u104 104),(R u109 Z2356 109),(R u109 Z2356 109)⟩,⟨(R u124 Z3302 124),Z7817,(R u124 Z3302 124),(R u124 Z3302 124)⟩⟩⟩,⟨⟨⟨Z158,Z3557,Z158,Z158⟩,⟨(R Z1090 u87 87),(R Z5096 u78 78),(R Z1090 u87 87),(R Z1090 u87 87)⟩,⟨(R u107 Z1827 107),Z6370,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨Z2628,(R Z7278 u104 104),Z2628,Z2628⟩⟩,⟨⟨Z323,Z3765,Z323,Z323⟩,⟨Z1213,(R (R (R Z5374 u32 32) u84 84) u96 96),Z1213,Z1213⟩,⟨(R Z2044 u104 104),(R Z6653 u104 104),(R Z2044 u104 104),(R Z2044 u104 104)⟩,⟨(R Z2866 u54 54),Z7510,(R Z2866 u54 54),(R Z2866 u54 54)⟩⟩,⟨⟨Z500,(R (R Z4176 u78 78) u120 120),Z500,Z500⟩,⟨Z1358,(R (R (R Z5713 u32 32) u96 96) u120 120),Z1358,Z1358⟩,⟨Z2242,Z6828,Z2242,Z2242⟩,⟨(R u109 Z3147 109),Z7664,(R u109 Z3147 109),(R u109 Z3147 109)⟩⟩,⟨⟨(R u16 Z782 16),Z4831,(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1537,Z6046,Z1537,Z1537⟩,⟨(R u16 Z2451 16),Z7007,(R u16 Z2451 16),(R u16 Z2451 16)⟩,Z3353⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3454,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z907,(R Z4916 u78 78),Z907,Z907⟩,⟨Z1587,Z6138,Z1587,Z1587⟩,⟨(R u113 Z2509 113),Z7109,(R u113 Z2509 113),(R u113 Z2509 113)⟩⟩,⟨⟨(R u1 Z195 1),Z3608,(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1126,(R (R (R Z5156 u32 32) u78 78) u96 96),Z1126,Z1126⟩,⟨(R Z1884 u104 104),Z6452,(R Z1884 u104 104),(R Z1884 u104 104)⟩,⟨(R u118 Z2768 118),Z7420,(R u118 Z2768 118),(R u118 Z2768 118)⟩⟩,⟨⟨Z359,Z3848,Z359,Z359⟩,⟨Z1279,(R (R Z5471 u32 32) u96 96),Z1279,Z1279⟩,⟨Z2068,Z6726,Z2068,Z2068⟩,⟨(R u124 Z2983 124),(R Z7556 u104 104),(R u124 Z2983 124),(R u124 Z2983 124)⟩⟩,⟨⟨(R u107 Z558 107),(R (R Z4514 u32 32) u96 96),(R u107 Z558 107),(R u107 Z558 107)⟩,⟨(R u92 Z1442 92),(R (R Z5773 u32 32) u96 96),(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u45 Z2309 45),Z6875,(R u45 Z2309 45),(R u45 Z2309 45)⟩,⟨(R u118 Z3202 118),Z7703,(R u118 Z3202 118),(R u118 Z3202 118)⟩⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3500,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R (R Z983 u84 84) u87 87),(R (R Z5015 u32 32) u96 96),(R (R Z983 u84 84) u87 87),(R (R Z983 u84 84) u87 87)⟩,⟨(R (R Z1623 u87 87) u96 96),Z6230,(R (R Z1623 u87 87) u96 96),(R (R Z1623 u87 87) u96 96)⟩,⟨(R u49 Z2526 49),Z7191,(R u49 Z2526 49),(R u49 Z2526 49)⟩⟩,⟨⟨Z256,Z3677,Z256,Z256⟩,⟨Z1151,(R (R Z5212 u32 32) u96 96),Z1151,Z1151⟩,⟨Z1956,Z6500,Z1956,Z1956⟩,⟨Z2795,Z7456,Z2795,Z2795⟩⟩,⟨⟨Z385,Z3884,Z385,Z385⟩,⟨Z1313,(R Z5572 u87 87),Z1313,Z1313⟩,⟨Z2203,Z6788,Z2203,Z2203⟩,⟨(R u107 Z3041 107),(R Z7599 u104 104),(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨(R u109 Z657 109),(R (R Z4584 u32 32) u96 96),(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1493,Z5818,Z1493,Z1493⟩,⟨(R u109 Z2327 109),Z6939,(R u109 Z2327 109),(R u109 Z2327 109)⟩,⟨Z3258,(R Z7786 u104 104),Z3258,Z3258⟩⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3533,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R Z1014 u28 28),(R (R Z5081 u78 78) u84 84),(R Z1014 u28 28),(R Z1014 u28 28)⟩,⟨Z1774,Z6338,Z1774,Z1774⟩,⟨(R u49 Z2579 49),Z7233,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨Z286,Z3722,Z286,Z286⟩,⟨Z1167,(R (R Z5327 u84 84) u87 87),Z1167,Z1167⟩,⟨Z2006,Z6594,Z2006,Z2006⟩,⟨Z2848,Z7489,Z2848,Z2848⟩⟩,⟨⟨Z459,(R Z4122 u78 78),Z459,Z459⟩,⟨Z1340,(R (R Z5664 u32 32) u96 96),Z1340,Z1340⟩,⟨(R u107 Z2229 107),(R Z6812 u104 104),(R u107 Z2229 107),(R u107 Z2229 107)⟩,⟨(R u124 (R u92 Z3098 92) 124),Z7641,(R u124 (R u92 Z3098 92) 124),(R u124 (R u92 Z3098 92) 124)⟩⟩,⟨⟨Z750,(R (R (R Z4758 u32 32) u78 78) u96 96),Z750,Z750⟩,⟨Z1515,Z6002,Z1515,Z1515⟩,⟨(R u109 Z2361 109),Z6973,(R u109 Z2361 109),(R u109 Z2361 109)⟩,⟨Z3319,Z7824,Z3319,Z3319⟩⟩⟩,⟨⟨⟨Z164,Z3572,Z164,Z164⟩,⟨Z1095,(R (R Z5113 u78 78) u87 87),Z1095,Z1095⟩,⟨Z1847,Z6390,Z1847,Z1847⟩,⟨(R Z2653 u60 60),Z7285,(R Z2653 u60 60),(R Z2653 u60 60)⟩⟩,⟨⟨Z333,Z3799,Z333,Z333⟩,⟨(R Z1222 u32 32),(R (R (R (R Z5378 u32 32) u84 84) u96 96) u120 120),(R Z1222 u32 32),(R Z1222 u32 32)⟩,⟨Z2050,(R Z6662 u104 104),Z2050,Z2050⟩,⟨(R u113 Z2928 113),(R Z7516 u104 104),(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨(R Z507 u78 78),Z4236,(R Z507 u78 78),(R Z507 u78 78)⟩,⟨(R Z1381 u28 28),(R (R Z5754 u32 32) u96 96),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨(R u43 Z2247 43),Z6849,(R u43 Z2247 43),(R u43 Z2247 43)⟩,⟨Z3165,Z7670,Z3165,Z3165⟩⟩,⟨⟨(R u16 Z790 16),(R (R Z4860 u32 32) u96 96),(R u16 Z790 16),(R u16 Z790 16)⟩,⟨(R Z1541 u32 32),Z6056,(R Z1541 u32 32),(R Z1541 u32 32)⟩,⟨(R Z2482 u104 104),Z7017,(R Z2482 u104 104),(R Z2482 u104 104)⟩,Z3373⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z8 1),Z3382,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R u49 (R u1 Z849 1) 49),(R (R Z4866 u32 32) u96 96),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1554,(R Z6078 u104 104),Z1554,Z1554⟩,⟨(R u49 Z2490 49),(R Z7026 u104 104),(R u49 Z2490 49),(R u49 Z2490 49)⟩⟩,⟨⟨Z178,Z3579,Z178,Z178⟩,⟨Z1101,(R (R (R Z5128 u32 32) u78 78) u96 96),Z1101,Z1101⟩,⟨Z1859,Z6404,Z1859,Z1859⟩,⟨Z2681,Z7400,Z2681,Z2681⟩⟩,⟨⟨Z348,Z3823,Z348,Z348⟩,⟨(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z5421 u32 32) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96),(R (R (R Z1248 u84 84) u87 87) u96 96)⟩,⟨Z2055,Z6688,Z2055,Z2055⟩,⟨Z2952,(R Z7533 u104 104),Z2952,Z2952⟩⟩,⟨⟨(R u43 Z519 43),(R (R Z4300 u84 84) u120 120),(R u43 Z519 43),(R u43 Z519 43)⟩,⟨(R u92 Z1387 92),(R (R Z5760 u32 32) u96 96),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨(R u124 (R u107 Z2271 107) 124),Z6856,(R u124 (R u107 Z2271 107) 124),(R u124 (R u107 Z2271 107) 124)⟩,⟨Z3181,(R Z7676 u104 104),Z3181,Z3181⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z3462,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R Z931 u84 84),(R Z4943 u84 84),(R Z931 u84 84),(R Z931 u84 84)⟩,⟨Z1592,Z6174,Z1592,Z1592⟩,⟨(R u113 Z2514 113),Z7116,(R u113 Z2514 113),(R u113 Z2514 113)⟩⟩,⟨⟨(R u65 Z225 65),Z3635,(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1132,(R Z5166 u78 78),Z1132,Z1132⟩,⟨(R Z1889 u104 104),(R Z6470 u104 104),(R Z1889 u104 104),(R Z1889 u104 104)⟩,⟨(R u118 Z2779 118),Z7429,(R u118 Z2779 118),(R u118 Z2779 118)⟩⟩,⟨⟨(R u16 Z364 16),Z3873,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨Z1290,(R (R (R Z5522 u32 32) u87 87) u96 96),Z1290,Z1290⟩,⟨(R u109 (R u107 Z2139 107) 109),Z6747,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,⟨(R u124 Z2988 124),Z7566,(R u124 Z2988 124),(R u124 Z2988 124)⟩⟩,⟨⟨Z593,(R (R Z4562 u32 32) u96 96),Z593,Z593⟩,⟨Z1466,(R (R (R Z5779 u32 32) u96 96) u120 120),Z1466,Z1466⟩,⟨(R u109 Z2314 109),Z6892,(R u109 Z2314 109),(R u109 Z2314 109)⟩,⟨Z3234,Z7731,Z3234,Z3234⟩⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3512,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨Z990,Z5023,Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6302,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨(R u113 Z2550 113),Z7201,(R u113 Z2550 113),(R u113 Z2550 113)⟩⟩,⟨⟨Z267,Z3686,Z267,Z267⟩,⟨Z1156,(R (R Z5258 u32 32) u96 96),Z1156,Z1156⟩,⟨(R Z1967 u54 54),Z6526,(R Z1967 u54 54),(R Z1967 u54 54)⟩,⟨Z2810,Z7467,Z2810,Z2810⟩⟩,⟨⟨(R (R Z403 u80 80) u104 104),Z3984,(R (R Z403 u80 80) u104 104),(R (R Z403 u80 80) u104 104)⟩,⟨Z1324,(R (R Z5608 u32 32) u96 96),Z1324,Z1324⟩,⟨(R u43 Z2212 43),Z6795,(R u43 Z2212 43),(R u43 Z2212 43)⟩,⟨(R u124 (R u92 Z3082 92) 124),Z7611,(R u124 (R u92 Z3082 92) 124),(R u124 (R u92 Z3082 92) 124)⟩⟩,⟨⟨(R Z665 u78 78),Z4630,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1498,(R Z5859 u120 120),Z1498,Z1498⟩,⟨(R u45 Z2333 45),Z6950,(R u45 Z2333 45),(R u45 Z2333 45)⟩,⟨Z3266,Z7796,Z3266,Z3266⟩⟩⟩,⟨⟨⟨(R u65 Z125 65),Z3543,(R u65 Z125 65),(R u65 Z125 65)⟩,⟨Z1065,(R (R Z5087 u78 78) u84 84),Z1065,Z1065⟩,⟨Z1781,Z6347,Z1781,Z1781⟩,⟨(R u113 Z2605 113),Z7246,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨Z296,Z3756,Z296,Z296⟩,⟨Z1201,(R (R Z5339 u84 84) u87 87),Z1201,Z1201⟩,⟨Z2021,Z6610,Z2021,Z2021⟩,⟨Z2859,Z7501,Z2859,Z2859⟩⟩,⟨⟨Z480,(R (R (R Z4151 u32 32) u78 78) u96 96),Z480,Z480⟩,⟨(R u92 Z1345 92),(R (R Z5670 u32 32) u96 96),(R u92 Z1345 92),(R u92 Z1345 92)⟩,⟨(R u107 Z2235 107),Z6820,(R u107 Z2235 107),(R u107 Z2235 107)⟩,⟨(R u45 Z3121 45),Z7655,(R u45 Z3121 45),(R u45 Z3121 45)⟩⟩,⟨⟨(R Z773 u80 80),(R (R (R Z4789 u32 32) u84 84) u96 96),(R Z773 u80 80),(R Z773 u80 80)⟩,⟨Z1524,Z6018,Z1524,Z1524⟩,⟨(R u45 (R u43 Z2394 43) 45),Z6980,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,⟨Z3324,(R Z7836 u104 104),Z3324,Z3324⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z19 65),Z3415,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨(R u113 (R u65 Z875 65) 113),(R Z4879 u120 120),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨(R (R Z1569 u78 78) u96 96),Z6102,(R (R Z1569 u78 78) u96 96),(R (R Z1569 u78 78) u96 96)⟩,⟨(R u49 Z2495 49),Z7073,(R u49 Z2495 49),(R u49 Z2495 49)⟩⟩,⟨⟨(R Z188 u84 84),Z3595,(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1109,(R (R (R Z5148 u32 32) u78 78) u96 96),Z1109,Z1109⟩,⟨Z1866,Z6418,Z1866,Z1866⟩,⟨(R u118 (R u113 Z2713 113) 118),Z7406,(R u118 (R u113 Z2713 113) 118),(R u118 (R u113 Z2713 113) 118)⟩⟩,⟨⟨(R Z352 u87 87),Z3828,(R Z352 u87 87),(R Z352 u87 87)⟩,⟨(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R Z5454 u32 32) u96 96),(R (R (R Z1253 u84 84) u96 96) u120 120),(R (R (R Z1253 u84 84) u96 96) u120 120)⟩,⟨Z2060,Z6710,Z2060,Z2060⟩,⟨(R Z2970 u60 60),Z7538,(R Z2970 u60 60),(R Z2970 u60 60)⟩⟩,⟨⟨(R u107 Z545 107),(R (R (R Z4382 u32 32) u87 87) u96 96),(R u107 Z545 107),(R u107 Z545 107)⟩,⟨(R u92 Z1391 92),(R (R (R Z5764 u32 32) u96 96) u120 120),(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u107 Z2275 107),Z6862,(R u107 Z2275 107),(R u107 Z2275 107)⟩,⟨(R u118 Z3189 118),Z7681,(R u118 Z3189 118),(R u118 Z3189 118)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3488,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z941,(R (R Z4975 u87 87) u120 120),Z941,Z941⟩,⟨Z1611,Z6190,Z1611,Z1611⟩,⟨(R u113 Z2518 113),Z7140,(R u113 Z2518 113),(R u113 Z2518 113)⟩⟩,⟨⟨(R u65 Z232 65),Z3653,(R u65 Z232 65),(R u65 Z232 65)⟩,⟨(R u118 Z1137 118),(R Z5178 u78 78),(R u118 Z1137 118),(R u118 Z1137 118)⟩,⟨(R u109 Z1924 109),Z6476,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R (R u118 Z2783 118) u120 120),Z7435,(R (R u118 Z2783 118) u120 120),(R (R u118 Z2783 118) u120 120)⟩⟩,⟨⟨(R u16 Z368 16),Z3877,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1301,(R (R (R Z5544 u32 32) u87 87) u96 96),Z1301,Z1301⟩,⟨Z2175,Z6779,Z2175,Z2175⟩,⟨(R u43 Z3011 43),Z7573,(R u43 Z3011 43),(R u43 Z3011 43)⟩⟩,⟨⟨(R u92 Z607 92),(R (R Z4569 u32 32) u96 96),(R u92 Z607 92),(R u92 Z607 92)⟩,⟨Z1472,(R (R (R Z5785 u32 32) u96 96) u120 120),Z1472,Z1472⟩,⟨(R u109 Z2319 109),Z6908,(R u109 Z2319 109),(R u109 Z2319 109)⟩,⟨Z3239,Z7775,Z3239,Z3239⟩⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3519,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨Z996,(R (R (R Z5074 u78 78) u84 84) u87 87),Z996,Z996⟩,⟨Z1755,Z6314,Z1755,Z1755⟩,⟨(R u118 (R u113 Z2554 113) 118),(R Z7209 u104 104),(R u118 (R u113 Z2554 113) 118),(R u118 (R u113 Z2554 113) 118)⟩⟩,⟨⟨Z271,Z3708,Z271,Z271⟩,⟨Z1160,(R (R Z5271 u32 32) u96 96),Z1160,Z1160⟩,⟨Z1976,Z6570,Z1976,Z1976⟩,⟨(R (R Z2835 u87 87) u120 120),(R Z7477 u104 104),(R (R Z2835 u87 87) u120 120),(R (R Z2835 u87 87) u120 120)⟩⟩,⟨⟨(R u1 Z414 1),(R (R Z4012 u32 32) u96 96),(R u1 Z414 1),(R u1 Z414 1)⟩,⟨(R Z1328 u28 28),(R (R Z5612 u32 32) u96 96),(R Z1328 u28 28),(R Z1328 u28 28)⟩,⟨(R u43 Z2217 43),Z6801,(R u43 Z2217 43),(R u43 Z2217 43)⟩,⟨(R u124 Z3089 124),(R Z7618 u104 104),(R u124 Z3089 124),(R u124 Z3089 124)⟩⟩,⟨⟨(R u16 Z682 16),Z4704,(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1504,Z5970,Z1504,Z1504⟩,⟨(R u45 Z2337 45),Z6958,(R u45 Z2337 45),(R u45 Z2337 45)⟩,⟨(R u124 Z3291 124),(R Z7805 u104 104),(R u124 Z3291 124),(R u124 Z3291 124)⟩⟩⟩,⟨⟨⟨(R u65 Z130 65),Z3550,(R u65 Z130 65),(R u65 Z130 65)⟩,⟨Z1077,(R Z5093 u78 78),Z1077,Z1077⟩,⟨(R u107 Z1815 107),Z6358,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2616 113),Z7263,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨Z300,Z3762,Z300,Z300⟩,⟨Z1207,(R (R (R Z5353 u32 32) u84 84) u96 96),Z1207,Z1207⟩,⟨Z2038,Z6634,Z2038,Z2038⟩,⟨(R Z2863 u54 54),(R Z7506 u104 104),(R Z2863 u54 54),(R Z2863 u54 54)⟩⟩,⟨⟨Z485,(R Z4170 u78 78),Z485,Z485⟩,⟨(R u92 Z1349 92),(R (R Z5710 u32 32) u96 96),(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨(R u107 Z2239 107),Z6824,(R u107 Z2239 107),(R u107 Z2239 107)⟩,⟨(R u109 Z3141 109),Z7660,(R u109 Z3141 109),(R u109 Z3141 109)⟩⟩,⟨⟨(R u16 Z778 16),Z4806,(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1528,Z6034,Z1528,Z1528⟩,⟨(R u109 (R u107 Z2420 107) 109),(R Z7003 u104 104),(R u109 (R u107 Z2420 107) 109),(R u109 (R u107 Z2420 107) 109)⟩,⟨Z3337,Z7848,Z3337,Z3337⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3437,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨Z904,(R Z4912 u78 78),Z904,Z904⟩,⟨Z1584,Z6126,Z1584,Z1584⟩,⟨(R u113 Z2506 113),(R Z7101 u104 104),(R u113 Z2506 113),(R u113 Z2506 113)⟩⟩,⟨⟨(R Z192 u84 84),Z3602,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1123,(R (R (R Z5152 u32 32) u78 78) u96 96),Z1123,Z1123⟩,⟨Z1878,Z6438,Z1878,Z1878⟩,⟨(R u113 Z2720 113),Z7414,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨Z356,Z3832,Z356,Z356⟩,⟨Z1275,(R (R Z5467 u32 32) u96 96),Z1275,Z1275⟩,⟨Z2065,Z6719,Z2065,Z2065⟩,⟨(R u124 Z2975 124),(R Z7552 u104 104),(R u124 Z2975 124),(R u124 Z2975 124)⟩⟩,⟨⟨(R u107 Z554 107),(R (R Z4432 u32 32) u96 96),(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1397,(R (R Z5769 u32 32) u96 96),Z1397,Z1397⟩,⟨(R u45 Z2299 45),(R Z6871 u104 104),(R u45 Z2299 45),(R u45 Z2299 45)⟩,⟨(R u118 Z3199 118),(R Z7699 u104 104),(R u118 Z3199 118),(R u118 Z3199 118)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3495,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z959,(R (R Z5012 u32 32) u96 96),Z959,Z959⟩,⟨(R (R Z1620 u87 87) u96 96),Z6214,(R (R Z1620 u87 87) u96 96),(R (R Z1620 u87 87) u96 96)⟩,⟨Z2522,(R Z7158 u104 104),Z2522,Z2522⟩⟩,⟨⟨Z244,Z3672,Z244,Z244⟩,⟨Z1142,(R (R Z5194 u84 84) u87 87),Z1142,Z1142⟩,⟨Z1939,Z6497,Z1939,Z1939⟩,⟨Z2787,Z7443,Z2787,Z2787⟩⟩,⟨⟨Z372,Z3881,Z372,Z372⟩,⟨Z1306,(R (R (R Z5549 u32 32) u87 87) u96 96),Z1306,Z1306⟩,⟨Z2199,Z6784,Z2199,Z2199⟩,⟨(R u124 (R u107 Z3033 107) 124),(R Z7582 u104 104),(R u124 (R u107 Z3033 107) 124),(R u124 (R u107 Z3033 107) 124)⟩⟩,⟨⟨(R u45 Z622 45),(R (R (R Z4574 u32 32) u96 96) u120 120),(R u45 Z622 45),(R u45 Z622 45)⟩,⟨Z1484,(R Z5792 u120 120),Z1484,Z1484⟩,⟨(R u109 Z2324 109),Z6933,(R u109 Z2324 109),(R u109 Z2324 109)⟩,⟨Z3246,(R Z7782 u104 104),Z3246,Z3246⟩⟩⟩,⟨⟨⟨Z88,Z3525,Z88,Z88⟩,⟨Z1005,(R (R (R (R Z5078 u32 32) u78 78) u84 84) u96 96),Z1005,Z1005⟩,⟨Z1770,(R Z6326 u104 104),Z1770,Z1770⟩,⟨(R u113 Z2558 113),Z7226,(R u113 Z2558 113),(R u113 Z2558 113)⟩⟩,⟨⟨Z277,Z3715,Z277,Z277⟩,⟨Z1164,(R (R Z5276 u32 32) u96 96),Z1164,Z1164⟩,⟨(R u118 Z1989 118),Z6582,(R u118 Z1989 118),(R u118 Z1989 118)⟩,⟨Z2845,Z7482,Z2845,Z2845⟩⟩,⟨⟨(R u65 Z446 65),Z4076,(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1335 92),Z5626,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u43 Z2225 43),Z6809,(R u43 Z2225 43),(R u43 Z2225 43)⟩,⟨(R u124 Z3095 124),Z7632,(R u124 Z3095 124),(R u124 Z3095 124)⟩⟩,⟨⟨Z696,(R Z4753 u78 78),Z696,Z696⟩,⟨Z1510,Z5984,Z1510,Z1510⟩,⟨(R u109 Z2357 109),Z6966,(R u109 Z2357 109),(R u109 Z2357 109)⟩,⟨(R (R Z3314 u96 96) u120 120),(R Z7818 u104 104),(R (R Z3314 u96 96) u120 120),(R (R Z3314 u96 96) u120 120)⟩⟩⟩,⟨⟨⟨Z160,Z3560,Z160,Z160⟩,⟨(R Z1091 u87 87),(R (R Z5098 u78 78) u120 120),(R Z1091 u87 87),(R Z1091 u87 87)⟩,⟨(R u107 Z1828 107),Z6374,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨Z2647,(R Z7280 u104 104),Z2647,Z2647⟩⟩,⟨⟨Z328,Z3769,Z328,Z328⟩,⟨Z1214,(R (R (R Z5375 u32 32) u84 84) u96 96),Z1214,Z1214⟩,⟨(R Z2046 u104 104),(R Z6654 u104 104),(R Z2046 u104 104),(R Z2046 u104 104)⟩,⟨Z2893,Z7511,Z2893,Z2893⟩⟩,⟨⟨Z501,(R Z4184 u78 78),Z501,Z501⟩,⟨Z1360,(R (R Z5715 u32 32) u96 96),Z1360,Z1360⟩,⟨(R u43 Z2243 43),(R Z6833 u104 104),(R u43 Z2243 43),(R u43 Z2243 43)⟩,⟨(R u109 Z3150 109),Z7666,(R u109 Z3150 109),(R u109 Z3150 109)⟩⟩,⟨⟨(R u16 Z784 16),(R (R Z4839 u32 32) u96 96),(R u16 Z784 16),(R u16 Z784 16)⟩,⟨Z1538,Z6050,Z1538,Z1538⟩,⟨(R u16 Z2453 16),Z7008,(R u16 Z2453 16),(R u16 Z2453 16)⟩,Z3357⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3455,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z908,(R (R Z4917 u78 78) u120 120),Z908,Z908⟩,⟨Z1588,Z6142,Z1588,Z1588⟩,⟨(R u113 Z2510 113),Z7111,(R u113 Z2510 113),(R u113 Z2510 113)⟩⟩,⟨⟨(R u1 Z199 1),Z3613,(R u1 Z199 1),(R u1 Z199 1)⟩,⟨Z1127,(R Z5157 u78 78),Z1127,Z1127⟩,⟨(R Z1885 u104 104),Z6458,(R Z1885 u104 104),(R Z1885 u104 104)⟩,⟨(R u118 Z2769 118),Z7422,(R u118 Z2769 118),(R u118 Z2769 118)⟩⟩,⟨⟨Z360,Z3854,Z360,Z360⟩,⟨Z1281,(R (R Z5472 u32 32) u96 96),Z1281,Z1281⟩,⟨Z2069,Z6730,Z2069,Z2069⟩,⟨(R u124 Z2984 124),Z7558,(R u124 Z2984 124),(R u124 Z2984 124)⟩⟩,⟨⟨Z559,(R (R Z4516 u32 32) u96 96),Z559,Z559⟩,⟨(R u124 (R u92 Z1443 92) 124),(R (R Z5774 u32 32) u96 96),(R u124 (R u92 Z1443 92) 124),(R u124 (R u92 Z1443 92) 124)⟩,⟨(R u45 Z2310 45),Z6876,(R u45 Z2310 45),(R u45 Z2310 45)⟩,⟨(R u118 Z3204 118),Z7704,(R u118 Z3204 118),(R u118 Z3204 118)⟩⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3501,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R (R Z984 u84 84) u87 87),(R (R Z5016 u32 32) u96 96),(R (R Z984 u84 84) u87 87),(R (R Z984 u84 84) u87 87)⟩,⟨(R Z1624 u87 87),Z6232,(R Z1624 u87 87),(R Z1624 u87 87)⟩,⟨(R u49 Z2530 49),Z7193,(R u49 Z2530 49),(R u49 Z2530 49)⟩⟩,⟨⟨Z257,Z3680,Z257,Z257⟩,⟨Z1152,(R Z5222 u87 87),Z1152,Z1152⟩,⟨Z1961,Z6502,Z1961,Z1961⟩,⟨Z2796,Z7458,Z2796,Z2796⟩⟩,⟨⟨Z391,Z3885,Z391,Z391⟩,⟨Z1314,(R (R Z5573 u87 87) u120 120),Z1314,Z1314⟩,⟨Z2204,Z6790,Z2204,Z2204⟩,⟨(R u107 Z3042 107),Z7600,(R u107 Z3042 107),(R u107 Z3042 107)⟩⟩,⟨⟨(R u109 Z659 109),(R (R Z4586 u32 32) u96 96),(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1494,(R Z5819 u120 120),Z1494,Z1494⟩,⟨(R u109 Z2328 109),(R Z6940 u104 104),(R u109 Z2328 109),(R u109 Z2328 109)⟩,⟨Z3260,Z7788,Z3260,Z3260⟩⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3536,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨Z1042,(R (R Z5082 u78 78) u84 84),Z1042,Z1042⟩,⟨Z1775,Z6342,Z1775,Z1775⟩,⟨(R u49 Z2588 49),Z7236,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨Z289,Z3733,Z289,Z289⟩,⟨Z1168,(R (R Z5328 u84 84) u87 87),Z1168,Z1168⟩,⟨Z2012,Z6596,Z2012,Z2012⟩,⟨Z2849,Z7490,Z2849,Z2849⟩⟩,⟨⟨Z471,(R Z4124 u78 78),Z471,Z471⟩,⟨Z1341,(R (R Z5665 u32 32) u96 96),Z1341,Z1341⟩,⟨(R u107 Z2230 107),Z6813,(R u107 Z2230 107),(R u107 Z2230 107)⟩,⟨(R u124 Z3099 124),Z7642,(R u124 Z3099 124),(R u124 Z3099 124)⟩⟩,⟨⟨Z761,(R Z4760 u78 78),Z761,Z761⟩,⟨Z1516,(R Z6006 u104 104),Z1516,Z1516⟩,⟨(R u109 Z2363 109),Z6975,(R u109 Z2363 109),(R u109 Z2363 109)⟩,⟨Z3320,Z7825,Z3320,Z3320⟩⟩⟩,⟨⟨⟨Z165,Z3574,Z165,Z165⟩,⟨Z1096,(R (R Z5114 u78 78) u87 87),Z1096,Z1096⟩,⟨Z1849,Z6394,Z1849,Z1849⟩,⟨(R Z2654 u60 60),Z7291,(R Z2654 u60 60),(R Z2654 u60 60)⟩⟩,⟨⟨Z335,Z3800,Z335,Z335⟩,⟨(R Z1223 u32 32),(R (R (R Z5380 u32 32) u84 84) u96 96),(R Z1223 u32 32),(R Z1223 u32 32)⟩,⟨Z2051,(R Z6670 u104 104),Z2051,Z2051⟩,⟨(R u113 Z2934 113),Z7517,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R Z508 u78 78),(R (R Z4259 u84 84) u87 87),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨(R Z1382 u28 28),(R (R Z5755 u32 32) u96 96),(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨(R u43 Z2249 43),(R Z6850 u104 104),(R u43 Z2249 43),(R u43 Z2249 43)⟩,⟨Z3171,Z7671,Z3171,Z3171⟩⟩,⟨⟨(R u16 Z792 16),(R (R Z4861 u32 32) u96 96),(R u16 Z792 16),(R u16 Z792 16)⟩,⟨Z1544,Z6058,Z1544,Z1544⟩,⟨(R (R Z2483 u80 80) u104 104),Z7021,(R (R Z2483 u80 80) u104 104),(R (R Z2483 u80 80) u104 104)⟩,Z3375⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3385,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u49 (R u1 Z850 1) 49),(R (R Z4867 u32 32) u96 96),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1563,Z6082,Z1563,Z1563⟩,⟨(R u49 Z2491 49),Z7030,(R u49 Z2491 49),(R u49 Z2491 49)⟩⟩,⟨⟨Z180,Z3589,Z180,Z180⟩,⟨Z1103,(R Z5136 u78 78),Z1103,Z1103⟩,⟨Z1861,Z6406,Z1861,Z1861⟩,⟨(R u49 Z2694 49),Z7402,(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R Z349 u87 87),Z3825,(R Z349 u87 87),(R Z349 u87 87)⟩,⟨(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R Z5433 u32 32) u96 96),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120),(R (R (R (R Z1249 u84 84) u87 87) u96 96) u120 120)⟩,⟨Z2056,Z6702,Z2056,Z2056⟩,⟨Z2963,Z7534,Z2963,Z2963⟩⟩,⟨⟨(R u43 Z522 43),(R (R Z4330 u32 32) u96 96),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R u92 Z1388 92),(R (R Z5761 u32 32) u96 96),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨(R u107 Z2272 107),(R Z6857 u104 104),(R u107 Z2272 107),(R u107 Z2272 107)⟩,⟨(R Z3182 u54 54),(R Z7677 u104 104),(R Z3182 u54 54),(R Z3182 u54 54)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3463,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨(R Z932 u84 84),(R Z4947 u84 84),(R Z932 u84 84),(R Z932 u84 84)⟩,⟨(R Z1593 u32 32),Z6178,(R Z1593 u32 32),(R Z1593 u32 32)⟩,⟨(R u113 Z2515 113),Z7117,(R u113 Z2515 113),(R u113 Z2515 113)⟩⟩,⟨⟨(R u65 Z226 65),Z3637,(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1133,(R (R Z5168 u78 78) u120 120),Z1133,Z1133⟩,⟨Z1890,(R Z6472 u104 104),Z1890,Z1890⟩,⟨(R u118 Z2780 118),Z7431,(R u118 Z2780 118),(R u118 Z2780 118)⟩⟩,⟨⟨Z365,Z3874,Z365,Z365⟩,⟨Z1293,(R (R (R Z5532 u32 32) u87 87) u96 96),Z1293,Z1293⟩,⟨(R u109 (R u107 Z2140 107) 109),Z6752,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,⟨Z2989,Z7569,Z2989,Z2989⟩⟩,⟨⟨(R u92 Z594 92),(R (R Z4564 u32 32) u96 96),(R u92 Z594 92),(R u92 Z594 92)⟩,⟨Z1467,(R (R Z5781 u32 32) u96 96),Z1467,Z1467⟩,⟨(R u109 Z2315 109),Z6896,(R u109 Z2315 109),(R u109 Z2315 109)⟩,⟨Z3235,Z7732,Z3235,Z3235⟩⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3514,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨Z992,(R (R Z5059 u78 78) u87 87),Z992,Z992⟩,⟨Z1731,Z6304,Z1731,Z1731⟩,⟨(R u113 Z2551 113),Z7203,(R u113 Z2551 113),(R u113 Z2551 113)⟩⟩,⟨⟨Z268,Z3688,Z268,Z268⟩,⟨Z1157,(R (R Z5268 u32 32) u96 96),Z1157,Z1157⟩,⟨(R Z1968 u54 54),Z6528,(R Z1968 u54 54),(R Z1968 u54 54)⟩,⟨Z2827,Z7469,Z2827,Z2827⟩⟩,⟨⟨(R (R Z404 u80 80) u104 104),(R Z3986 u84 84),(R (R Z404 u80 80) u104 104),(R (R Z404 u80 80) u104 104)⟩,⟨Z1325,(R (R Z5609 u32 32) u96 96),Z1325,Z1325⟩,⟨(R u43 Z2213 43),Z6797,(R u43 Z2213 43),(R u43 Z2213 43)⟩,⟨(R u124 Z3083 124),(R Z7612 u104 104),(R u124 Z3083 124),(R u124 Z3083 124)⟩⟩,⟨⟨(R u16 Z674 16),Z4674,(R u16 Z674 16),(R u16 Z674 16)⟩,⟨Z1499,Z5954,Z1499,Z1499⟩,⟨(R u45 Z2334 45),Z6951,(R u45 Z2334 45),(R u45 Z2334 45)⟩,⟨Z3267,(R Z7797 u104 104),Z3267,Z3267⟩⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3545,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨Z1067,(R (R Z5088 u78 78) u87 87),Z1067,Z1067⟩,⟨Z1782,Z6348,Z1782,Z1782⟩,⟨(R u113 Z2612 113),Z7247,(R u113 Z2612 113),(R u113 Z2612 113)⟩⟩,⟨⟨(R Z297 u78 78),Z3758,(R Z297 u78 78),(R Z297 u78 78)⟩,⟨Z1202,(R (R (R Z5342 u32 32) u84 84) u96 96),Z1202,Z1202⟩,⟨Z2022,Z6618,Z2022,Z2022⟩,⟨Z2860,Z7503,Z2860,Z2860⟩⟩,⟨⟨Z481,(R (R (R Z4152 u32 32) u78 78) u96 96),Z481,Z481⟩,⟨(R u92 Z1346 92),(R (R Z5671 u32 32) u96 96),(R u92 Z1346 92),(R u92 Z1346 92)⟩,⟨(R u107 Z2236 107),Z6821,(R u107 Z2236 107),(R u107 Z2236 107)⟩,⟨(R u109 Z3134 109),Z7657,(R u109 Z3134 109),(R u109 Z3134 109)⟩⟩,⟨⟨(R Z774 u80 80),(R Z4794 u84 84),(R Z774 u80 80),(R Z774 u80 80)⟩,⟨Z1525,Z6022,Z1525,Z1525⟩,⟨(R u45 (R u43 Z2395 43) 45),Z6981,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,⟨Z3325,(R Z7841 u104 104),Z3325,Z3325⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3417,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨(R u113 (R u65 Z876 65) 113),(R Z4906 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨(R (R Z1571 u78 78) u96 96),Z6110,(R (R Z1571 u78 78) u96 96),(R (R Z1571 u78 78) u96 96)⟩,⟨(R u49 Z2496 49),Z7077,(R u49 Z2496 49),(R u49 Z2496 49)⟩⟩,⟨⟨Z189,Z3596,Z189,Z189⟩,⟨Z1112,(R (R (R Z5149 u32 32) u78 78) u96 96),Z1112,Z1112⟩,⟨Z1867,Z6422,Z1867,Z1867⟩,⟨(R u118 (R u113 Z2714 113) 118),Z7408,(R u118 (R u113 Z2714 113) 118),(R u118 (R u113 Z2714 113) 118)⟩⟩,⟨⟨Z353,Z3829,Z353,Z353⟩,⟨Z1254,(R (R Z5464 u32 32) u96 96),Z1254,Z1254⟩,⟨Z2061,Z6712,Z2061,Z2061⟩,⟨Z2971,(R Z7540 u104 104),Z2971,Z2971⟩⟩,⟨⟨(R u107 Z547 107),(R (R (R Z4384 u32 32) u87 87) u96 96),(R u107 Z547 107),(R u107 Z547 107)⟩,⟨(R u92 Z1392 92),(R (R Z5766 u32 32) u96 96),(R u92 Z1392 92),(R u92 Z1392 92)⟩,⟨(R u124 (R u107 Z2276 107) 124),(R Z6863 u104 104),(R u124 (R u107 Z2276 107) 124),(R u124 (R u107 Z2276 107) 124)⟩,⟨(R u118 Z3193 118),Z7686,(R u118 Z3193 118),(R u118 Z3193 118)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3489,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z944,(R (R Z4981 u32 32) u96 96),Z944,Z944⟩,⟨Z1614,Z6198,Z1614,Z1614⟩,⟨(R u113 Z2519 113),Z7142,(R u113 Z2519 113),(R u113 Z2519 113)⟩⟩,⟨⟨(R u65 Z233 65),Z3654,(R u65 Z233 65),(R u65 Z233 65)⟩,⟨(R u118 Z1139 118),(R (R Z5188 u78 78) u120 120),(R u118 Z1139 118),(R u118 Z1139 118)⟩,⟨(R u109 Z1925 109),Z6482,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R (R u118 Z2784 118) u120 120),(R Z7438 u104 104),(R (R u118 Z2784 118) u120 120),(R (R u118 Z2784 118) u120 120)⟩⟩,⟨⟨Z369,Z3878,Z369,Z369⟩,⟨Z1302,(R (R (R Z5545 u32 32) u87 87) u96 96),Z1302,Z1302⟩,⟨Z2177,Z6780,Z2177,Z2177⟩,⟨(R u43 Z3018 43),Z7575,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨(R u92 Z611 92),(R (R Z4570 u32 32) u96 96),(R u92 Z611 92),(R u92 Z611 92)⟩,⟨Z1474,(R (R Z5788 u32 32) u96 96),Z1474,Z1474⟩,⟨(R u109 Z2320 109),Z6910,(R u109 Z2320 109),(R u109 Z2320 109)⟩,⟨Z3241,(R Z7776 u104 104),Z3241,Z3241⟩⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3521,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨Z999,(R (R Z5075 u78 78) u84 84),Z999,Z999⟩,⟨Z1756,Z6316,Z1756,Z1756⟩,⟨(R u118 (R u113 Z2555 113) 118),Z7212,(R u118 (R u113 Z2555 113) 118),(R u118 (R u113 Z2555 113) 118)⟩⟩,⟨⟨Z272,Z3710,Z272,Z272⟩,⟨Z1161,(R (R Z5272 u32 32) u96 96),Z1161,Z1161⟩,⟨(R u118 Z1979 118),Z6574,(R u118 Z1979 118),(R u118 Z1979 118)⟩,⟨(R (R Z2836 u87 87) u120 120),(R Z7478 u104 104),(R (R Z2836 u87 87) u120 120),(R (R Z2836 u87 87) u120 120)⟩⟩,⟨⟨(R u65 Z434 65),Z4032,(R u65 Z434 65),(R u65 Z434 65)⟩,⟨(R Z1330 u28 28),(R (R (R Z5613 u32 32) u96 96) u120 120),(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u43 Z2222 43),Z6803,(R u43 Z2222 43),(R u43 Z2222 43)⟩,⟨(R u124 (R u92 Z3091 92) 124),(R Z7622 u104 104),(R u124 (R u92 Z3091 92) 124),(R u124 (R u92 Z3091 92) 124)⟩⟩,⟨⟨(R u16 Z683 16),(R Z4735 u84 84),(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1506,Z5972,Z1506,Z1506⟩,⟨(R u45 Z2338 45),Z6959,(R u45 Z2338 45),(R u45 Z2338 45)⟩,⟨Z3293,(R Z7807 u104 104),Z3293,Z3293⟩⟩⟩,⟨⟨⟨Z141,Z3553,Z141,Z141⟩,⟨Z1078,(R Z5094 u78 78),Z1078,Z1078⟩,⟨(R u107 Z1818 107),Z6366,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2617 113),Z7264,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨Z310,Z3763,Z310,Z310⟩,⟨Z1208,(R (R (R Z5363 u32 32) u84 84) u96 96),Z1208,Z1208⟩,⟨Z2041,Z6650,Z2041,Z2041⟩,⟨(R Z2864 u54 54),Z7507,(R Z2864 u54 54),(R Z2864 u54 54)⟩⟩,⟨⟨Z489,(R Z4172 u78 78),Z489,Z489⟩,⟨Z1352,(R (R Z5711 u32 32) u96 96),Z1352,Z1352⟩,⟨(R u107 Z2240 107),Z6826,(R u107 Z2240 107),(R u107 Z2240 107)⟩,⟨(R u109 Z3143 109),(R Z7661 u104 104),(R u109 Z3143 109),(R u109 Z3143 109)⟩⟩,⟨⟨(R u16 Z779 16),(R (R (R Z4816 u32 32) u87 87) u96 96),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1529,Z6042,Z1529,Z1529⟩,⟨(R u109 (R u107 Z2421 107) 109),Z7004,(R u109 (R u107 Z2421 107) 109),(R u109 (R u107 Z2421 107) 109)⟩,⟨Z3351,Z7852,Z3351,Z3351⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3451,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨Z905,(R Z4913 u78 78),Z905,Z905⟩,⟨Z1585,Z6134,Z1585,Z1585⟩,⟨(R u113 Z2507 113),Z7102,(R u113 Z2507 113),(R u113 Z2507 113)⟩⟩,⟨⟨(R Z193 u84 84),Z3603,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1124,(R (R (R (R Z5153 u32 32) u78 78) u96 96) u120 120),Z1124,Z1124⟩,⟨Z1879,Z6442,Z1879,Z1879⟩,⟨(R u113 Z2725 113),(R Z7417 u104 104),(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨Z357,Z3845,Z357,Z357⟩,⟨Z1276,(R (R Z5468 u32 32) u96 96),Z1276,Z1276⟩,⟨Z2066,Z6722,Z2066,Z2066⟩,⟨(R u124 Z2976 124),(R Z7554 u104 104),(R u124 Z2976 124),(R u124 Z2976 124)⟩⟩,⟨⟨(R u107 Z556 107),(R (R Z4474 u32 32) u96 96),(R u107 Z556 107),(R u107 Z556 107)⟩,⟨Z1400,(R (R (R Z5770 u32 32) u96 96) u120 120),Z1400,Z1400⟩,⟨(R u45 Z2300 45),(R Z6872 u104 104),(R u45 Z2300 45),(R u45 Z2300 45)⟩,⟨Z3200,Z7700,Z3200,Z3200⟩⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3496,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z960,(R (R Z5013 u32 32) u96 96),Z960,Z960⟩,⟨(R Z1621 u96 96),Z6222,(R Z1621 u96 96),(R Z1621 u96 96)⟩,⟨(R u49 Z2524 49),(R Z7160 u104 104),(R u49 Z2524 49),(R u49 Z2524 49)⟩⟩,⟨⟨Z247,Z3674,Z247,Z247⟩,⟨Z1149,(R (R (R Z5198 u32 32) u84 84) u96 96),Z1149,Z1149⟩,⟨Z1943,Z6498,Z1943,Z1943⟩,⟨Z2789,Z7454,Z2789,Z2789⟩⟩,⟨⟨Z380,Z3882,Z380,Z380⟩,⟨Z1307,(R (R (R Z5550 u32 32) u87 87) u96 96),Z1307,Z1307⟩,⟨Z2201,Z6785,Z2201,Z2201⟩,⟨(R u124 (R u107 Z3035 107) 124),Z7587,(R u124 (R u107 Z3035 107) 124),(R u124 (R u107 Z3035 107) 124)⟩⟩,⟨⟨(R u45 Z628 45),(R (R (R Z4576 u32 32) u96 96) u120 120),(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1489,Z5797,Z1489,Z1489⟩,⟨(R u109 Z2325 109),Z6934,(R u109 Z2325 109),(R u109 Z2325 109)⟩,⟨Z3252,(R Z7784 u104 104),Z3252,Z3252⟩⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3528,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨Z1008,(R (R Z5079 u78 78) u84 84),Z1008,Z1008⟩,⟨Z1771,Z6330,Z1771,Z1771⟩,⟨Z2575,Z7229,Z2575,Z2575⟩⟩,⟨⟨Z283,Z3716,Z283,Z283⟩,⟨Z1165,(R (R (R Z5317 u32 32) u84 84) u96 96),Z1165,Z1165⟩,⟨(R Z1991 u104 104),Z6590,(R Z1991 u104 104),(R Z1991 u104 104)⟩,⟨Z2846,Z7487,Z2846,Z2846⟩⟩,⟨⟨(R u65 Z449 65),(R (R Z4082 u32 32) u96 96),(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1336 92),(R (R Z5653 u32 32) u96 96),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u107 Z2226 107),Z6810,(R u107 Z2226 107),(R u107 Z2226 107)⟩,⟨(R u124 (R u92 Z3096 92) 124),Z7634,(R u124 (R u92 Z3096 92) 124),(R u124 (R u92 Z3096 92) 124)⟩⟩,⟨⟨Z724,(R Z4756 u78 78),Z724,Z724⟩,⟨Z1513,Z5986,Z1513,Z1513⟩,⟨(R u109 Z2358 109),Z6968,(R u109 Z2358 109),(R u109 Z2358 109)⟩,⟨Z3317,(R Z7820 u104 104),Z3317,Z3317⟩⟩⟩,⟨⟨⟨Z161,Z3563,Z161,Z161⟩,⟨Z1093,(R (R (R (R Z5105 u32 32) u78 78) u87 87) u96 96),Z1093,Z1093⟩,⟨Z1833,(R Z6378 u104 104),Z1833,Z1833⟩,⟨(R Z2650 u60 60),(R Z7281 u104 104),(R Z2650 u60 60),(R Z2650 u60 60)⟩⟩,⟨⟨Z330,Z3794,Z330,Z330⟩,⟨Z1217,(R (R (R Z5376 u32 32) u84 84) u96 96),Z1217,Z1217⟩,⟨(R Z2047 u104 104),(R Z6655 u104 104),(R Z2047 u104 104),(R Z2047 u104 104)⟩,⟨(R u49 Z2902 49),Z7513,(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨Z505,(R (R Z4214 u32 32) u96 96),Z505,Z505⟩,⟨Z1371,(R (R Z5716 u32 32) u96 96),Z1371,Z1371⟩,⟨(R u43 Z2244 43),Z6834,(R u43 Z2244 43),(R u43 Z2244 43)⟩,⟨(R u109 Z3151 109),(R Z7667 u104 104),(R u109 Z3151 109),(R u109 Z3151 109)⟩⟩,⟨⟨(R u16 Z786 16),(R (R Z4849 u32 32) u96 96),(R u16 Z786 16),(R u16 Z786 16)⟩,⟨Z1539,Z6052,Z1539,Z1539⟩,⟨(R u16 Z2455 16),Z7015,(R u16 Z2455 16),(R u16 Z2455 16)⟩,Z3359⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3456,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z926,(R Z4921 u84 84),Z926,Z926⟩,⟨Z1589,Z6158,Z1589,Z1589⟩,⟨(R u113 Z2511 113),(R Z7112 u104 104),(R u113 Z2511 113),(R u113 Z2511 113)⟩⟩,⟨⟨(R u1 Z200 1),Z3620,(R u1 Z200 1),(R u1 Z200 1)⟩,⟨(R u118 Z1128 118),(R Z5159 u78 78),(R u118 Z1128 118),(R u118 Z1128 118)⟩,⟨(R Z1886 u104 104),Z6460,(R Z1886 u104 104),(R Z1886 u104 104)⟩,⟨(R u118 Z2770 118),Z7425,(R u118 Z2770 118),(R u118 Z2770 118)⟩⟩,⟨⟨(R u16 Z361 16),Z3861,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨Z1283,(R Z5484 u120 120),Z1283,Z1283⟩,⟨Z2072,Z6736,Z2072,Z2072⟩,⟨(R u124 Z2985 124),Z7559,(R u124 Z2985 124),(R u124 Z2985 124)⟩⟩,⟨⟨Z565,(R (R Z4554 u32 32) u96 96),Z565,Z565⟩,⟨(R u124 (R u92 Z1449 92) 124),(R (R (R Z5775 u32 32) u96 96) u120 120),(R u124 (R u92 Z1449 92) 124),(R u124 (R u92 Z1449 92) 124)⟩,⟨(R u45 Z2311 45),Z6877,(R u45 Z2311 45),(R u45 Z2311 45)⟩,⟨Z3207,Z7711,Z3207,Z3207⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3505,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R (R Z985 u84 84) u87 87),(R (R (R Z5017 u32 32) u96 96) u120 120),(R (R Z985 u84 84) u87 87),(R (R Z985 u84 84) u87 87)⟩,⟨(R u49 (R u1 Z1688 1) 49),Z6294,(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u49 Z2531 49),(R Z7196 u104 104),(R u49 Z2531 49),(R u49 Z2531 49)⟩⟩,⟨⟨Z261,Z3682,Z261,Z261⟩,⟨Z1153,(R (R (R Z5225 u32 32) u87 87) u96 96),Z1153,Z1153⟩,⟨(R Z1964 u54 54),(R Z6510 u104 104),(R Z1964 u54 54),(R Z1964 u54 54)⟩,⟨Z2797,Z7459,Z2797,Z2797⟩⟩,⟨⟨(R Z400 u80 80),Z3886,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨Z1315,(R Z5576 u87 87),Z1315,Z1315⟩,⟨Z2205,Z6792,Z2205,Z2205⟩,⟨(R u107 Z3044 107),Z7602,(R u107 Z3044 107),(R u107 Z3044 107)⟩⟩,⟨⟨(R u109 Z660 109),(R (R Z4588 u32 32) u96 96),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1495,(R Z5839 u120 120),Z1495,Z1495⟩,⟨(R u45 Z2330 45),Z6941,(R u45 Z2330 45),(R u45 Z2330 45)⟩,⟨Z3262,Z7789,Z3262,Z3262⟩⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3539,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨Z1044,(R (R Z5083 u78 78) u84 84),Z1044,Z1044⟩,⟨Z1778,Z6344,Z1778,Z1778⟩,⟨(R u113 Z2602 113),Z7237,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨Z292,Z3735,Z292,Z292⟩,⟨Z1170,(R (R (R (R Z5330 u32 32) u84 84) u87 87) u96 96),Z1170,Z1170⟩,⟨Z2017,Z6598,Z2017,Z2017⟩,⟨Z2850,Z7492,Z2850,Z2850⟩⟩,⟨⟨Z472,(R Z4148 u78 78),Z472,Z472⟩,⟨Z1342,(R (R Z5666 u32 32) u96 96),Z1342,Z1342⟩,⟨(R u107 Z2232 107),Z6815,(R u107 Z2232 107),(R u107 Z2232 107)⟩,⟨Z3105,Z7652,Z3105,Z3105⟩⟩,⟨⟨Z764,(R (R Z4764 u78 78) u120 120),Z764,Z764⟩,⟨Z1517,(R Z6008 u104 104),Z1517,Z1517⟩,⟨(R Z2381 u78 78),(R Z6976 u104 104),(R Z2381 u78 78),(R Z2381 u78 78)⟩,⟨Z3321,Z7831,Z3321,Z3321⟩⟩⟩,⟨⟨⟨Z172,Z3575,Z172,Z172⟩,⟨Z1097,(R Z5116 u78 78),Z1097,Z1097⟩,⟨Z1850,Z6398,Z1850,Z1850⟩,⟨(R u124 Z2662 124),Z7292,(R u124 Z2662 124),(R u124 Z2662 124)⟩⟩,⟨⟨Z341,Z3818,Z341,Z341⟩,⟨Z1224,(R (R (R Z5381 u32 32) u84 84) u96 96),Z1224,Z1224⟩,⟨Z2052,(R Z6672 u104 104),Z2052,Z2052⟩,⟨(R u113 Z2937 113),Z7521,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨Z509,(R (R (R Z4274 u32 32) u84 84) u96 96),Z509,Z509⟩,⟨(R Z1383 u28 28),(R (R Z5756 u32 32) u96 96),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨(R u43 Z2251 43),Z6851,(R u43 Z2251 43),(R u43 Z2251 43)⟩,⟨Z3177,Z7672,Z3177,Z3177⟩⟩,⟨⟨(R u16 Z795 16),(R (R Z4862 u32 32) u96 96),(R u16 Z795 16),(R u16 Z795 16)⟩,⟨(R Z1545 u32 32),Z6066,(R Z1545 u32 32),(R Z1545 u32 32)⟩,⟨(R Z2484 u80 80),(R Z7022 u104 104),(R Z2484 u80 80),(R Z2484 u80 80)⟩,Z3376⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p35784 ok35784)
