import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1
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
private def s25386 : Store4 := (node (node (node (node (node (node (lf 90119) (lf 3359055) (lf 90119) (lf 90119)) (node (lf 125355399856260) (lf 12482723868) (lf 125355399856260) (lf 125355399856260)) (node (lf 8657575999) (lf 7674476113383164837896) (lf 8657575999) (lf 8657575999)) (node (lf 1892455) (lf 8781505954281794551846) (lf 1892455) (lf 1892455))) (node (node (lf 684626317392527492) (lf 109964249595932) (lf 684626317392527492) (lf 684626317392527492)) (node (lf 61027123585039) (lf 1135006070465789992) (lf 61027123585039) (lf 61027123585039)) (node (lf 15772262603) (lf 6124985642184786214924) (lf 15772262603) (lf 15772262603)) (node (lf 1144045712696787118) (lf 1098976173398392882) (lf 1144045712696787118) (lf 1144045712696787118))) (node (node (lf 26939175854093) (lf 6715398548333900709904) (lf 26939175854093) (lf 26939175854093)) (node (lf 64324987412501) (lf 7600896326860307644468) (lf 64324987412501) (lf 64324987412501)) (node (lf 114912724066449) (lf 8707908114877520871436) (lf 114912724066449) (lf 114912724066449)) (lf 16846315707)) (node (node (lf 12282159251) (lf 9371729699350954491928) (lf 12282159251) (lf 12282159251)) (node (lf 68723839311931) (lf 139651667968076) (lf 68723839311931) (lf 68723839311931)) (node (lf 1728667) (lf 6494001601647080685604) (lf 1728667) (lf 1728667)) (lf 3244301))) (node (node (node (lf 1597587) (lf 3391835) (lf 1597587) (lf 1597587)) (node (lf 57727112241161) (lf 17046683676) (lf 57727112241161) (lf 57727112241161)) (node (lf 97926681115941660810297348) (lf 8707601867903835865096) (lf 97926681115941660810297348) (lf 97926681115941660810297348)) (node (lf 128108541542600) (lf 8707664936990316838954) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 7453250302387237781643) (lf 12483584058) (lf 7453250302387237781643) (lf 7453250302387237781643)) (node (lf 131403384971407) (lf 1135019264605519912) (lf 131403384971407) (lf 131403384971407)) (node (lf 112713566560397) (lf 7674584201973245181964) (lf 112713566560397) (lf 112713566560397)) (node (lf 8657936433) (lf 1062963868517138492) (lf 8657936433) (lf 8657936433))) (node (node (lf 114908697059469) (lf 7379535378184181071888) (lf 114908697059469) (lf 114908697059469)) (node (lf 34638307680295) (lf 138550545711156) (lf 34638307680295) (lf 34638307680295)) (node (lf 102762974726246480931749908) (lf 6494019603950962294798) (lf 102762974726246480931749908) (lf 102762974726246480931749908)) (lf 141304224653533)) (node (node (lf 3959676955) (lf 105563317338136) (lf 3959676955) (lf 3959676955)) (node (lf 8389107741) (lf 950356287794053132) (lf 8389107741) (lf 8389107741)) (node (lf 16980353237) (lf 792723698397610020) (lf 16980353237) (lf 16980353237)) (lf 3227941))) (node (node (node (lf 13221568645) (lf 3309941) (lf 13221568645) (lf 13221568645)) (node (lf 4094042155) (lf 6715425577628246376478) (lf 4094042155) (lf 4094042155)) (node (lf 13490512007) (lf 792708305234821128) (lf 13490512007) (lf 13490512007)) (node (lf 1941613) (lf 8707908131370195288106) (lf 1941613) (lf 1941613))) (node (node (lf 1171471) (lf 17047249022) (lf 1171471) (lf 1171471)) (node (lf 401449) (lf 7084387489496965791790) (lf 401449) (lf 401449)) (node (lf 61028331806735) (lf 8560054939110678544396) (lf 61028331806735) (lf 61028331806735)) (node (lf 9224480056519836713138) (lf 8781713133058793504830) (lf 9224480056519836713138) (lf 9224480056519836713138))) (node (node (lf 10403094675) (lf 116557896908816) (lf 10403094675) (lf 10403094675)) (node (lf 12953510069) (lf 9371810782835944980538) (lf 12953510069) (lf 12953510069)) (node (lf 2023641) (lf 9002749779680795328532) (lf 2023641) (lf 2023641)) (lf 141304358985967)) (node (node (lf 4228112399) (lf 783713199668314140) (lf 4228112399) (lf 4228112399)) (node (lf 69823216705583) (lf 950356289807319082) (lf 69823216705583) (lf 69823216705583)) (node (lf 1892581) (lf 1062939679261163556) (lf 1892581) (lf 1892581)) (lf 3277107))) (node (node (node (lf 13355835527) (lf 3473791) (lf 13355835527) (lf 13355835527)) (node (lf 7315365925) (lf 9298023791147809767454) (lf 7315365925) (lf 7315365925)) (node (lf 114912455614601) (lf 8707800026287440527368) (lf 114912455614601) (lf 114912455614601)) (node (lf 7449960527) (lf 7674701315354766327856) (lf 7449960527) (lf 7449960527))) (node (node (lf 113810124972175) (lf 9663905808) (lf 113810124972175) (lf 113810124972175)) (node (lf 92487031319405306755432466) (lf 9298077843139431333934) (lf 92487031319405306755432466) (lf 92487031319405306755432466)) (node (lf 1712209) (lf 936825693676208140) (lf 1712209) (lf 1712209)) (node (lf 17114783987) (lf 9445831973799331790956) (lf 17114783987) (lf 17114783987))) (node (node (lf 117108257235077) (lf 7084261376612771282968) (lf 117108257235077) (lf 117108257235077)) (node (lf 94905178124558541550600218) (lf 9298077853035035983936) (lf 94905178124558541550600218) (lf 94905178124558541550600218)) (node (lf 1777865) (lf 9002812830075578630164) (lf 1777865) (lf 1777865)) (lf 141304359002305)) (node (node (lf 4362313745) (lf 837765192095219740) (lf 4362313745) (lf 4362313745)) (node (lf 140200686117039) (lf 129756532932668) (lf 140200686117039) (lf 140200686117039)) (node (lf 7047258181) (lf 9445831934216913190948) (lf 7047258181) (lf 7047258181)) (lf 3408193)))) (node (node (node (node (lf 1138821) (lf 3490127) (lf 1138821) (lf 1138821)) (node (lf 88859811084653856798556166) (lf 12885426204) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (node (lf 17248559295) (lf 639585917903945736) (lf 17248559295) (lf 17248559295)) (node (lf 16040927463) (lf 8781713119864653971494) (lf 16040927463) (lf 16040927463))) (node (node (lf 900803498022609030) (lf 810737553727979550) (lf 900803498022609030) (lf 900803498022609030)) (node (lf 105015240155307) (lf 900822184887795752) (lf 105015240155307) (lf 105015240155307)) (node (lf 42336231399437) (lf 666609714691473420) (lf 42336231399437) (lf 42336231399437)) (node (lf 7449976913) (lf 882809985133166652) (lf 7449976913) (lf 7449976913))) (node (node (lf 44531361898505) (lf 9297942718657935556624) (lf 44531361898505) (lf 44531361898505)) (node (lf 64324987297813) (lf 7527136372163099492404) (lf 64324987297813) (lf 64324987297813)) (node (lf 696403) (lf 9003074034455920082956) (lf 696403) (lf 696403)) (lf 70926889558125)) (node (node (lf 6715326495144419672198) (lf 7527082313574408159256) (lf 6715326495144419672198) (lf 6715326495144419672198)) (node (lf 4094124061) (lf 139651802185806) (lf 4094124061) (lf 4094124061)) (node (lf 1126020867216195738) (lf 8781397866791225835556) (lf 1126020867216195738) (lf 1126020867216195738)) (lf 3293455))) (node (node (node (lf 1409359877) (lf 3514795) (lf 1409359877) (lf 1409359877)) (node (lf 57727649128457) (lf 900806791724859422) (lf 57727649128457) (lf 57727649128457)) (node (lf 125907571875973) (lf 747672308961034248) (lf 125907571875973) (lf 125907571875973)) (node (lf 1925227) (lf 936842186350624810) (lf 1925227) (lf 1925227))) (node (node (lf 5167521805) (lf 13087801408) (lf 5167521805) (lf 5167521805)) (node (lf 7010555477762724118670) (lf 14227767336) (lf 7010555477762724118670) (lf 7010555477762724118670)) (node (lf 130306960662733) (lf 9002749775282748817420) (lf 130306960662733) (lf 130306960662733)) (node (lf 8657707057) (lf 1062977062656868412) (lf 8657707057) (lf 8657707057))) (node (node (lf 97316510998665) (lf 9371783738148436525072) (lf 97316510998665) (lf 97316510998665)) (node (lf 12819292339) (lf 105565330604086) (lf 12819292339) (lf 12819292339)) (node (lf 9003002018649834406036) (lf 792711603769704462) (lf 9003002018649834406036) (lf 9003002018649834406036)) (lf 1153060609606975708)) (node (node (lf 12550627475) (lf 9298059816646293913624) (lf 12550627475) (lf 12550627475)) (node (lf 35738356244511) (lf 116008006680590) (lf 35738356244511) (lf 35738356244511)) (node (lf 778271) (lf 8560081973902582349860) (lf 778271) (lf 778271)) (lf 3227943))) (node (node (node (lf 11074183301) (lf 3219847) (lf 11074183301) (lf 11074183301)) (node (lf 2885984269) (lf 7600869293167915466782) (lf 2885984269) (lf 2885984269)) (node (lf 1646665) (lf 8707655911099364409352) (lf 1646665) (lf 1646665)) (node (lf 1024109) (lf 8781713122063677227050) (lf 1024109) (lf 1024109))) (node (node (lf 43432789794827) (lf 6862873421732043227152) (lf 43432789794827) (lf 43432789794827)) (node (lf 3288670225) (lf 7822257252446690033710) (lf 3288670225) (lf 3288670225)) (node (lf 100949364644900102929432590) (lf 9445498654650347634700) (lf 100949364644900102929432590) (lf 100949364644900102929432590)) (node (lf 139104664576181) (lf 9445795923012080205892) (lf 139104664576181) (lf 139104664576181))) (node (node (lf 7748434236364146507923) (lf 711652306021744664) (lf 7748434236364146507923) (lf 7748434236364146507923)) (node (lf 12886393012) (lf 112162668904506) (lf 12886393012) (lf 12886393012)) (node (lf 1728663) (lf 6494019607249497178132) (lf 1728663) (lf 1728663)) (lf 140204578824383)) (node (node (lf 104464276209814) (lf 927828389891653660) (lf 104464276209814) (lf 104464276209814)) (node (lf 69823216672799) (lf 1044951123436044330) (lf 69823216672799) (lf 69823216672799)) (node (lf 1876131) (lf 7674701308757696561188) (lf 1876131) (lf 1876131)) (lf 3408183))) (node (node (node (lf 1122313) (lf 878307490117713936) (lf 1122313) (lf 1122313)) (node (lf 26941189349391) (lf 9298077834343338311710) (lf 26941189349391) (lf 26941189349391)) (node (lf 128106595131529) (lf 8781695088973470040072) (lf 128106595131529) (lf 128106595131529)) (node (lf 7449731119) (lf 8707800048277673082928) (lf 7449731119) (lf 7449731119))) (node (node (lf 113811198697611) (lf 6420178585559972954128) (lf 113811198697611) (lf 113811198697611)) (node (lf 133603213631667) (lf 9298086850338686091310) (lf 133603213631667) (lf 133603213631667)) (node (lf 44535523123217) (lf 1098955282677465100) (lf 44535523123217) (lf 44535523123217)) (lf 1144050111280365750)) (node (node (lf 954846693886673028) (lf 783709901133512728) (lf 954846693886673028) (lf 954846693886673028)) (node (lf 138001528610987) (lf 139650862661696) (lf 138001528610987) (lf 138001528610987)) (node (lf 1007709) (lf 1062930883168141332) (lf 1007709) (lf 1007709)) (lf 3162371)) (node (node (lf 352291) (lf 1135002771930857500) (lf 352291) (lf 352291)) (node (lf 140200551866551) (lf 134148203995196) (lf 140200551866551) (lf 140200551866551)) (node (lf 6778560549) (lf 7010528451209908797478) (lf 6778560549) (lf 6778560549)) (lf 3178821)))) (node (node (node (node (lf 1138823) (lf 3424597) (lf 1138823) (lf 1138823)) (node (lf 1035923583015338118) (lf 1144024264971190300) (lf 1035923583015338118) (lf 1035923583015338118)) (node (lf 565315) (lf 666607515668217864) (lf 565315) (lf 565315)) (node (lf 16040911015) (lf 7674638261661448142890) (lf 16040911015) (lf 16040911015))) (node (node (lf 9597722763) (lf 102265520603176) (lf 9597722763) (lf 9597722763)) (node (lf 97318524477583) (lf 1144016568389681192) (lf 97318524477583) (lf 97318524477583)) (node (lf 100344827939109294114947140) (lf 8707529812508821061644) (lf 100344827939109294114947140) (lf 100344827939109294114947140)) (node (lf 7449944113) (lf 1071961172301299772) (lf 7449944113) (lf 7449944113))) (node (node (lf 26939175837705) (lf 98965710602256) (lf 26939175837705) (lf 26939175837705)) (node (lf 16443154611) (lf 7527172400960118521908) (lf 16443154611) (lf 16443154611)) (node (lf 1728707) (lf 9002677718788222386190) (lf 1728707) (lf 1728707)) (lf 114852675792889672658419804)) (node (node (lf 10268893321) (lf 7822239225953552613400) (lf 10268893321) (lf 10268893321)) (node (lf 35738221977629) (lf 9372081013107238862932) (lf 35738221977629) (lf 35738221977629)) (node (lf 6241820701) (lf 765702100633337892) (lf 6241820701) (lf 6241820701)) (lf 3473693))) (node (node (node (lf 2483134469) (lf 3285391) (lf 2483134469) (lf 2483134469)) (node (lf 102816082649227) (lf 1134993975837786142) (lf 102816082649227) (lf 102816082649227)) (node (lf 7822338331541218279556) (lf 8781397851398063046664) (lf 7822338331541218279556) (lf 7822338331541218279556)) (node (lf 16846266603) (lf 1098971775351881770) (lf 16846266603) (lf 16846266603))) (node (node (lf 112709673787531) (lf 13825761358) (lf 112709673787531) (lf 112709673787531)) (node (lf 8781505959233624260750) (lf 1144052852273938472) (lf 8781505959233624260750) (lf 8781505959233624260750)) (node (lf 130306960629901) (lf 8560036924712169029644) (lf 130306960629901) (lf 130306960629901)) (node (lf 13577380159482652917808) (lf 1071986461069115452) (lf 13577380159482652917808) (lf 13577380159482652917808))) (node (node (lf 792713258540826760) (lf 9298023783451228373008) (lf 792713258540826760) (lf 792713258540826760)) (node (lf 12819292327) (lf 9371864823832450269238) (lf 12819292327) (lf 12819292327)) (node (lf 680007) (lf 7674701296663068655630) (lf 680007) (lf 680007)) (lf 2089087)) (node (node (lf 15944730714125) (lf 113259898847256) (lf 15944730714125) (lf 15944730714125)) (node (lf 69823350956087) (lf 1062965520469164052) (lf 69823350956087) (lf 69823350956087)) (node (lf 140752254075088) (lf 9445525689442251440164) (lf 140752254075088) (lf 140752254075088)) (lf 3260715))) (node (node (node (lf 1006706695) (lf 3441021) (lf 1006706695) (lf 1006706695)) (node (lf 7315218445) (lf 100066161770526) (lf 7315218445) (lf 7315218445)) (node (lf 57729796874249) (lf 1044909887320457224) (lf 57729796874249) (lf 57729796874249)) (node (lf 139104127590605) (lf 855780690384879664) (lf 139104127590605) (lf 139104127590605))) (node (node (lf 81605370723237347941498886) (lf 83572547584016) (lf 81605370723237347941498886) (lf 81605370723237347941498886)) (node (lf 11879694480) (lf 7600923345159537033262) (lf 11879694480) (lf 11879694480)) (node (lf 113813078204559) (lf 8560081960708442816524) (lf 113813078204559) (lf 113813078204559)) (node (lf 1135041812513980628) (lf 9445804936808404729936) (lf 1135041812513980628) (lf 1135041812513980628))) (node (node (lf 46732801155093) (lf 918817891967795224) (lf 46732801155093) (lf 46732801155093)) (node (lf 12886376600) (lf 113262180548666) (lf 12886376600) (lf 12886376600)) (node (lf 1108004269683425430) (lf 9002776801278559600660) (lf 1108004269683425430) (lf 1108004269683425430)) (lf 1153061708850118846)) (node (node (lf 2080612377) (lf 1144001175226662940) (lf 2080612377) (lf 2080612377)) (node (lf 106115691405495) (lf 1062965522348212272) (lf 106115691405495) (lf 106115691405495)) (node (lf 1892515) (lf 8781587017975575740452) (lf 1892515) (lf 1892515)) (lf 3440955))) (node (node (node (lf 40134926082057) (lf 107212584484888) (lf 40134926082057) (lf 40134926082057)) (node (lf 34637770743847) (lf 9371900839435329765406) (lf 34637770743847) (lf 34637770743847)) (node (lf 7969930299079227113608) (lf 9445831918823750402056) (lf 7969930299079227113608) (lf 7969930299079227113608)) (node (lf 131407411798191) (lf 9003056039848619868208) (lf 131407411798191) (lf 131407411798191))) (node (node (lf 6420178585566483398790) (lf 86871082516496) (lf 6420178585566483398790) (lf 6420178585566483398790)) (node (lf 8929061900174174208146) (lf 9371900848231422787630) (lf 8929061900174174208146) (lf 8929061900174174208146)) (node (lf 5436416017) (lf 8707718963693170966540) (lf 5436416017) (lf 5436416017)) (lf 8523833403)) (node (node (lf 954862087250813060) (lf 10200875032) (lf 954862087250813060) (lf 954862087250813060)) (node (lf 1126004372998078634) (lf 9371873840927309676616) (lf 1126004372998078634) (lf 1126004372998078634)) (node (lf 1007643) (lf 9002866873271107174420) (lf 1007643) (lf 1007643)) (lf 3293443)) (node (node (lf 1400995) (lf 12080021532) (lf 1400995) (lf 1400995)) (node (lf 105015642808479) (lf 1071972722945146948) (lf 105015642808479) (lf 105015642808479)) (node (lf 15638241445) (lf 882796790993616934) (lf 15638241445) (lf 15638241445)) (lf 3408201)))) (node (node (node (node (lf 1204363) (lf 3424599) (lf 1204363) (lf 1204363)) (node (lf 22542605918217) (lf 13825064988) (lf 22542605918217) (lf 22542605918217)) (node (lf 1613893) (lf 6493992579054663139336) (lf 1613893) (lf 1613893)) (node (lf 1908841) (lf 9445525692740786323498) (lf 1908841) (lf 1908841))) (node (node (lf 11476787339) (lf 12080930868) (lf 11476787339) (lf 11476787339)) (node (lf 105015105904807) (lf 13422362664) (lf 105015105904807) (lf 105015105904807)) (node (lf 100344827939107644646129676) (lf 6493992581253686394892) (lf 100344827939107644646129676) (lf 100344827939107644646129676)) (node (lf 8657936489) (lf 1062957271447273532) (lf 8657936489) (lf 8657936489))) (node (node (lf 44533509398537) (lf 7084369458605781860368) (lf 44533509398537) (lf 44533509398537)) (node (lf 16443154581) (lf 9298077846437966217268) (lf 16443154581) (lf 16443154581)) (node (lf 64327135043605) (lf 7674584203072756809742) (lf 64327135043605) (lf 64327135043605)) (lf 114852675792886373586534460)) (node (node (lf 972861642219094152) (lf 102264782405656) (lf 972861642219094152) (lf 972861642219094152)) (node (lf 68723839311901) (lf 950373879711924232) (lf 68723839311901) (lf 68723839311901)) (node (lf 1810645) (lf 8707628904894762926116) (lf 1810645) (lf 1810645)) (lf 3473695))) (node (node (node (lf 4630814725) (lf 3457393) (lf 4630814725) (lf 4630814725)) (node (lf 1053937981793255562) (lf 6862972508620426952734) (lf 1053937981793255562) (lf 1053937981793255562)) (node (lf 1630279) (lf 8560054936911655288840) (lf 1630279) (lf 1630279)) (node (lf 16040943819) (lf 8707718980185845383210) (lf 16040943819) (lf 16040943819))) (node (node (lf 918813498284261508) (lf 1144030862041055299) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 35737416622121) (lf 7600878309163263246382) (lf 35737416622121) (lf 35737416622121)) (node (lf 8707854109071898132620) (lf 765688906493804556) (lf 8707854109071898132620) (lf 8707854109071898132620)) (node (lf 16846332147) (lf 1153055653616320572) (lf 16846332147) (lf 16846332147))) (node (node (lf 936845489248239752) (lf 112159850332176) (lf 936845489248239752) (lf 936845489248239752)) (node (lf 135801968418983) (lf 138550679928886) (lf 135801968418983) (lf 135801968418983)) (node (lf 974871) (lf 6272631656766815633428) (lf 974871) (lf 974871)) (lf 115457138711704186097745982)) (node (node (lf 4093878285) (lf 9371900836136794882072) (lf 4093878285) (lf 4093878285)) (node (lf 34638576148527) (lf 116009483075620) (lf 34638576148527) (lf 34638576148527)) (node (lf 17181638864) (lf 855774093315112996) (lf 17181638864) (lf 17181638864)) (lf 3522863))) (node (node (node (lf 10134560903) (lf 3359103) (lf 10134560903) (lf 10134560903)) (node (lf 4094042125) (lf 9371783745845017919518) (lf 4094042125) (lf 4094042125)) (node (lf 99135754527527676485861384) (lf 7674701293364533772296) (lf 99135754527527676485861384) (lf 99135754527527676485861384)) (node (lf 138554371817676) (lf 1062946276330930224) (lf 138554371817676) (lf 138554371817676))) (node (node (lf 113809185431691) (lf 783705503086903312) (lf 113809185431691) (lf 113809185431691)) (node (lf 1466419) (lf 9298059828740921819182) (lf 1466419) (lf 1466419)) (node (lf 936862535504150670) (lf 9445525676248111906828) (lf 936862535504150670) (lf 936862535504150670)) (node (lf 9298262528114529304756) (lf 9003083092232709718120) (lf 9298262528114529304756) (lf 9298262528114529304756))) (node (node (lf 83418980840616371454885892) (lf 1143997876691763224) (lf 83418980840616371454885892) (lf 83418980840616371454885892)) (node (lf 33539064487979) (lf 138550948364346) (lf 33539064487979) (lf 33539064487979)) (node (lf 5973286937) (lf 8560081965106489327636) (lf 5973286937) (lf 5973286937)) (lf 70927023841345)) (node (node (lf 4362330137) (lf 116553870016540) (lf 4362330137) (lf 4362330137)) (node (lf 106115691372719) (lf 104459175182396) (lf 106115691372719) (lf 106115691372719)) (node (lf 1990851) (lf 9445777891021384646692) (lf 1990851) (lf 1990851)) (lf 3162431))) (node (node (node (lf 84122371432581) (lf 13087473688) (lf 84122371432581) (lf 84122371432581)) (node (lf 61026049810447) (lf 11677319208) (lf 61026049810447) (lf 61026049810447)) (node (lf 8560262142083443753096) (lf 639588116927201292) (lf 8560262142083443753096) (lf 8560262142083443753096)) (node (lf 140203773255855) (lf 855781789896507442) (lf 140203773255855) (lf 140203773255855))) (node (node (lf 7600842271574581174406) (lf 864770297587630096) (lf 7600842271574581174406) (lf 7600842271574581174406)) (node (lf 33538661834773) (lf 6863008549512073887796) (lf 33538661834773) (lf 33538661834773)) (node (lf 14027448521) (lf 9445615748240659480588) (lf 14027448521) (lf 14027448521)) (lf 16980598971)) (node (node (lf 10671562903) (lf 6715398552731947221016) (lf 10671562903) (lf 10671562903)) (node (lf 9224227823600260169882) (lf 139651399532616) (lf 9224227823600260169882) (lf 9224227823600260169882)) (node (lf 2056413) (lf 9003074038853966594068) (lf 2056413) (lf 2056413)) (lf 3227913)) (node (node (lf 88255274414891845003001860) (lf 1144014369366392860) (lf 88255274414891845003001860) (lf 88255274414891845003001860)) (node (lf 9371810785588751548590) (lf 6124949611188743929864) (lf 9371810785588751548590) (lf 9371810785588751548590)) (node (lf 16443547845) (lf 1071947978161750054) (lf 16443547845) (lf 16443547845)) (lf 3391821))))) (node (node (node (node (node (lf 548883) (lf 3408207) (lf 548883) (lf 548883)) (node (lf 1026919682161262724) (lf 1135009369000722460) (lf 1026919682161262724) (lf 1026919682161262724)) (node (lf 8657575997) (lf 8559919828922833928200) (lf 8657575997) (lf 8657575997)) (node (lf 7449944167) (lf 8707800042780114944038) (lf 7449944167) (lf 7449944167))) (node (node (lf 7379382255801213173892) (lf 1335324) (lf 7379382255801213173892) (lf 7379382255801213173892)) (node (lf 91277957943850287122169870) (lf 12214255656) (lf 91277957943850287122169870) (lf 91277957943850287122169870)) (node (lf 13758980235) (lf 6272559594774731063308) (lf 13758980235) (lf 13758980235)) (node (lf 1144045712428351662) (lf 1153019369732145202) (lf 1144045712428351662) (lf 1144045712428351662))) (node (node (lf 44531361898509) (lf 6862972500923845558288) (lf 44531361898509) (lf 44531361898509)) (node (lf 33538661720085) (lf 102266661453876) (lf 33538661720085) (lf 33538661720085)) (node (lf 14027432081) (lf 8781695091172493295628) (lf 14027432081) (lf 14027432081)) (lf 16846250171)) (node (node (lf 10671546503) (lf 6862999526919656341528) (lf 10671546503) (lf 10671546503)) (node (lf 4094124085) (lf 116562057658446) (lf 4094124085) (lf 4094124085)) (node (lf 2056395) (lf 747687702123823140) (lf 2056395) (lf 2056395)) (lf 3162383))) (node (node (node (lf 7158066364012550996100) (lf 3473755) (lf 7158066364012550996100) (lf 7158066364012550996100)) (node (lf 26940786647049) (lf 810734797835272222) (lf 26940786647049) (lf 26940786647049)) (node (lf 97926681115943859833552900) (lf 8781388844198808289288) (lf 97926681115943859833552900) (lf 97926681115943859833552900)) (node (lf 128108541542600) (lf 9002812842170206535722) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 1155085) (lf 13087752250) (lf 1155085) (lf 1155085)) (node (lf 131404458746023) (lf 954876376337989672) (lf 131404458746023) (lf 131404458746023)) (node (lf 130305886871693) (lf 8560027917512914272268) (lf 130305886871693) (lf 130305886871693)) (node (lf 8657903697) (lf 1071971067906097212) (lf 8657903697) (lf 8657903697))) (node (node (lf 97316511015049) (lf 7527109330774125920272) (lf 97316511015049) (lf 97316511015049)) (node (lf 11437260579116744491030) (lf 139650057355316) (lf 11437260579116744491030) (lf 11437260579116744491030)) (node (lf 134704470204565) (lf 765690006005432334) (lf 134704470204565) (lf 134704470204565)) (lf 139104664527069)) (node (node (lf 10671579283) (lf 9298023787849274884120) (lf 10671579283) (lf 10671579283)) (node (lf 1564735) (lf 116007872462860) (lf 1564735) (lf 1564735)) (node (lf 16980353229) (lf 7010555471708161441828) (lf 16980353229) (lf 16980353229)) (lf 3309861))) (node (node (node (lf 10000375941) (lf 3252619) (lf 10000375941) (lf 10000375941)) (node (lf 3288686605) (lf 6862999530218191224862) (lf 3288686605) (lf 3288686605)) (node (lf 15503843527) (lf 7010555456314998652936) (lf 15503843527) (lf 15503843527)) (node (lf 7315693645) (lf 8781695107665167712298) (lf 7315693645) (lf 7315693645))) (node (node (lf 25840603766799) (lf 684626310076760080) (lf 25840603766799) (lf 25840603766799)) (node (lf 532529) (lf 7379535394676855488558) (lf 532529) (lf 532529)) (node (lf 100949364644900102929465414) (lf 8707628891700623392780) (lf 100949364644900102929465414) (lf 100949364644900102929465414)) (node (lf 2007157) (lf 8560226106682844512324) (lf 2007157) (lf 2007157))) (node (node (lf 12013707411) (lf 138548129792016) (lf 12013707411) (lf 12013707411)) (node (lf 12282405017) (lf 7822320309438543102010) (lf 12282405017) (lf 12282405017)) (node (lf 1777815) (lf 9445471637450629873684) (lf 1777815) (lf 1777815)) (lf 141304358985919)) (node (node (lf 86441664369572064459407374) (lf 864777994168942620) (lf 86441664369572064459407374) (lf 86441664369572064459407374)) (node (lf 69823216705567) (lf 950357389318963242) (lf 69823216705567) (lf 69823216705567)) (node (lf 1925349) (lf 1071946878650122276) (lf 1925349) (lf 1925349)) (lf 3309875))) (node (node (node (lf 11208417415) (lf 3506559) (lf 11208417415) (lf 11208417415)) (node (lf 7315169293) (lf 9371810767442782191646) (lf 7315169293) (lf 7315169293)) (node (lf 128107132035269) (lf 8781587002582412951560) (lf 128107132035269) (lf 128107132035269)) (node (lf 7449927759) (lf 8560145030894435418160) (lf 7449927759) (lf 7449927759))) (node (node (lf 113811198713999) (lf 1134986279256293392) (lf 113811198713999) (lf 113811198713999)) (node (lf 102816619602099) (lf 9371864819434403758126) (lf 102816619602099) (lf 102816619602099)) (node (lf 44535523156041) (lf 1044912086343712780) (lf 44535523156041) (lf 44535523156041)) (node (lf 16577880247) (lf 9445831974898843418734) (lf 16577880247) (lf 16577880247))) (node (node (lf 117110136316053) (lf 7822131139562495524888) (lf 117110136316053) (lf 117110136316053)) (node (lf 94905178115550791936065562) (lf 113262583201856) (lf 94905178115550791936065562) (lf 94905178115550791936065562)) (node (lf 1777817) (lf 9445534687845413175316) (lf 1777817) (lf 1777817)) (lf 17249067201)) (node (node (lf 4362280977) (lf 864786790262095900) (lf 4362280977) (lf 4362280977)) (node (lf 140200686117023) (lf 130856044576828) (lf 140200686117023) (lf 140200686117023)) (node (lf 7047258149) (lf 6494019617145101828134) (lf 7047258149) (lf 7047258149)) (lf 3506497)))) (node (node (node (node (lf 1204357) (lf 3539279) (lf 1204357) (lf 1204357)) (node (lf 88859811120685952352403462) (lf 1135012667535654940) (lf 88859811120685952352403462) (lf 88859811120685952352403462)) (node (lf 141300197744817) (lf 7674485120582419595272) (lf 141300197744817) (lf 141300197744817)) (node (lf 15638257863) (lf 792726996932493354) (lf 15638257863) (lf 15638257863))) (node (node (lf 900803498022609028) (lf 878307491057238046) (lf 900803498022609028) (lf 900803498022609028)) (node (lf 97318524510351) (lf 927843783054671912) (lf 97318524510351) (lf 97318524510351)) (node (lf 59928551710733) (lf 7010429357724455305228) (lf 59928551710733) (lf 59928551710733)) (node (lf 7449976881) (lf 936853181466918972) (lf 7449976881) (lf 7449976881))) (node (node (lf 3288473615) (lf 9371729694952907980816) (lf 3288473615) (lf 3288473615)) (node (lf 11363716799950764785684) (lf 7600923348458071916596) (lf 11363716799950764785684) (lf 11363716799950764785684)) (node (lf 942163) (lf 9445795892225754628108) (lf 942163) (lf 942163)) (lf 70926889558077)) (node (node (lf 1253401) (lf 98966247473176) (lf 1253401) (lf 1253401)) (node (lf 8389107771) (lf 9372081009808703979598) (lf 8389107771) (lf 8389107771)) (node (lf 1810525) (lf 9445480653445977653284) (lf 1810525) (lf 1810525)) (lf 3178773))) (node (node (node (lf 2483101701) (lf 3162467) (lf 2483101701) (lf 2483101701)) (node (lf 1400875) (lf 918821190502776862) (lf 1400875) (lf 1400875)) (node (lf 125908377247941) (lf 7674593206973476683784) (lf 125908377247941) (lf 125908377247941)) (node (lf 7449976939) (lf 1044928579018129450) (lf 7449976939) (lf 7449976939))) (node (node (lf 42333143932933) (lf 13423108168) (lf 42333143932933) (lf 42333143932933)) (node (lf 8781505959783715651750) (lf 1144030862041055272) (lf 8781505959783715651750) (lf 8781505959783715651750)) (node (lf 130306155323533) (lf 9445471633052583362572) (lf 130306155323533) (lf 130306155323533)) (node (lf 13577380159482921549904) (lf 1071984262045827132) (lf 13577380159482921549904) (lf 13577380159482921549904))) (node (node (lf 114908697043081) (lf 7527136352371890192400) (lf 114908697043081) (lf 114908697043081)) (node (lf 12282388647) (lf 109963377180726) (lf 12282388647) (lf 12282388647)) (node (lf 9002984002601856041108) (lf 801718803024461838) (lf 9002984002601856041108) (lf 9002984002601856041108)) (lf 1153060609606910172)) (node (node (lf 12550627467) (lf 112160387203096) (lf 12550627467) (lf 12550627467)) (node (lf 69823350956091) (lf 950352989795991572) (lf 69823350956091) (lf 69823350956091)) (node (lf 14832836817) (lf 8707655926492527198244) (lf 14832836817) (lf 14832836817)) (lf 3260711))) (node (node (node (lf 13221666949) (lf 3375485) (lf 13221666949) (lf 13221666949)) (node (lf 7315218469) (lf 98966650126366) (lf 7315218469) (lf 7315218469)) (node (lf 57729796874309) (lf 9002803816279254106120) (lf 57729796874309) (lf 57729796874309)) (node (lf 893005) (lf 9445795908718429044778) (lf 893005) (lf 893005))) (node (node (lf 43432789794823) (lf 7084234350616960499728) (lf 43432789794823) (lf 43432789794823)) (node (lf 4362477585) (lf 102266258800686) (lf 4362477585) (lf 4362477585)) (node (lf 114912858300559) (lf 792710504258076684) (lf 114912858300559) (lf 114912858300559)) (node (lf 139104664461493) (lf 8707908152260916215888) (lf 139104664461493) (lf 139104664461493))) (node (node (lf 1220629) (lf 83565568294936) (lf 1220629) (lf 1220629)) (node (lf 105565331554456) (lf 9298077849736501100602) (lf 105565331554456) (lf 105565331554456)) (node (lf 2023623) (lf 6567806583544469602324) (lf 2023623) (lf 2023623)) (lf 1153061709118619886)) (node (node (lf 104464276209806) (lf 954849988058529820) (lf 104464276209806) (lf 104464276209806)) (node (lf 69823216607263) (lf 1062965521945559082) (lf 69823216607263) (lf 69823216607263)) (node (lf 1925351) (lf 8707718976887310499876) (lf 1925351) (lf 1925351)) (lf 3424567))) (node (node (node (lf 22541666230281) (lf 918841536031588368) (lf 22541666230281) (lf 22541666230281)) (node (lf 26941189316623) (lf 9371864810638310735902) (lf 26941189316623) (lf 26941189316623)) (node (lf 128107668971721) (lf 8781713103371979554824) (lf 128107668971721) (lf 128107668971721)) (node (lf 69826438094895) (lf 8781587024572645507120) (lf 69826438094895) (lf 69826438094895))) (node (node (lf 96217938911367) (lf 6641539514444890226704) (lf 96217938911367) (lf 96217938911367)) (node (lf 6863008549520194945170) (lf 9371873826633658515502) (lf 6863008549520194945170) (lf 6863008549520194945170)) (node (lf 5436465169) (lf 1152998479011217420) (lf 5436465169) (lf 5436465169)) (lf 2056315)) (node (node (lf 954862087250813074) (lf 810731499300388888) (lf 954862087250813074) (lf 954862087250813074)) (node (lf 102816351084699) (lf 112163608428616) (lf 102816351084699) (lf 102816351084699)) (node (lf 680011) (lf 1071938082557100052) (lf 680011) (lf 680011)) (lf 3187075)) (node (node (lf 417827) (lf 1144009971319816220) (lf 417827) (lf 417827)) (node (lf 105015911243935) (lf 140746078969916) (lf 105015911243935) (lf 105015911243935)) (node (lf 15906709733) (lf 792724797909237798) (lf 15906709733) (lf 15906709733)) (lf 3195205)))) (node (node (node (node (lf 1204359) (lf 3473749) (lf 1204359) (lf 1204359)) (node (lf 1035927981061849222) (lf 13690830876) (lf 1035927981061849222) (lf 1035927981061849222)) (node (lf 1614019) (lf 7674512142180183867400) (lf 1614019) (lf 1614019)) (node (lf 16577781927) (lf 8560081977201117233194) (lf 16577781927) (lf 16577781927))) (node (node (lf 10403029131) (lf 1335336) (lf 10403029131) (lf 10403029131)) (node (lf 131403519221927) (lf 12885426216) (lf 131403519221927) (lf 131403519221927)) (node (lf 100344237589254090412032012) (lf 9002677717688710758412) (lf 100344237589254090412032012) (lf 100344237589254090412032012)) (node (lf 8657952849) (lf 1098982770468175932) (lf 8657952849) (lf 8657952849))) (node (node (lf 5435957261) (lf 9297969740255699828752) (lf 5435957261) (lf 5435957261)) (node (lf 134702322573477) (lf 109963242962996) (lf 134702322573477) (lf 134702322573477)) (node (lf 1990867) (lf 6272631653468280750094) (lf 1990867) (lf 1990867)) (lf 114852675792889672658419772)) (node (node (lf 10268876937) (lf 100065759117336) (lf 10268876937) (lf 10268876937)) (node (lf 68723839311925) (lf 139654889193596) (lf 68723839311925) (lf 68723839311925)) (node (lf 8389369933) (lf 7010528450110397169700) (lf 8389369933) (lf 8389369933)) (lf 3490077))) (node (node (node (lf 4630618117) (lf 3375473) (lf 4630618117) (lf 4630618117)) (node (lf 129205167055019) (lf 1144001175226744862) (lf 129205167055019) (lf 129205167055019)) (node (lf 8412634141899923931268) (lf 6494019600652427411464) (lf 8412634141899923931268) (lf 8412634141899923931268)) (node (lf 15906726091) (lf 1153014971685634090) (lf 15906726091) (lf 15906726091))) (node (node (lf 112709673787525) (lf 13826023502) (lf 112709673787525) (lf 112709673787525)) (node (lf 1450033) (lf 98967723868206) (lf 1450033) (lf 1450033)) (node (lf 8707854109071898132676) (lf 9445480640251838119948) (lf 8707854109071898132676) (lf 8707854109071898132676)) (node (lf 13577380158383141290032) (lf 1099008059235991612) (lf 13577380158383141290032) (lf 13577380158383141290032))) (node (node (lf 936828446616682632) (lf 7822320286348798918672) (lf 936828446616682632) (lf 936828446616682632)) (node (lf 16577454263) (lf 7822347328837284118582) (lf 16577454263) (lf 16577454263)) (node (lf 974931) (lf 8707800029585975410702) (lf 974931) (lf 974931)) (lf 70927023726655)) (node (node (lf 33537051025421) (lf 9298086838244058185752) (lf 33537051025421) (lf 33537051025421)) (node (lf 35738356146207) (lf 1071972719723921428) (lf 35738356146207) (lf 35738356146207)) (node (lf 14765719760) (lf 801730897652367396) (lf 14765719760) (lf 14765719760)) (lf 3309867))) (node (node (node (lf 2617319431) (lf 3473789) (lf 2617319431) (lf 2617319431)) (node (lf 4094042149) (lf 7822257243650597011486) (lf 4094042149) (lf 4094042149)) (node (lf 99135754527527676485877828) (lf 1062924286098374664) (lf 99135754527527676485877828) (lf 99135754527527676485877828)) (node (lf 1135037413930598604) (lf 882802288551755824) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 81605370723245044590043146) (lf 9297843639466133225488) (lf 81605370723245044590043146) (lf 81605370723245044590043146)) (node (lf 105564995960976) (lf 105564793733166) (lf 105564995960976) (lf 105564995960976)) (node (lf 131405532717199) (lf 8707655913298387664908) (lf 131405532717199) (lf 131405532717199)) (node (lf 1135041812513980596) (lf 8781713156148537688168) (lf 1135041812513980596) (lf 1135041812513980596))) (node (node (lf 46732801187861) (lf 954846689523630104) (lf 46732801187861) (lf 46732801187861)) (node (lf 1531963) (lf 116560715481146) (lf 1531963) (lf 1531963)) (node (lf 1777753) (lf 9445498659048394145812) (lf 1777753) (lf 1777753)) (lf 1148555360443678910)) (node (node (lf 2080612369) (lf 98959536488476) (lf 2080612369) (lf 2080612369)) (node (lf 106115691405487) (lf 97862105399346) (lf 106115691405487) (lf 106115691405487)) (node (lf 1990891) (lf 9445669804630327558180) (lf 1990891) (lf 1990891)) (lf 3473723))) (node (node (node (lf 79790579942186610048679940) (lf 810737553325326360) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (node (lf 25841409253391) (lf 138549069316126) (lf 25841409253391) (lf 25841409253391)) (node (lf 8560226109437932765320) (lf 6051171644292049518604) (lf 8560226109437932765320) (lf 8560226109437932765320)) (node (lf 140203773452495) (lf 9445777897618454413360) (lf 140203773452495) (lf 140203773452495))) (node (node (lf 7600770206283894702214) (lf 9297870661063897497616) (lf 7600770206283894702214) (lf 7600770206283894702214)) (node (lf 8929061901273685835922) (lf 138550143057966) (lf 8929061901273685835922) (lf 8929061901273685835922)) (node (lf 114912858317001) (lf 9002866868873060663308) (lf 114912858317001) (lf 114912858317001)) (lf 17114833147)) (node (node (lf 3691192343) (lf 1134990677302902808) (lf 3691192343) (lf 3691192343)) (node (lf 1126004372998078618) (lf 116561655005256) (lf 1126004372998078618) (lf 1126004372998078618)) (node (lf 104576584825608356753915930) (lf 8781587009179482718228) (lf 104576584825608356753915930) (lf 104576584825608356753915930)) (lf 3318163)) (node (node (lf 1466531) (lf 837769590141796380) (lf 1466531) (lf 1466531)) (node (lf 140200551833775) (lf 1099008065611399276) (lf 140200551833775) (lf 140200551833775)) (node (lf 16443613413) (lf 936839987327369254) (lf 16443613413) (lf 16443613413)) (lf 3424585)))) (node (node (node (node (lf 1335435) (lf 3473751) (lf 1335435) (lf 1335435)) (node (lf 57727112241189) (lf 1144027563506122780) (lf 57727112241189) (lf 57727112241189)) (node (lf 46734412161093) (lf 738665109706276872) (lf 46734412161093) (lf 46734412161093)) (node (lf 7047028777) (lf 801734196187250730) (lf 7047028777) (lf 7047028777))) (node (node (lf 13624270987) (lf 13087703092) (lf 13624270987) (lf 13624270987)) (node (lf 96218744414351) (lf 1135017065582231592) (lf 96218744414351) (lf 96218744414351)) (node (lf 100344827939109294114897932) (lf 6567779557548658819084) (lf 100344827939109294114897932) (lf 100344827939109294114897932)) (node (lf 7315726417) (lf 1071964470836232252) (lf 7315726417) (lf 7315726417))) (node (node (lf 5436219409) (lf 7600878292670588829712) (lf 5436219409) (lf 5436219409)) (node (lf 134702322458773) (lf 113261777895476) (lf 134702322458773) (lf 134702322458773)) (node (lf 102762974726248130400632900) (lf 8707601871202370748430) (lf 102762974726248130400632900) (lf 102762974726248130400632900)) (lf 141304224768237)) (node (node (lf 1269787) (lf 9297996766251510611992) (lf 1269787) (lf 1269787)) (node (lf 4094074909) (lf 950337596096102412) (lf 4094074909) (lf 4094074909)) (node (lf 1810637) (lf 8781415881189735350308) (lf 1810637) (lf 1810637)) (lf 3490079))) (node (node (node (lf 9463472261) (lf 3482023) (lf 9463472261) (lf 9463472261)) (node (lf 1053944578863022218) (lf 7084333437505344225310) (lf 1053944578863022218) (lf 1053944578863022218)) (node (lf 5302198343) (lf 8707628889501600137224) (lf 5302198343) (lf 5302198343)) (node (lf 16040943787) (lf 9002866885365735079978) (lf 16040943787) (lf 16040943787))) (node (node (lf 112159850864778) (lf 16912769148) (lf 112159850864778) (lf 112159850864778)) (node (lf 3288719401) (lf 7822239238048180518958) (lf 3288719401) (lf 3288719401)) (node (lf 8707854107422429315212) (lf 7010528436916257636364) (lf 8707854107422429315212) (lf 8707854107422429315212)) (node (lf 16443662515) (lf 7674728344649111994430) (lf 16443662515) (lf 16443662515))) (node (node (lf 1204243) (lf 9298077826646756917264) (lf 1204243) (lf 1204243)) (node (lf 105015642742935) (lf 139650191573046) (lf 105015642742935) (lf 105015642742935)) (node (lf 103367511432038938879508502) (lf 6493992585651732906004) (lf 103367511432038938879508502) (lf 103367511432038938879508502)) (lf 115457138711701987074490430)) (node (node (lf 33537050976269) (lf 138548666662936) (lf 33537050976269) (lf 33537050976269)) (node (lf 34638576148511) (lf 1062965521542905892) (lf 34638576148511) (lf 34638576148511)) (node (lf 843877) (lf 882795691481989156) (lf 843877) (lf 843877)) (lf 3162419))) (node (node (node (lf 11208302727) (lf 3383707) (lf 11208302727) (lf 11208302727)) (node (lf 7315365937) (lf 7379562407478526738462) (lf 7315365937) (lf 7315365937)) (node (lf 128106595147973) (lf 8707718961494147710984) (lf 128106595147973) (lf 128106595147973)) (node (lf 1135037413930598604) (lf 1071953475719888944) (lf 1135037413930598604) (lf 1135037413930598604))) (node (node (lf 87420906365063) (lf 837748699420655632) (lf 87420906365063) (lf 87420906365063)) (node (lf 32439284441139) (lf 9371846805035894243374) (lf 32439284441139) (lf 32439284441139)) (node (lf 1071971074416656526) (lf 801717703512834060) (lf 1071971074416656526) (lf 1071971074416656526)) (node (lf 1135041811574325428) (lf 9445831971600308535400) (lf 1135041811574325428) (lf 1135041811574325428))) (node (node (lf 99516071190675) (lf 711652306692849688) (lf 99516071190675) (lf 99516071190675)) (node (lf 33539064487963) (lf 139650460008506) (lf 33539064487963) (lf 33539064487963)) (node (lf 1777877) (lf 8707655917696434176020) (lf 1777877) (lf 1777877)) (lf 8658083905)) (node (node (lf 4362330129) (lf 327708) (lf 4362330129) (lf 4362330129)) (node (lf 106115691372703) (lf 116011227922492) (lf 106115691372703) (lf 106115691372703)) (node (lf 1990819) (lf 8781713118765142343716) (lf 1990819) (lf 1990819)) (lf 3244351))) (node (node (node (lf 110510650499205) (lf 107212987154460) (lf 110510650499205) (lf 110510650499205)) (node (lf 34637770711055) (lf 1135002771930857512) (lf 34637770711055) (lf 34637770711055)) (node (lf 1663051) (lf 8559928838321111941132) (lf 1663051) (lf 1663051)) (node (lf 1144045712696983758) (lf 882803388063383602) (lf 1144045712696983758) (lf 1144045712696983758))) (node (node (lf 1187857) (lf 954842291477217296) (lf 1187857) (lf 1187857)) (node (lf 64325524299827) (lf 7600878312461798129716) (lf 64325524299827) (lf 64325524299827)) (node (lf 114912858284177) (lf 8560226075896518934540) (lf 114912858284177) (lf 114912858284177)) (lf 17114816755)) (node (node (lf 10268893319) (lf 6862972505321892069400) (lf 10268893319) (lf 10268893319)) (node (lf 35738222026805) (lf 113263388508236) (lf 35738222026805) (lf 35738222026805)) (node (lf 1810587) (lf 9445795896623801139220) (lf 1810587) (lf 1810587)) (lf 3293449)) (node (node (lf 125906229436549) (lf 864793387331960860) (lf 125906229436549) (lf 125906229436549)) (node (lf 1581121) (lf 6493884492663606050824) (lf 1581121) (lf 1581121)) (node (lf 16443547813) (lf 1098969576328626214) (lf 16443547813) (lf 16443547813)) (lf 3440973))))) (node (node (node (node (node (lf 77978150488493595035746308) (lf 3440975) (lf 77978150488493595035746308) (lf 77978150488493595035746308)) (node (lf 30239724216359) (lf 1144016568389681180) (lf 30239724216359) (lf 30239724216359)) (node (lf 11806492703664705601584) (lf 9002641686692668473352) (lf 11806492703664705601584) (lf 11806492703664705601584)) (node (lf 7047274535) (lf 8707908129171172032550) (lf 7047274535) (lf 7047274535))) (node (node (lf 900799099506311300) (lf 1597468) (lf 900799099506311300) (lf 900799099506311300)) (node (lf 91277957943850287122137102) (lf 1135007169977434152) (lf 91277957943850287122137102) (lf 91277957943850287122137102)) (node (lf 8634004080183119200394) (lf 6493920523659648335884) (lf 8634004080183119200394) (lf 8634004080183119200394)) (node (lf 7449976937) (lf 8707718984583891894322) (lf 7449976937) (lf 7449976937))) (node (node (lf 1140973577) (lf 7084333429808762830864) (lf 1140973577) (lf 1140973577)) (node (lf 64325524299813) (lf 9297996781644673400884) (lf 64325524299813) (lf 64325524299813)) (node (lf 14027399313) (lf 9445777877827245113356) (lf 14027399313) (lf 14027399313)) (lf 9372081034555501134010)) (node (node (lf 12282224791) (lf 7084360455804573614104) (lf 12282224791) (lf 12282224791)) (node (lf 33539064504349) (lf 9371900865823608832078) (lf 33539064504349) (lf 33539064504349)) (node (lf 1663131) (lf 7674593222366639472676) (lf 1663131) (lf 1663131)) (lf 3211535))) (node (node (node (lf 1089541) (lf 3490139) (lf 1089541) (lf 1089541)) (node (lf 57727649128485) (lf 837756396002148382) (lf 57727649128485) (lf 57727649128485)) (node (lf 117111747322053) (lf 9445471630853560107016) (lf 117111747322053) (lf 117111747322053)) (node (lf 15638249672) (lf 855777391849996330) (lf 15638249672) (lf 15638249672))) (node (node (lf 1946296333) (lf 1144016570873266234) (lf 1946296333) (lf 1946296333)) (node (lf 131403384938639) (lf 13825065000) (lf 131403384938639) (lf 131403384938639)) (node (lf 130306155323589) (lf 8707601870102859120652) (lf 130306155323589) (lf 130306155323589)) (node (lf 8657903665) (lf 1098992666072973372) (lf 8657903665) (lf 8657903665))) (node (node (lf 114908697059465) (lf 7600896307069098344464) (lf 114908697059465) (lf 114908697059465)) (node (lf 11437512784544503578662) (lf 7822257256844736544822) (lf 11437512784544503578662) (lf 11437512784544503578662)) (node (lf 9003002018649834406084) (lf 8707628892800135020558) (lf 9003002018649834406084) (lf 9003002018649834406084)) (lf 9445872513900345131228)) (node (node (lf 10671579275) (lf 7822320290746845429784) (lf 10671579275) (lf 10671579275)) (node (lf 35738356244535) (lf 1071933684510777356) (lf 35738356244535) (lf 35738356244535)) (node (lf 778319) (lf 7231916400593078714404) (lf 778319) (lf 778319)) (lf 3162407))) (node (node (node (lf 11074117765) (lf 3449251) (lf 11074117765) (lf 11074117765)) (node (lf 7315267627) (lf 7084360459103108497438) (lf 7315267627) (lf 7315267627)) (node (lf 13893165191) (lf 7674638242969750470664) (lf 13893165191) (lf 13893165191)) (node (lf 893029) (lf 9003056036550084984874) (lf 893029) (lf 893029))) (node (node (lf 43432789811215) (lf 684626310882066448) (lf 43432789811215) (lf 43432789811215)) (node (lf 401425) (lf 7527109347266800336942) (lf 401425) (lf 401425)) (node (lf 100948774286038799349235726) (lf 8781415867995595816972) (lf 100948774286038799349235726) (lf 100948774286038799349235726)) (node (lf 68727329169461) (lf 8707908145663846449220) (lf 68727329169461) (lf 68727329169461))) (node (node (lf 12013723795) (lf 139647641436176) (lf 12013723795) (lf 12013723795)) (node (lf 12953510041) (lf 109963645616186) (lf 12953510041) (lf 12953510041)) (node (lf 1728711) (lf 6494001592850987663380) (lf 1728711) (lf 1728711)) (lf 141304358953199)) (node (node (lf 105014032031887) (lf 900806791724777500) (lf 105014032031887) (lf 105014032031887)) (node (lf 34638307647519) (lf 116009885728810) (lf 34638307647519) (lf 34638307647519)) (node (lf 1990885) (lf 1098968476816998436) (lf 1990885) (lf 1990885)) (lf 3424565))) (node (node (node (lf 13356032135) (lf 107212047613968) (lf 13356032135) (lf 13356032135)) (node (lf 7315365901) (lf 109961766567966) (lf 7315365901) (lf 7315365901)) (node (lf 114912455598217) (lf 9002947931467330224136) (lf 114912455598217) (lf 114912455598217)) (node (lf 8523735119) (lf 8781505959779352690736) (lf 8523735119) (lf 8523735119))) (node (node (lf 96217938911371) (lf 1143993478645252112) (lf 96217938911371) (lf 96217938911371)) (node (lf 102816485367955) (lf 7822347324439237607470) (lf 102816485367955) (lf 102816485367955)) (node (lf 5436465229) (lf 1062926485121630220) (lf 5436465229) (lf 5436465229)) (lf 17114783975)) (node (node (lf 117110136283269) (lf 86871619387416) (lf 117110136283269) (lf 117110136283269)) (node (lf 105015911276699) (lf 116561118134336) (lf 105015911276699) (lf 105015911276699)) (node (lf 14564270233) (lf 855765297222090772) (lf 14564270233) (lf 14564270233)) (lf 17249050817)) (node (node (lf 303139) (lf 927837185984806940) (lf 303139) (lf 303139)) (node (lf 105015911309487) (lf 134148203896892) (lf 105015911309487) (lf 105015911309487)) (node (lf 7852564549) (lf 6567806593440074252326) (lf 7852564549) (lf 7852564549)) (lf 3522881)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (node (lf 819750800901554310) (lf 1144019866924613660) (lf 819750800901554310) (lf 819750800901554310)) (node (lf 17248559281) (lf 8707502788712033533960) (lf 17248559281) (lf 17248559281)) (node (lf 15638257831) (lf 7010555475006696325162) (lf 15638257831) (lf 15638257831))) (node (node (lf 1006739467) (lf 13087522846) (lf 1006739467) (lf 1006739467)) (node (lf 131403519221931) (lf 12482723880) (lf 131403519221931) (lf 131403519221931)) (node (lf 44535388872717) (lf 7231790286609372577804) (lf 44535388872717) (lf 44535388872717)) (node (lf 8657952873) (lf 1044939574134423612) (lf 8657952873) (lf 8657952873))) (node (node (lf 44533509398543) (lf 7527082309176361648144) (lf 44533509398543) (lf 44533509398543)) (node (lf 12148170917) (lf 7822284277342989189172) (lf 12148170917) (lf 12148170917)) (node (lf 679955) (lf 9445831921022773657612) (lf 679955) (lf 679955)) (lf 70926889492541)) (node (node (lf 1677893641) (lf 9297969744653746339864) (lf 1677893641) (lf 1677893641)) (node (lf 68723570860061) (lf 138552693194836) (lf 68723570860061) (lf 68723570860061)) (node (lf 6241820749) (lf 6494019616045590200356) (lf 6241820749) (lf 6241820749)) (lf 3293461))) (node (node (node (lf 4630585349) (lf 3228003) (lf 4630585349) (lf 4630585349)) (node (lf 3959808043) (lf 927828389891735582) (lf 3959808043) (lf 3959808043)) (node (lf 117111747289221) (lf 8560036922513145774088) (lf 117111747289221) (lf 117111747289221)) (node (lf 7449960491) (lf 1062942977796046890) (lf 7449960491) (lf 7449960491))) (node (node (lf 5167620109) (lf 13423370312) (lf 5167620109) (lf 5167620109)) (node (lf 8781505959783715651726) (lf 16912449576) (lf 8781505959783715651726) (lf 8781505959783715651726)) (node (lf 121509793800333) (lf 6494001588452941152268) (lf 121509793800333) (lf 121509793800333)) (node (lf 13577299093589848621104) (lf 1099005860212703292) (lf 13577299093589848621104) (lf 13577299093589848621104))) (node (node (lf 114910844559501) (lf 7600923328666862616592) (lf 114910844559501) (lf 114910844559501)) (node (lf 12282388631) (lf 112162400469046) (lf 12282388631) (lf 12282388631)) (node (lf 9003002017000365523092) (lf 936826793187835918) (lf 9003002017000365523092) (lf 9003002017000365523092)) (lf 1139548161054703836)) (node (node (lf 837756402512576650) (lf 9298077831044803428376) (lf 837756402512576650) (lf 837756402512576650)) (node (lf 35738356211759) (lf 116008409333780) (lf 35738356211759) (lf 35738356211759)) (node (lf 17248788689) (lf 8781442902787499622436) (lf 17248788689) (lf 17248788689)) (lf 3309863))) (node (node (node (lf 13221798021) (lf 3391869) (lf 13221798021) (lf 13221798021)) (node (lf 4093992973) (lf 9297969747952281223198) (lf 4093992973) (lf 4093992973)) (node (lf 44535120437257) (lf 7674647250169005228040) (lf 44535120437257) (lf 44535120437257)) (node (lf 8389501005) (lf 9445831937515448074282) (lf 8389501005) (lf 8389501005))) (node (node (lf 43433863667727) (lf 7526956208386795044880) (lf 43433863667727) (lf 43433863667727)) (node (lf 106114751783057) (lf 9297996778346138517550) (lf 106114751783057) (lf 106114751783057)) (node (lf 114912858267791) (lf 7231916387398939181068) (lf 114912858267791) (lf 114912858267791)) (node (lf 139104664330421) (lf 8781713142954398154832) (lf 139104664330421) (lf 139104664330421))) (node (node (lf 29139004497941) (lf 837753097467166744) (lf 29139004497941) (lf 29139004497941)) (node (lf 12215287960) (lf 9371864826031473524794) (lf 12215287960) (lf 12215287960)) (node (lf 1630359) (lf 765693304540315668) (lf 1630359) (lf 1630359)) (lf 1153061709118619838)) (node (node (lf 104464276177038) (lf 10603446300) (lf 104464276177038) (lf 104464276177038)) (node (lf 96111964126363120197550110) (lf 1098994318964588586) (lf 96111964126363120197550110) (lf 96111964126363120197550110)) (node (lf 1990887) (lf 8560226089090658467876) (lf 1990887) (lf 1990887)) (lf 3359035))) (node (node (node (lf 40133852274697) (lf 10939924496) (lf 40133852274697) (lf 40133852274697)) (node (lf 61026184060967) (lf 113260301500446) (lf 61026184060967) (lf 61026184060967)) (node (lf 128107132035209) (lf 9003074032256896827400) (lf 128107132035209) (lf 128107132035209)) (node (lf 140203773485263) (lf 9002947953457562779696) (lf 140203773485263) (lf 140203773485263))) (node (node (lf 113810124955783) (lf 6715326490739862650896) (lf 113810124955783) (lf 113810124955783)) (node (lf 8929061901273753084066) (lf 116559910174766) (lf 8929061901273753084066) (lf 8929061901273753084066)) (node (lf 5436448841) (lf 7231979437793722482700) (lf 5436448841) (lf 5436448841)) (lf 8523849851)) (node (node (lf 7822230218758660702340) (lf 837753097467265048) (lf 7822230218758660702340) (lf 7822230218758660702340)) (node (lf 138001260109995) (lf 7822347338732888768584) (lf 138001260109995) (lf 138001260109995)) (node (lf 1007691) (lf 1098959680723976212) (lf 1007691) (lf 1007691)) (lf 3195139)) (node (node (lf 1351843) (lf 837768490630152220) (lf 1351843) (lf 1351843)) (node (lf 140200551866543) (lf 140751649374268) (lf 140200551866543) (lf 140200551866543)) (node (lf 16443580645) (lf 7010555472807673069606) (lf 16443580645) (lf 16443580645)) (lf 3227973)))) (node (node (node (node (lf 1335431) (lf 3490133) (lf 1335431) (lf 1335431)) (node (lf 8486322024707295297670) (lf 1135019264605519900) (lf 8486322024707295297670) (lf 8486322024707295297670)) (node (lf 1630403) (lf 6125057697579801018376) (lf 1630403) (lf 1630403)) (node (lf 15503777959) (lf 8707655929791062081578) (lf 15503777959) (lf 15503777959))) (node (node (lf 11476770955) (lf 1597480) (lf 11476770955) (lf 11476770955)) (node (lf 131404458762415) (lf 1144019866924613672) (lf 131404458762415) (lf 131404458762415)) (node (lf 100344827885064449117683724) (lf 9445399575458545303564) (lf 100344827885064449117683724) (lf 100344827885064449117683724)) (node (lf 8657952817) (lf 1153025966801928252) (lf 8657952817) (lf 8657952817))) (node (node (lf 3288473609) (lf 9371756716550672252944) (lf 3288473609) (lf 3288473609)) (node (lf 12148056213) (lf 9298059832039456702516) (lf 12148056213) (lf 12148056213)) (node (lf 1728659) (lf 6493992582353198022670) (lf 1728659) (lf 1728659)) (lf 114852675792889672658288700)) (node (node (lf 14563877013) (lf 9297978751853001097240) (lf 14563877013) (lf 14563877013)) (node (lf 4362575901) (lf 950352988990685192) (lf 4362575901) (lf 4362575901)) (node (lf 6241755165) (lf 7674611236765148987428) (lf 6241755165) (lf 6241755165)) (lf 3522845))) (node (node (node (lf 2483200005) (lf 3408241) (lf 2483200005) (lf 2483200005)) (node (lf 837765199679471754) (lf 6641611579735509680158) (lf 837765199679471754) (lf 837765199679471754)) (node (lf 8412670170696942895236) (lf 765686707470549000) (lf 8412670170696942895236) (lf 8412670170696942895236)) (node (lf 15906726059) (lf 7231979454286396899370) (lf 15906726059) (lf 15906726059))) (node (node (lf 79174300680324) (lf 14228676692) (lf 79174300680324) (lf 79174300680324)) (node (lf 3288719401) (lf 6863008546213539004462) (lf 3288719401) (lf 3288719401)) (node (lf 8117504253868195217548) (lf 6494019602851450667020) (lf 8117504253868195217548) (lf 8117504253868195217548)) (node (lf 7852679219) (lf 1153051255569743932) (lf 7852679219) (lf 7852679219))) (node (node (lf 936845489248256140) (lf 109960827043856) (lf 936845489248256140) (lf 936845489248256140)) (node (lf 12282290327) (lf 113261912113206) (lf 12282290327) (lf 12282290327)) (node (lf 974919) (lf 8781587005880947834894) (lf 974919) (lf 974919)) (lf 115457138711704186634747998)) (node (node (lf 1946329101) (lf 116558433779736) (lf 1946329101) (lf 1946329101)) (node (lf 69823350956079) (lf 950352990869733412) (lf 69823350956079) (lf 69823350956079)) (node (lf 17181671640) (lf 9002812838871671652388) (lf 17181671640) (lf 17181671640)) (lf 3359023))) (node (node (node (lf 2617368583) (lf 3506557) (lf 2617368583) (lf 2617368583)) (node (lf 3288637453) (lf 102265185058846) (lf 3288637453) (lf 3288637453)) (node (lf 99135164195684672269221896) (lf 1098953083654209544) (lf 99135164195684672269221896) (lf 99135164195684672269221896)) (node (lf 138554371817700) (lf 936845484885508144) (lf 138554371817700) (lf 138554371817700))) (node (node (lf 81605370723245044590043142) (lf 711647907975233552) (lf 81605370723245044590043142) (lf 81605370723245044590043142)) (node (lf 105564995960976) (lf 7822320302841473335342) (lf 105564995960976) (lf 105564995960976)) (node (lf 131405532684431) (lf 8781442889593360089100) (lf 131405532684431) (lf 131405532684431)) (node (lf 1135041812513849524) (lf 9003074085033454960744) (lf 1135041812513849524) (lf 1135041812513849524))) (node (node (lf 83418980732527781374738436) (lf 10200776728) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (node (lf 34638710399027) (lf 9298113878533520130106) (lf 34638710399027) (lf 34638710399027)) (node (lf 5973385289) (lf 792714902304587796) (lf 5973385289) (lf 5973385289)) (lf 2105473)) (node (node (lf 4362330141) (lf 105557411561500) (lf 4362330141) (lf 4362330141)) (node (lf 106115691405471) (lf 116010422599730) (lf 106115691405471) (lf 106115691405471)) (node (lf 1925315) (lf 8707908128071660404772) (lf 1925315) (lf 1925315)) (lf 3506491))) (node (node (node (lf 79791760605864921497911300) (lf 837759151089598488) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (node (lf 61026049810471) (lf 139648580960286) (lf 61026049810471) (lf 61026049810471)) (node (lf 8560262138234951729288) (lf 6272532573176966791180) (lf 8560262138234951729288) (lf 8560262138234951729288)) (node (lf 140203773452463) (lf 9003074054247129382960) (lf 140203773452463) (lf 140203773452463))) (node (node (lf 7600842263877932630150) (lf 9371657637358869921808) (lf 7600842263877932630150) (lf 7600842263877932630150)) (node (lf 1482805) (lf 139649654702126) (lf 1482805) (lf 1482805)) (node (lf 14027448525) (lf 8707745985290935238668) (lf 14027448525) (lf 14027448525)) (lf 16980599027)) (node (node (lf 3691241495) (lf 1143997876691861528) (lf 3691241495) (lf 3691241495)) (node (lf 1126004372998013082) (lf 9371900862525073948744) (lf 1126004372998013082) (lf 1126004372998013082)) (node (lf 1810643) (lf 9003056024455457079316) (lf 1810643) (lf 1810643)) (lf 3514795)) (node (node (lf 1351717) (lf 864791188308672540) (lf 1351717) (lf 1351717)) (node (lf 140200551833759) (lf 1153052355081388115) (lf 140200551833759) (lf 140200551833759)) (node (lf 15906676933) (lf 1044926379994873894) (lf 15906676933) (lf 15906676933)) (lf 3457353)))) (node (node (node (node (lf 1597579) (lf 3490135) (lf 1597579) (lf 1597579)) (node (lf 26940786663433) (lf 14227767324) (lf 26940786663433) (lf 26940786663433)) (node (lf 55530505183301) (lf 7674584199774221926408) (lf 55530505183301) (lf 55530505183301)) (node (lf 128108541542600) (lf 7231925411090868355114) (lf 128108541542600) (lf 128108541542600))) (node (node (lf 11476885643) (lf 837769597188259894) (lf 11476885643) (lf 11476885643)) (node (lf 131403384971431) (lf 1144024264971190312) (lf 131403384971431) (lf 131403384971431)) (node (lf 130306155323595) (lf 738667308729532428) (lf 130306155323595) (lf 130306155323595)) (node (lf 7315726385) (lf 1153029265336860732) (lf 7315726385) (lf 7315726385))) (node (node (lf 79724190736521) (lf 100065222246416) (lf 79724190736521) (lf 79724190736521)) (node (lf 1098977826827436180) (lf 9298086853637220974644) (lf 1098977826827436180) (lf 1098977826827436180)) (node (lf 102762089264516544363790356) (lf 8781388847497343172622) (lf 102762089264516544363790356) (lf 102762089264516544363790356)) (lf 139105067245805)) (node (node (lf 2080612379) (lf 9371783742546483036184) (lf 2080612379) (lf 2080612379)) (node (lf 8389107765) (lf 950349690724188172) (lf 8389107765) (lf 8389107765)) (node (lf 2072797) (lf 9445498667844487168036) (lf 2072797) (lf 2072797)) (lf 3178789))) (node (node (node (lf 10000343173) (lf 3506545) (lf 10000343173) (lf 10000343173)) (node (lf 8633913991695749628042) (lf 95668115193886) (lf 8633913991695749628042) (lf 8633913991695749628042)) (node (lf 13893181639) (lf 9002776794681489833992) (lf 13893181639) (lf 13893181639)) (node (lf 16846250155) (lf 9445615764733333897258) (lf 16846250155) (lf 16846250155))) (node (node (lf 112159649513604) (lf 16913031292) (lf 112159649513604) (lf 112159649513604)) (node (lf 4362477615) (lf 100067235512366) (lf 4362477615) (lf 4362477615)) (node (lf 8707854109071898083468) (lf 7231889365801174908940) (lf 8707854109071898083468) (lf 8707854109071898083468)) (node (lf 16577880243) (lf 8707800055974254477374) (lf 16577880243) (lf 16577880243))) (node (node (lf 3422724115) (lf 9371864802941729341456) (lf 3422724115) (lf 3422724115)) (node (lf 135802505322663) (lf 105565599039546) (lf 135802505322663) (lf 135802505322663)) (node (lf 1777875) (lf 6567779561946705330196) (lf 1777875) (lf 1777875)) (lf 115457101795695841518534718)) (node (node (lf 85837127663780156267462668) (lf 139648178307096) (lf 85837127663780156267462668) (lf 85837127663780156267462668)) (node (lf 69823216705591) (lf 1153037514090479652) (lf 69823216705591) (lf 69823216705591)) (node (lf 876647) (lf 936838887815741476) (lf 876647) (lf 876647)) (lf 3195187))) (node (node (node (lf 13355786375) (lf 3408255) (lf 13355786375) (lf 13355786375)) (node (lf 7315267597) (lf 7600923336363444011038) (lf 7315267597) (lf 7315267597)) (node (lf 110514274869385) (lf 7674728314962298044424) (lf 110514274869385) (lf 110514274869385)) (node (lf 138554371768524) (lf 1098975073886765104) (lf 138554371768524) (lf 138554371768524))) (node (node (lf 113809185431687) (lf 864770297587531792) (lf 113809185431687) (lf 113809185431687)) (node (lf 92487031319406406334308386) (lf 7600977388355065577518) (lf 92487031319406406334308386) (lf 92487031319406406334308386)) (node (lf 1071971074416623758) (lf 855760899175579660) (lf 1071971074416623758) (lf 1071971074416623758)) (node (lf 2023543) (lf 9003083094431732973676) (lf 2023543) (lf 2023543))) (node (node (lf 117108257235091) (lf 6420178589958019465240) (lf 117108257235091) (lf 117108257235091)) (node (lf 34638576115755) (lf 109964048269376) (lf 34638576115755) (lf 34638576115755)) (node (lf 14564368585) (lf 9002803822876323872788) (lf 14564368585) (lf 14564368585)) (lf 8658067521)) (node (node (lf 1946361873) (lf 139646432772124) (lf 1946361873) (lf 1946361873)) (node (lf 140200686117047) (lf 116011630624828) (lf 140200686117047) (lf 140200686117047)) (node (lf 8929278100447367282850) (lf 9445795905419894161444) (lf 8929278100447367282850) (lf 8929278100447367282850)) (lf 3350935))) (node (node (node (lf 110511187370117) (lf 102265520603164) (lf 110511187370117) (lf 110511187370117)) (node (lf 61027123585063) (lf 864790088797028392) (lf 61027123585063) (lf 61027123585063)) (node (lf 5302231115) (lf 8707502790911056789516) (lf 5302231115) (lf 5302231115)) (node (lf 1144045712696983726) (lf 1062947375842558002) (lf 1144045712696983726) (lf 1144045712696983726))) (node (node (lf 9346855575561) (lf 9664004112) (lf 9346855575561) (lf 9346855575561)) (node (lf 29140480991253) (lf 100067638165556) (lf 29140480991253) (lf 29140480991253)) (node (lf 14027448465) (lf 8707800028486463782924) (lf 14027448465) (lf 14027448465)) (lf 17114816747)) (node (node (lf 12282175639) (lf 95667712540696) (lf 12282175639) (lf 12282175639)) (node (lf 4362575931) (lf 116561923440716) (lf 4362575931) (lf 4362575931)) (node (lf 1728715) (lf 9445831925420820168724) (lf 1728715) (lf 1728715)) (lf 3326217)) (node (node (lf 98967120789636) (lf 918836583665713180) (lf 98967120789636) (lf 98967120789636)) (node (lf 4362592317) (lf 630578718649188360) (lf 4362592317) (lf 4362592317)) (node (lf 15369543845) (lf 1153012772662378534) (lf 15369543845) (lf 15369543845)) (lf 3457357))))) (node (node (node (node (node (lf 1106053) (lf 3457359) (lf 1106053) (lf 1106053)) (node (lf 88858040197222780681601030) (lf 918839882200645660) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (node (lf 12953575601) (lf 9445363544462503018504) (lf 12953575601) (lf 12953575601)) (node (lf 7449927719) (lf 8781695105466144456742) (lf 7449927719) (lf 7449927719))) (node (node (lf 900803497552822404) (lf 139651063988252) (lf 900803497552822404) (lf 900803497552822404)) (node (lf 97318524510375) (lf 864793387331960872) (lf 97318524510375) (lf 97318524510375)) (node (lf 1679437) (lf 6567707499954620760076) (lf 1679437) (lf 1679437)) (node (lf 8657952877) (lf 9445831941913494585394) (lf 8657952877) (lf 8657952877))) (node (node (lf 26939175854089) (lf 95667175669776) (lf 26939175854089) (lf 26939175854089)) (node (lf 64325524299797) (lf 7379562419573154644020) (lf 64325524299797) (lf 64325524299797)) (node (lf 941365585509941392) (lf 8781713105571002810380) (lf 941365585509941392) (lf 941365585509941392)) (lf 2072701)) (node (node (lf 12282159239) (lf 7379508360984463310872) (lf 12282159239) (lf 12282159239)) (node (lf 68723570860085) (lf 138552290541646) (lf 68723570860085) (lf 68723570860085)) (node (lf 2056347) (lf 8560036937906308562980) (lf 2056347) (lf 2056347)) (lf 3244303))) (node (node (node (lf 872488965) (lf 3318163) (lf 872488965) (lf 872488965)) (node (lf 57727112224777) (lf 864777994169024542) (lf 57727112224777) (lf 57727112224777)) (node (lf 125908377215173) (lf 6494001586253917896712) (lf 125908377215173) (lf 125908377215173)) (node (lf 15638233288) (lf 882798990016872490) (lf 15638233288) (lf 15638233288))) (node (node (lf 42333143965709) (lf 12886237248) (lf 42333143965709) (lf 42333143965709)) (node (lf 131404458745999) (lf 1144027563506122792) (lf 131404458745999) (lf 131404458745999)) (node (lf 114912724033677) (lf 8781388846397831544844) (lf 114912724033677) (lf 114912724033677)) (node (lf 7047094321) (lf 1153035862406725692) (lf 7047094321) (lf 7047094321))) (node (node (lf 114910844559503) (lf 102264245534736) (lf 114910844559503) (lf 114910844559503)) (node (lf 11437512784544503578646) (lf 102266795671606) (lf 11437512784544503578646) (lf 11437512784544503578646)) (node (lf 8117540287063797563540) (lf 8781415869095107444750) (lf 8117540287063797563540) (lf 8117540287063797563540)) (lf 1153060609606975724)) (node (node (lf 12550660251) (lf 109961363914776) (lf 12550660251) (lf 12550660251)) (node (lf 35738356244527) (lf 950340894765252622) (lf 35738356244527) (lf 35738356244527)) (node (lf 1040479) (lf 7674638258362913259556) (lf 1040479) (lf 1040479)) (lf 3211559))) (node (node (node (lf 13221601413) (lf 3187075) (lf 13221601413) (lf 13221601413)) (node (lf 4093992997) (lf 7527082316872943042590) (lf 4093992997) (lf 4093992997)) (node (lf 8486430125394151096454) (lf 8560081958509419560968) (lf 8486430125394151096454) (lf 8486430125394151096454)) (node (lf 8389501005) (lf 9445777894319919530026) (lf 8389501005) (lf 8389501005))) (node (node (lf 43433863553039) (lf 6641512492847125954576) (lf 43433863553039) (lf 43433863553039)) (node (lf 4362477609) (lf 7600896323561772761134) (lf 4362477609) (lf 4362477609)) (node (lf 100949364644900102929465358) (lf 9002776796880513089548) (lf 100949364644900102929465358) (lf 100949364644900102929465358)) (node (lf 112434676543674628493180980) (lf 8781713136357328388164) (lf 112434676543674628493180980) (lf 112434676543674628493180980))) (node (node (lf 12013756563) (lf 9372080975723843518480) (lf 12013756563) (lf 12013756563)) (node (lf 12953493657) (lf 9371846811632964010042) (lf 12953493657) (lf 12953493657)) (node (lf 2023635) (lf 747678906030800916) (lf 2023635) (lf 2023635)) (lf 141304358887615)) (node (node (lf 87421510402190) (lf 918821190502694940) (lf 87421510402190) (lf 87421510402190)) (node (lf 69823216672815) (lf 950367284923760682) (lf 69823216672815) (lf 69823216672815)) (node (lf 1876163) (lf 1153011673150750756) (lf 1876163) (lf 1876163)) (lf 3506485))) (node (node (node (lf 7305658333200028598407) (lf 837759150552727568) (lf 7305658333200028598407) (lf 7305658333200028598407)) (node (lf 1433647) (lf 112160789856286) (lf 1433647) (lf 1433647)) (node (lf 128107668906181) (lf 8707908112678497615880) (lf 128107668906181) (lf 128107668906181)) (node (lf 8523735087) (lf 8707746005082144538672) (lf 8523735087) (lf 8523735087))) (node (node (lf 113810124955787) (lf 711647908646338576) (lf 113810124955787) (lf 113810124955787)) (node (lf 133603213615283) (lf 113261375242286) (lf 133603213615283) (lf 133603213615283)) (node (lf 5436465225) (lf 1071933684510588940) (lf 5436465225) (lf 5436465225)) (lf 17114783927)) (node (node (lf 810731505810817156) (lf 9297870665461944008728) (lf 810731505810817156) (lf 810731505810817156)) (node (lf 105015911211163) (lf 138551351017536) (lf 105015911211163) (lf 105015911211163)) (node (lf 761931) (lf 1044916484390223892) (lf 761931) (lf 761931)) (lf 141304291885248)) (node (node (lf 319523) (lf 11677319196) (lf 319523) (lf 319523)) (node (lf 105015911309471) (lf 134154579509308) (lf 105015911309471) (lf 105015911309471)) (node (lf 7852564517) (lf 765703200144965670) (lf 7852564517) (lf 7852564517)) (lf 3547567)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (node (lf 1035927981531652258) (lf 13422362652) (lf 1035927981531652258) (lf 1035927981531652258)) (node (lf 140750441922736) (lf 6272559592575707807752) (lf 140750441922736) (lf 140750441922736)) (node (lf 16040911047) (lf 7231916403891613597738) (lf 16040911047) (lf 16040911047))) (node (node (lf 2885804043) (lf 95662008287272) (lf 2885804043) (lf 2885804043)) (node (lf 105015240155303) (lf 1135009369000722472) (lf 105015240155303) (lf 105015240155303)) (node (lf 59928551661581) (lf 8559955859918876213260) (lf 59928551661581) (lf 59928551661581)) (node (lf 7449944145) (lf 1062953972912341052) (lf 7449944145) (lf 7449944145))) (node (node (lf 1140957193) (lf 7600869285471334072336) (lf 1140957193) (lf 1140957193)) (node (lf 12148170901) (lf 105565196386356) (lf 12148170901) (lf 12148170901)) (node (lf 1745107) (lf 6493920524759159963662) (lf 1745107) (lf 1745107)) (lf 68727329366077)) (node (node (lf 84122774184073) (lf 7084369463003828371480) (lf 84122774184073) (lf 84122774184073)) (node (lf 4362575925) (lf 139652204838996) (lf 4362575925) (lf 4362575925)) (node (lf 8389369941) (lf 6567806592340562624548) (lf 8389369941) (lf 8389369941)) (lf 3391773))) (node (node (node (lf 1409392645) (lf 3309923) (lf 1409392645) (lf 1409392645)) (node (lf 90068884532267569981440010) (lf 10603528222) (lf 90068884532267569981440010) (lf 90068884532267569981440010)) (node (lf 8412670172896167502018) (lf 8707610875103090622472) (lf 8412670172896167502018) (lf 8412670172896167502018)) (node (lf 16040960235) (lf 1071950177185005610) (lf 16040960235) (lf 16040960235))) (node (node (lf 81000833945388945089052676) (lf 13691805772) (lf 81000833945388945089052676) (lf 81000833945388945089052676)) (node (lf 8781505959783715618958) (lf 17046683688) (lf 8781505959783715618958) (lf 8781505959783715618958)) (node (lf 130305886822541) (lf 747674507984289804) (lf 130305886822541) (lf 130305886822541)) (node (lf 13577380159482921353264) (lf 1153049056546455612) (lf 13577380159482921353264) (lf 13577380159482921353264))) (node (node (lf 114910844559497) (lf 105562780467216) (lf 114910844559497) (lf 114910844559497)) (node (lf 16577388723) (lf 9298077847537477845046) (lf 16577388723) (lf 16577388723)) (node (lf 974937) (lf 1062927584633257998) (lf 974937) (lf 974937)) (lf 1153060609204256988)) (node (node (lf 1946378253) (lf 9371864807339775852568) (lf 1946378253) (lf 1946378253)) (node (lf 35738356211743) (lf 950367283447365652) (lf 35738356211743) (lf 35738356211743)) (node (lf 17248755921) (lf 9002803831672416895012) (lf 17248755921) (lf 17248755921)) (lf 3244331))) (node (node (node (lf 7231862348606289805445) (lf 3416479) (lf 7231862348606289805445) (lf 7231862348606289805445)) (node (lf 7315365931) (lf 6863008537417445982238) (lf 7315365931) (lf 7315365931)) (node (lf 57729259970569) (lf 936823494652952584) (lf 57729259970569) (lf 57729259970569)) (node (lf 139104127639757) (lf 801737494722134064) (lf 139104127639757) (lf 139104127639757))) (node (node (lf 81604190059559036492267526) (lf 7822104113566684741648) (lf 81604190059559036492267526) (lf 81604190059559036492267526)) (node (lf 12886352046) (lf 9371783754641110941742) (lf 12886352046) (lf 12886352046)) (node (lf 131405666967695) (lf 7674638245168773726220) (lf 131405666967695) (lf 131405666967695)) (node (lf 134705544077493) (lf 9445795929609149972560) (lf 134705544077493) (lf 134705544077493))) (node (node (lf 46731190542357) (lf 864774695634042904) (lf 46731190542357) (lf 46731190542357)) (node (lf 12886392984) (lf 7822347331036307374138) (lf 12886392984) (lf 12886392984)) (node (lf 2023575) (lf 7010528441314304147476) (lf 2023575) (lf 2023575)) (lf 1153061709118554302)) (node (node (lf 855771350710796430) (lf 1134993975837704220) (lf 855771350710796430) (lf 855771350710796430)) (node (lf 96114251527134608856825886) (lf 116010288382000) (lf 96114251527134608856825886) (lf 96114251527134608856825886)) (node (lf 1892547) (lf 8707800041680603316260) (lf 1892547) (lf 1892547)) (lf 3391803))) (node (node (node (lf 40134926016521) (lf 13087408144) (lf 40134926016521) (lf 40134926016521)) (node (lf 61026184060943) (lf 116558836432926) (lf 61026184060943) (lf 61026184060943)) (node (lf 8560262142083443769540) (lf 9445795890026731372552) (lf 8560262142083443769540) (lf 8560262142083443769540)) (node (lf 140203773485231) (lf 8707908134668730171440) (lf 140203773485231) (lf 140203773485231))) (node (node (lf 113811198828687) (lf 7084261372214724771856) (lf 113811198828687) (lf 113811198828687)) (node (lf 8929043885775664726162) (lf 9298113871936450363438) (lf 8929043885775664726162) (lf 8929043885775664726162)) (node (lf 5436448785) (lf 8560145011103226118156) (lf 5436448785) (lf 5436448785)) (lf 8389615675)) (node (node (lf 954862087049461892) (lf 954846689523728408) (lf 954862087049461892) (lf 954862087049461892)) (node (lf 855786745484361882) (lf 113263120072776) (lf 855786745484361882) (lf 855786745484361882)) (node (lf 614427) (lf 1153002877057728532) (lf 614427) (lf 614427)) (lf 3252619)) (node (node (lf 1368227) (lf 918833285130780700) (lf 1368227) (lf 1368227)) (node (lf 140200551866527) (lf 1062965523690389572) (lf 140200551866527) (lf 140200551866527)) (node (lf 15638241477) (lf 8560081975002093977638) (lf 15638241477) (lf 15638241477)) (lf 3342661)))) (node (node (node (node (lf 1597575) (lf 3408215) (lf 1597575) (lf 1597575)) (node (lf 26940786663461) (lf 1144026463994478620) (lf 26940786663461) (lf 26940786663461)) (node (lf 1663171) (lf 6272631650169745866760) (lf 1663171) (lf 1663171)) (node (lf 9076870068535266164902) (lf 9002803834970951778346) (lf 9076870068535266164902) (lf 9076870068535266164902))) (node (node (lf 13624254603) (lf 837765199141748782) (lf 13624254603) (lf 13624254603)) (node (lf 131403519221903) (lf 954873077803057192) (lf 131403519221903) (lf 131403519221903)) (node (lf 100344827939109294114947084) (lf 6272631652368769122316) (lf 100344827939109294114947084) (lf 100344827939109294114947084)) (node (lf 7449747505) (lf 1044942872669356092) (lf 7449747505) (lf 7449747505))) (node (node (lf 5435957257) (lf 6863008529720864587792) (lf 5435957257) (lf 5435957257)) (node (lf 16443154597) (lf 112162266251316) (lf 16443154597) (lf 16443154597)) (node (lf 1744981) (lf 738668408241160206) (lf 1744981) (lf 1744981)) (lf 114852675792889672121417788)) (node (node (lf 14563877001) (lf 7379535382582227583000) (lf 14563877001) (lf 14563877001)) (node (lf 8389140541) (lf 116007604027400) (lf 8389140541) (lf 8389140541)) (node (lf 8389369885) (lf 8560054952304818077732) (lf 8389369885) (lf 8389369885)) (lf 3408159))) (node (node (node (lf 4630683653) (lf 3441009) (lf 4630683653) (lf 4630683653)) (node (lf 1053944579064422562) (lf 6715398556030482104350) (lf 1053944579064422562) (lf 1053944579064422562)) (node (lf 8412670172895966150788) (lf 7674611221371986198536) (lf 8412670172895966150788) (lf 8412670172895966150788)) (node (lf 16846282987) (lf 8560145027595900534826) (lf 16846282987) (lf 16846282987))) (node (node (lf 918813498284261508) (lf 1144030862041055267) (lf 918813498284261508) (lf 918813498284261508)) (node (lf 401455) (lf 7084369475098456277038) (lf 401455) (lf 401455)) (node (lf 8707800064226900869260) (lf 6567806579146423091212) (lf 8707800064226900869260) (lf 8707800064226900869260)) (node (lf 16577896691) (lf 1153052355081388092) (lf 16577896691) (lf 16577896691))) (node (node (lf 936845489248256136) (lf 9371846788543219826704) (lf 936845489248256136) (lf 936845489248256136)) (node (lf 16577388711) (lf 116560447045686) (lf 16577388711) (lf 16577388711)) (node (lf 581655) (lf 8781713106670514438158) (lf 581655) (lf 581655)) (lf 115457138711704186634616894)) (node (node (lf 4093878293) (lf 9298113859841822457880) (lf 4093878293) (lf 4093878293)) (node (lf 69823350956063) (lf 950356289404665892) (lf 69823350956063) (lf 69823350956063)) (node (lf 17181671632) (lf 9445534696641506197540) (lf 17181671632) (lf 17181671632)) (lf 3457327))) (node (node (node (lf 9597689991) (lf 3539325) (lf 9597689991) (lf 9597689991)) (node (lf 7315267621) (lf 9297996769550045495326) (lf 7315267621) (lf 7315267621)) (node (lf 99135754527527676485877768) (lf 1152996279987961864) (lf 99135754527527676485877768) (lf 99135754527527676485877768)) (node (lf 130307833233612) (lf 1044931877553012784) (lf 130307833233612) (lf 130307833233612))) (node (node (lf 87420906365067) (lf 79167521783824) (lf 87420906365067) (lf 87420906365067)) (node (lf 12886352016) (lf 109962840309806) (lf 12886352016) (lf 12886352016)) (node (lf 1071971074416656582) (lf 9002803818478277361676) (lf 1071971074416656582) (lf 1071971074416656582)) (node (lf 1103514964915290292) (lf 9445795942803289505896) (lf 1103514964915290292) (lf 1103514964915290292))) (node (node (lf 83418980840614172431630340) (lf 1134990677302804504) (lf 83418980840614172431630340) (lf 83418980840614172431630340)) (node (lf 34638710399019) (lf 9371900854828492554298) (lf 34638710399019) (lf 34638710399019)) (node (lf 5973385241) (lf 7674638249566820237332) (lf 5973385241) (lf 5973385241)) (lf 8658083965)) (node (node (lf 2080579601) (lf 112155286634524) (lf 2080579601) (lf 2080579601)) (node (lf 140200686117051) (lf 97862910705714) (lf 140200686117051) (lf 140200686117051)) (node (lf 1925283) (lf 8781695104366632828964) (lf 1925283) (lf 1925283)) (lf 3522875))) (node (node (node (lf 84122371432583) (lf 954852741401444376) (lf 84122371432583) (lf 84122371432583)) (node (lf 61027123585067) (lf 864786790262095912) (lf 61027123585067) (lf 61027123585067)) (node (lf 8560262142083443769480) (lf 6493893502061884063756) (lf 8560262142083443769480) (lf 8560262142083443769480)) (node (lf 131407143362735) (lf 9445795912016963928112) (lf 131407143362735) (lf 131407143362735))) (node (node (lf 7600842271574581174410) (lf 837748699420753936) (lf 7600842271574581174410) (lf 7600842271574581174410)) (node (lf 33538661834789) (lf 9372080992216517935150) (lf 33538661834789) (lf 33538661834789)) (node (lf 114912858316945) (lf 8781532961585907662860) (lf 114912858316945) (lf 114912858316945)) (lf 16980599019)) (node (node (lf 10268893331) (lf 6641611576436974796824) (lf 10268893331) (lf 10268893331)) (node (lf 1126002723126591642) (lf 138551887888456) (lf 1126002723126591642) (lf 1126002723126591642)) (node (lf 1810635) (lf 8781713109969049321492) (lf 1810635) (lf 1810635)) (lf 3178761)) (node (node (lf 3557105701) (lf 12214255644) (lf 3557105701) (lf 3557105701)) (node (lf 140200551768223) (lf 5460866824533992112136) (lf 140200551768223) (lf 140200551768223)) (node (lf 15906676901) (lf 1062940778772791334) (lf 15906676901) (lf 15906676901)) (lf 3375437)))) (node (node (node (node (lf 1335443) (lf 3359067) (lf 1335443) (lf 1335443)) (node (lf 57727649128487) (lf 16912449564) (lf 57727649128487) (lf 57727649128487)) (node (lf 97926681079912863791333380) (lf 8560027915313891016712) (lf 97926681079912863791333380) (lf 97926681079912863791333380)) (node (lf 15638249700) (lf 8560090984400371990570) (lf 15638249700) (lf 15638249700))) (node (node (lf 13624500363) (lf 954863187500105782) (lf 13624500363) (lf 13624500363)) (node (lf 131404458746027) (lf 13690830888) (lf 131404458746027) (lf 131404458746027)) (node (lf 114912724082829) (lf 7010501415318493364236) (lf 114912724082829) (lf 114912724082829)) (node (lf 8657936465) (lf 1044949469739221052) (lf 8657936465) (lf 8657936465))) (node (node (lf 97316511015053) (lf 9371765723749927010320) (lf 97316511015053) (lf 97316511015053)) (node (lf 1499191) (lf 116560312827956) (lf 1499191) (lf 1499191)) (node (lf 102762974726248130400632852) (lf 8707610878401625505806) (lf 102762974726248130400632852) (lf 102762974726248130400632852)) (lf 141304224719085)) (node (node (lf 3959660571) (lf 7822284261949826400280) (lf 3959660571) (lf 3959660571)) (node (lf 68723570810909) (lf 950352989259120652) (lf 68723570810909) (lf 68723570810909)) (node (lf 14832804045) (lf 6567833613938326896676) (lf 14832804045) (lf 14832804045)) (lf 3195173))) (node (node (node (lf 11074084997) (lf 3178869) (lf 11074084997) (lf 11074084997)) (node (lf 3288686629) (lf 9371729702649489375262) (lf 3288686629) (lf 3288686629)) (node (lf 15503794375) (lf 9445498652451324379144) (lf 15503794375) (lf 15503794375)) (node (lf 15772246187) (lf 8707800044979138199594) (lf 15772246187) (lf 15772246187))) (node (node (lf 112159850864772) (lf 17046986878) (lf 112159850864772) (lf 112159850864772)) (node (lf 3288719377) (lf 9297978763947629002798) (lf 3288719377) (lf 3288719377)) (node (lf 1695823) (lf 7674611223571009454092) (lf 1695823) (lf 1695823)) (node (lf 16846315699) (lf 8707908142365311565886) (lf 16846315699) (lf 16846315699))) (node (node (lf 10134659219) (lf 113259361976336) (lf 10134659219) (lf 10134659219)) (node (lf 9076653868811560468630) (lf 9298023806540972556346) (lf 9076653868811560468630) (lf 9076653868811560468630)) (node (lf 1777863) (lf 738671706776043540) (lf 1777863) (lf 1777863)) (lf 141304358985975)) (node (node (lf 1302559) (lf 86864103194652) (lf 1302559) (lf 1302559)) (node (lf 34638576082975) (lf 116009617293350) (lf 34638576082975) (lf 34638576082975)) (node (lf 106994141370981130044981282) (lf 1044925280483246116) (lf 106994141370981130044981282) (lf 106994141370981130044981282)) (lf 3227955))) (node (node (node (lf 11208351879) (lf 3441023) (lf 11208351879) (lf 11208351879)) (node (lf 4093943821) (lf 105563719991326) (lf 4093943821) (lf 4093943821)) (node (lf 128107132035271) (lf 8560226073697495678984) (lf 128107132035271) (lf 128107132035271)) (node (lf 1957999) (lf 1153018270220517424) (lf 1957999) (lf 1957999))) (node (node (lf 96217938927759) (lf 900799095143366672) (lf 96217938927759) (lf 96217938927759)) (node (lf 92487031301390908245950482) (lf 112161863598126) (lf 92487031301390908245950482) (lf 92487031301390908245950482)) (node (lf 1071970524325265550) (lf 882782497342455820) (lf 1071970524325265550) (lf 1071970524325265550)) (node (lf 8523800631) (lf 9445804952201567518828) (lf 8523800631) (lf 8523800631))) (node (node (lf 99516071190661) (lf 6641539518842936737816) (lf 99516071190661) (lf 99516071190661)) (node (lf 94905178124558541550665754) (lf 112163071557696) (lf 94905178124558541550665754) (lf 94905178124558541550665754)) (node (lf 14564368537) (lf 801722101559345172) (lf 14564368537) (lf 14564368537)) (lf 17249067261)) (node (node (lf 4362313753) (lf 819750793317302300) (lf 4362313753) (lf 4362313753)) (node (lf 106115691307167) (lf 127557509644348) (lf 106115691307167) (lf 106115691307167)) (node (lf 1876069) (lf 9445804912619148918820) (lf 1876069) (lf 1876069)) (lf 3375425))) (node (node (node (lf 110511187435657) (lf 107215269134364) (lf 110511187435657) (lf 110511187435657)) (node (lf 61026049777679) (lf 12080021544) (lf 61026049777679) (lf 61026049777679)) (node (lf 13893214411) (lf 6051198665889813790732) (lf 13893214411) (lf 13893214411)) (node (lf 1076488969238724782) (lf 1071954575231516722) (lf 1076488969238724782) (lf 1076488969238724782))) (node (node (lf 1140973581) (lf 1143993478645350416) (lf 1140973581) (lf 1140973581)) (node (lf 64324987412517) (lf 9297978767246163886132) (lf 64324987412517) (lf 64324987412517)) (node (lf 14027432137) (lf 8781587004781436207116) (lf 14027432137) (lf 14027432137)) (lf 17114816699)) (node (node (lf 10671546515) (lf 9297942723055982067736) (lf 10671546515) (lf 10671546515)) (node (lf 35738222026781) (lf 138552156323916) (lf 35738222026781) (lf 35738222026781)) (node (lf 2056403) (lf 6272640672762163413028) (lf 2056403) (lf 2056403)) (lf 3195149)) (node (node (lf 125356406513826) (lf 954865381221548060) (lf 125356406513826) (lf 125356406513826)) (node (lf 4362592305) (lf 7231754255613330292744) (lf 4362592305) (lf 4362592305)) (node (lf 9003074085041038983332) (lf 8707718977986822127654) (lf 9003074085041038983332) (lf 9003074085041038983332)) (lf 3490125))))))
set_option maxRecDepth 524288 in
private def p25386 : Prog := (q (q (q (q (ReplayFast.packedGroup 6 0x23c02a85bd045d1db601c8c4d079a319435a8025183a0bfc6098c5904ce07941458287051a302c6158c630642015430382dd0ed6082a300c28705261db461b43cd879a18046008c63052630ac30287da9803180430187db9e3a317a3d4c355189d0f366098c5904ce00e46268025183a07946278355048e097c61b8c0105160a1c6058c2b00aa0c8410587a910861f6c7a983cd05ad31761058001045d304e6278c131ea230da609c025183a0a243054b99813a1622315c2890c6a08da05fc0950c5502ee05d8009017d0f361fd83cc867307cc35e83391e46084a4a7c5f90da5188e0e9894e88b7276c0ee88fc865f1664294432d80ca084213dc09918b900e63118039189e3ccc0f98025183a2e647a28261048e30046308c37012a18d41b5836d04723d0416680ba8073313c01c832b18560ca462c8f3305d20cbc19682e3063e188c0f98025183a07945cc8f2f18263b6c01a8f35186e0dac1b6845b1e8a098413d8c0118c202547a0863504720a341458c631816181c32b80550bd6082c62f87a50436211c3ce81f888b7009460e8b990bce178c22d4f35804a3cd460e445b98be116c6324f2f989e009460e8f2f1e993d46012824718393cbe0f98039065630ac1948c5904f63d546278f33063e0d4c3118025183a07945cc836b06da18d47a28c011e82010c04a8f51017208e43ed811f051a210c6058c630f523cba7aacc4f004a30741308c608b7b16f41054f5180863d4c05c80911ea13d4e08f8f5198160ff41e6c1c10799116e2f6845a8073009460e803918c209846274f3787f60d22250c589012e128405e4039804a30747998f5100720dac79b4f519e66009460e836d1e6d3d361238c3680732e6401c8f4118023d160128c1d04be313a62ec28b047100e60f98025183a3d3431a8c4f007208e404a825f180100e631a8f450c4607cc0128c1d03ca099c143828d051630ac6318c0b0c0e015432b85c50bbe17d42f582ef18ba317c17a8039043607e41048f4f907e1e727a6c0251e6e30727a5c5eb0cae3d262e5861e851f101c14782ce9e8f17142e986569e8b00640058147189e3ccc0128c1d1732097c1238261180230dc630836d1e8702f47a0c4a30962162279fc18b0699116e1a886d30dae168422d4f3d82863cee021816688b7157c22d85269e73062c1a54f37986e3cd61238c4e9e6707cc0128c1d189e097c1238261180230dc6308f31812a18d411d4f2f8c0e01541054f2d880e0b52795c44100453ca62e685c50c3d3c9e208851908413c9662f85eb1e353c8e00982f294830ea41d28a408c47009460e860b988a094c627445b88b6154430586229e430c146274f1f8bd6187a78ec5ed0c3d210603282128f7b18bc32a477f835606a4011477390921dfa3b6c62d18c51da63b48004842b0a6c02f82390b960852397c76d00091b1e2fb8654897b0fec1a54437882612bc21b44238822179428c8422804b009462281ed0f7a12f410041598d8e05643b988408e4f1c9c2bc872e9e37183430f4f19882610da78bc0650aa13c5602f82109e1b17ec0f6831703fd1ef62fb87bc907f211c3d247bd98c200943de8c44905707b402685fd04051ef62f887bc8edf182430f460f8ede1ea225ec045097a300226ac41500c2135430784468fdb18c431985888f7b1a7462f44bd84b2313a13ec1ed050e09f410085c10b8612f213ec007001208442e5823884f709c461b826704fa09ec78647bb882601342fe84328f1b104c02685fd08691dce3b9878c8f0318d432b476b8f4e21243de44bd8422004411c44b7897a15dc25b41fb8f02210c3f6402583da3c4c62e883f0012009402280491802304c0fd81ff05ea0c3418b8c4d18ca313c0f5813d0d6a14640dd81590f161dac3dd82e106a60d641aa8c3718b218ae144823483f701246098045180200940058009082207b42e185c50bbe17c42fb85fb03f6317c6308c65091e146421187e90ed61e94415862b04a230da315c23904ce0a34145828718c6302c615862b0c0601540f385bf04161ad418f82ef189920fe7898c5d03da07f410082f5062a0c3418b85c30bbe17dc6098c4d18ca313c630813d0a3207ac35a870f0d8e20fc3b587bb05c20d4c1ac8355186e316414482369e2707b402685fd04013c4602280b48f43210c3d04f0f8c7e027c11d4f0d9816318c04c8f0b8c7608e232ec5990ab616ca32cc6590b861972784c1e900aa09cc10440f98b0a12d207bc0f7002203e276dcc1d189e0c0c6094ed99db63b6276ec91112821b144a14edb9dba3b543438eda9db33b7476c4ee380a618141044edd9dba1a643428ee29dbb3b743468ee08c4f189c53247f590761fd2783c5610a0a16ca313c61b145d189631385c10c493c16287855b0aa1307e10f8217183d3c0e27a847f09b13c060f381e503d235fa77fc0950169119e14e8efc88b7119c22d85509dfb18ec33f4efb8c7a08e223cc1a5004511ce23c853f08e518e631c86370b112026427880e8eeb1dd440444f3887a11fc27984d89df310f426e4ef7887a13e426c4ef58dfe1d3a779c4ff0b3616c2778c6f90e5928fe1e983d7147d3bbe37f86bf05e11a0e31d823c8d031a0c2e5868086e3067c1c2835e86df0dc42c3836e9ddb17b430e4eeb8c9e19442ee4ee9834e0722773c68f0d123aa204bc093012e1622772c14305dd) (q (ReplayFast.packedGroup 6 0x5fc0a445bf800a16fa51fc75f147d3f8e2f784329fc31a142614fbd8b2e1bbc1c687149dc71da43c54c1f8c7608ea51fc6e71eed216e379874a909f11f42614849809610ca423c667078e1cea422c49d0b11210e33284c2907700f40208526905f16642d841818302008a414c4e50c8e209e24884c3104b20043fb462383ae188a10ac1f1042918ae0f8862a9047087460f482184423b8a3f3c3d5147d081e0f3820685bf07ac16f42e183d60b82104c1e70411082e0f3820a845f07a4117441f8822107a210c411084113162d284c48a3f142428f451b8a12146a290c5090a411cde2d38736838716a40e147398b4e1ce239ac5a70e691cf62d3873c8993169426444c38b4a130a263c5a5098d07e60f281f88faf1f9c3eb481f9052208240ec82910391e4e41487928ef3210c3bc472f90921cba3f5c8490fd51e7e424879e8ffb20ec3fe4819908a20623e2c8450f89206e427881a8ff3213c3fc47ef90b6207a3e6c85b0f991ed642d87b48fbb1f743f74789904e1e223bdc8270ef51da642387688fb3211c3ec4783908e1e0a2dfc82f0b7d15ce4118572904320942b9481f903e15ca40dc8210ae514ee40d853a9033206429d481d903a14ea40bc8170a753c560bc81c88e77169c39d46138aca3ef2045c1f301150ce63098338884700dc211427b83e209ea77dc1ef1e291ea60f887a888cf18442334eef83e23bea60ec1f31ddd1a0e0f88682840707b4101442f882610ba21ac41308691b0628986c0829314540a441ff83da07fa100c1ed040107f60f681fc842707bc109423583e208d2108c1ef0421083e0f7820e841b07bc106452d8a1e14b2293c50f0a4d14ae287852a890b105c2424431882610c2219c4130865111e20a8446847b07c411e423783e208da11dc1f1047508e60f88238804b009460e42f183e60bc2179c1f305e50bbe0f982ee85d707cc17542ed83e60bb2772c1f31dc93f3e2b08fce9e6307c47984f0f83e23c3a779c5611de53f7e0bb81989fbb15842da4fdb81c63c0a7ecc43d09f611da7ebc47f09713f5606f81a707d6072a7e9c03b01013eb61fa8f848fb71b943ed48158de63eda407c6c5101d20462bb85b28ff71ac43f9cfad0fe514762aa85090b2e191c20d8fd30a3a20544088829108a21543fd87170372126a7e9c597036e06d438b849b1fa321543ffc8290ffd203e2848597073e203a428cfa310a9203e38a815310a1114e407845281af035c06d80229f9f166c27f85b29f9b11fc7e5c59b09ea12ca7b4c1ed1ed13f261028dea9f8f1f042024fc587e2073242cc85910b61f7c7e1c2c708093f0637b86f50bb93efe42287f28f2b1f9c3ca4fbd82f201fc0cc482d8de2169c1de86df0e6d1f3e41687ce9f771bc41de83709f731d7c7d845298abe14a27dbc3f50c053ed605980229f67142428e4fb18b3a3e827d7c43b08ad3eb642288368ee3106c2294005800a209c3b845298d9a14a27d5c19902fa0d227d4c56500fe04e409b8091017a011c02184711f4f15340cc4fa581c63bda7d1c82910293e862b185b49f3f018407a4c3198d2308c10d8c309003216c4004f238df23c8a7cec03b0169317e0f88c5e9f3731744194839907620e26f6c3ef0f5d310e6218ded0432368a294c50f0b4214a27ccc5a30e551ee63f387b89f2f21843dbc83b0f6d3e5628785289f2730043f04f9188fe16227c7c793105221527c6c3870e293e2e3b08f769f1315e42bd83729f0f133c07b4f858af63c2a7c1c07900ee008a7c0c1a1064e0d7c3e4c7c91eff213c3e74f7d8dda30da337c66f0dc31b8437285dc9ef715842d847e58fce1f927bcc861100f20ec4034f778de61d327bac74d1ee7153c0e44f718eca3daa1b8c2db06e13dbe1f78ee89edb1d7c7b5c59d0b6914a60b185289ed317c40ff4f6787aa3ba2197c50f065d3d962cd85030b653d8e2c387289ec30c146db4f5f864e1f2e42287ca909b213c42687169ebb16747adc6f90e511f063e088589eb30f8c7abc74d0b0e07227aac04302ce3d4e00c80bc8c4317ac3104f518dfe0fbc3a94f4d8a1e14a27a2c4f708fe12d279ac5eb0ca9149628785248117050c17540898112001c0454f338b3a1ca233ac66f0cea1772797c2e306dd3c9616d8e789e470b8c1b94f1d87b63c2e0c281c89db7069406b81c698bf18d411c4c5d90b62162626c5a70dbe0ec439b4c378b4e1b7c1e48736985710f423b4c01909e2132428c8511802147a609c8110e2a21144284c0b88b2203e407884f0fe13006422881090830f9c0c28ee88f7f169c37687590f7e1cdc418c84d105b213c42e47db8c121d2a3cdc8290f351e3e427878e8f83216c3ef47bf8eb21ec637687148f5f05e477447ab834a07223d4c095053a3c2a3d2c0750edb1e9442387768c2b185430985508c1718ec33e46038dce1d32300c1ef0c2a2102196c1ef06920cdc2a88615065916f62e985d7028e0bc2001c025183a000c30543cd808602f216ec043012e02d201cc5eb0cad000e6098c59007231343d48039189a0f3463286b5004a30742f382ff04ce07943b68c3705ba30ac14982910c02318c605808f045e1ebc42187bf105a0b8400185bf0496180c7928c6085bb1db461b8039189a0f3463286b5004a307417f8c1318b2099c0f2832105ba1f0441887ab0f6216f4605829718c618b43038c5c8b7b) (ReplayFast.packedGroup 6 0x98c72c4469808217bc2348432a24f18d42fb8656a1fb0bcc18e4c278bea17e43934c15984e089410f82291829309e87e82270436309a87ed0fd183144966d8825f19b1448e6d7825f19ad44862fd83170dad447e88e8e2b1b7e08fc72b511da23a09041298d96a23b36a41238e12a23718ec8334d8f9b1e36fc67182551cad363e6c78cd104a6328a6c7c25f04b236a265bc5a30ca21caa01ec03d010d326e64d8d8f1c36097c65b4d8f848e092466d4c9b9b1e36cc1268c9aa23344646de824919c144661268247194132fe7148cbf04be365288bc1c10c4d441e88b91071972092c64e510784a2441a88bcce51b8209247165115a22a093412f8d98a22b330c1238ca4a22717dc3935111801200640b4510f800e004c0b44e479c8e091c6ec4e0d8436087c6d04cf19c1a443c71c824d19e1443e1278265197538367478e2504a233726d1ce0d1b46091c728510d807e442e2fb8200a21313d42d849fd8bf607fa491c9fd015a029449149fd91b602a44fe510784c63642882c04503f9440e00680b49f173e2c2a08f70a2030a3487fc63b046d43f61108d80a1f7025c86980b4a1f317dc0ff50f7808605ba87ac595015a06f2879c5990ab616d2381c1a706e60dbc38181caa1e3012429650ef8092013429350ed8b9200342ed81670da63d32875c5c30cfd43a641c86aea1cf19243258b18a1cb15b426150e383ba262a86ec1cd0b0a153426f50db90c2201c421504f88fa199424b904f0e693b962ad859921b61aec77290dca1c31aec86fc5f30da5436629290d91e99437636985f90a4d436e7a68525028643660258166a1af15e42bd8374a1ab137426d854d0b0a073a869c043008e149a7fcc66b087611f47fc873c81af430c06b501d986606346a4453b900e14ea23cc375203a0dba06bc0d70307430c0e681cb030611e2868c6e10ea1433e3778714a19b024407a466f8e9a19bc3a750cb8b0612ca864c3d5034e0dca863c1a7039543162e986d6a187068c0bf81c8864f1b7c19350c185f60c9a7f2c1a31fc942fe11f8e4ea17b0f540e550bb9f761f3c41650b9807602da85bc47d098d42d60a98d6ca1671be41b950b182a225527fbc1d11495210e276847d0876210a7f0c4ed08fa3f847fb50afa13642b60ee8940a1570f5420750a983a229ba853c0df0395426e2cd909a8a3b13b428e4d7189fa16da688c1531a2207046b84f738ec63dca852cb850cd22bc2851c3df01be0732850c6670cca2b927b9cf730b6a3d662a085431eb13dce2bd857907c63dcc1f1874ca13f0f7c0e6509d8ac214142dc44578b4a10ec22b509b8a0616da84cc6ef0c8e1c5a84bc0ef039542562428588a0d741ac0e150938d8a35c2848c81f10a91f1e28f87c70615423e2a185b4a1134224848908f1c16097c65a5091847e09541298cb8a11f091c1248ccaa11342246d08c99049a3632844d089192e09646c8508d847e095c1298e2ca117091c1258e58a113090c1208c9ca10f3d8430e85cd0dad385e72e8cd7049a385a842c049210717ec1014a5994b22c9c59d83c11579296652c8acb077628f252cc3c507720f1c52c50818dea1caa83fc0e3026d117e235845f0aa141c626c82a709ad3d862f690709d0f091c1298e189bc337847438f611d053a1e17d82ff1b8d37866f08e871d7141f62fb8202a0eb262c83a8a4aa0f7106c7d9485190a21ec283cc1d7127541de0048238a0eb075c4884e8785ee3a1a3e3cfa30f8d39ee6af85191cf53d7e41683bd02e60b6c36f8f5f10bd1f260b982db077a1b7c7dd87c9064d4196832846e82e31e4c3ea416b82e2002c0b550738aaa3fda10ac099042941c62f58726a0df1bb4407506d8c6a1b1a835d00f099141a637883c10e6d419e04a8238a0cb010478c5063882e1622830c53f09ad417e3628f8ca0bb0f048054f23834e3c8a82dc04504053e363778f8c8ce7183400382128cdb19cc33685dca0b317d421940e7834a039c0e350578cca1bb462e90270e7203041d181cca0ab111c2a8505382a635ba828c6690d5d20964128496a09f1ffc431504d82ea3df436f881910bd412e2f68eed20931734369504786be1f5e3eb8856a08b1ae43695043812202d2820c6ff0ea540fe21e84d6a07b15b424b503b85423bf281cc47d0fdd40de2a0854f033140d60238430a067011c2fc8434a06310ec42740dd81ba008a817c0e501d6008a816c2e90d8140ae36f8feea05317f478c502798ba200437686650e6a14d426450258c5e195a40ac75f1029408e1fa81c8a043201c430873a9817106c2c68c0b1f65407e0238432a03b1afc772481d8b4e05cc36f881d10c61cd280dc4c31ef21cd280cc0910171405e2c184baa02b1b9c1fa87528107015c04150138026059a808c6ff0e99403e4038798a01b3f042c4500b8cce1ce2804c041007612da803c4b3008e10d2802c04301691fd62b6873488af14ec3fa8456905f156c41747038e0609ea801c01902cd18e6008808289a718e42698484a00310f426c4fff887613127fec0410861061e2f986548303061c0c04ffb808e02f27fccf7909853fde20d8fb309221ff44094ff589923de439c44538b1a106c2298fb29fe7207c4314ff189861aac41ec77510793fbe37687369fdb071c0d383f89fd7191c3574fe98bf210ca7f3c47f09ad1b6e33484c88dab1b6c2e286d49fcb))) (q (q (ReplayFast.packedGroup 6 0x11c2795c4151e5541962ad90d323bd30ae27c843d0ac24194615520388321b0c8cc520189fa19720a8c151182547fe11f8dc6a3fb04b409082aca3f71d9c8794b418dda1bbc5a051f988fa46d28fbc6cb0d9219d277cc4fb1df1403e27280cd0386403c7ef4573900e15ca8fac47d10021fbc298c531109d47ce2e485db0da547c609c84cf026141262e090489f1b411c7c651ef8b8e176436951ed8c2a084a76ac5cf0bb21ba476a4e078b9e10542ea84171c0d25be2b68492919f25bc03788cea05301348144c27984e10ba7a4c5c31e91080e18a8049040547ae32586b288db11b4312507d809241f28f4c09101e1479e2e185c50e09050e0a182f0a3cb17242eb8656a3c71eec8cc51e1841a083c0318614a3bf156c1978fe922f94776232883b0865126e31a823a892b12542b3849a8ec31d848e551c58ec60f5c8e285b4a337466c4294fe388c63f8a329c14306e5132e26585888c3b17ac30e85cb0ca5474e2e185d30da5437e8e990de92531ae438285c32089245e49483c30792245a8edc7630c070f7430151d98b86174c3684a918dde1bb454851d79e1e02542c486fd047547562f985f50a59474e2e285d30ca5474631a823681bb025405c40d981b203728e7c64d073a1c4a8e6ce331c32094c6ce51cb8de61caa8e4c0e309b5471e1eb8ef4a0230f5c80851c58a8240428e1c5fb0da50ba682286d305d20dca862c5c3218947061f08f8aa37f08b41b051bd907606628ddc4051f261c4a357c6691fbe20f4357503d89de19a47ef883d1fd53f7e33490b69857158427c8c2a8ad315a438b4a3f906620d462e87f90e6e15a62b4903c87e70fcc51f4f778ebe3dda742cdab21163852710cd2f1a36091c69243599c4238e474283591d1d38867ef8e2d06aa38827efc35d06ae39f276ac4150a221542738c64b0d5d39162af815d1fbd0b96172814899af39c476a82451c8905de66b8519190905260bb81489ca7394c72e85191aa93a266b28e890a323a4a7d3c53f1f4d46e623b84710bde3c628dbc057007602128dac5090b1a206a321c83d0d6110762768643083a12428d9c6650e763de485b51b19ed615048d8508f839607342bd908ea3631bcc1fb874ca00313ec80051af8ac213e42d951ad839a072c2a1857b0b653f160c28fc4a35713f48d391a98a7e16ca8d3c0e30cf213728d2c4fd0b6614fc2a184d90b0a071a83dc58d20f5468e2e881ef03e2175c33d82aaa133164c84c50278eae409a605c5551815114e2aa8452908f1b7c423417f82fe071a845c23f2115188e0ed8622a2f71bb48bd51098b3644228d0c03f03f9408e0c290229e470f9c79140bf83e202fa8cfc1791ecd45f62ad917ca33b158c7b8508586364212872c66521ca1ce28cdc8390d65134e2c4809b09a5117602e845d088d209e23e8826905311f42c98828a327069c37c85a30b1146460d381c6a09f0e0484c4fcb8eca43ca30fc5cf0b8e187a609c6c51826147a763c4e5209d30c620984171f9530b68c89193188e30c43b1918b232e362445e88af08263b1c61688b52333156c2cc8524985b171c20985d90da21b4c2ad85990a4e058c616518b882e175420a85cf09fa462c26c4ec78c8e173c20985d50cf622b420d8ec71182199445951978826105c2cd85030965362620984150b9e171c2b085050c3e11ba618c5cf0b8e43cc84d909d0c3a22f44578647186222b420d88b49863104c76288ad0c36225260acc15186208841138d88a32b104c2ec85c70abe149c29281630da5464e2e385d5188e19528c8c86f231f074c442518d8aaa22d28c5c0e30cfa135a703c67d09bd361e2c3872a988f16743b28fa1185b21e40e88884982b31a470382191bad208e60a8c471046361c1118c2ca233159423a4cbfa23232fa8c4c1f5220e098488a518786ce16228c2c3d9081d460e0568c9ca3031be439550bfa17e36ca8bfc6e722fd37be03f856508e1311e60a8c471b5208646f7517f82fa15423f9c4e71f5e1fcc3594fe1887616542ac841b029e3ecc229880d10023f827f5c4ef1fd545f62cc8526a2f71d6462646378c1218dc2ee4719858a45ea389c7130ad21c628bdc6490d5d1f7604c863b0fb945e621a84b2a2ef025462f83d31e6145d600880b4886f011c2fa8436a2e719945b1492992520eec48f517196d219ac5b1516f812a317a8b6c1f303e20dda410c1e7104145ae2e58238a2d307c411d85d50045459e022910aa2cb025411a51638be24586022820085c31ad4170515f8be2457601f82008f4701d43bd87a2a2b7172c32b5159862e1ca28abc05b042545563328ae8a2a71844107515180be08328a7cad1018a24128a6c05b0421452e02d820ca2931834108514781fa01440394f4f9e9e450254ac3c3152928ce1d58a32a28b0704067513b80a644ea8a1c6110421450602a827f227544fe1db8a90a27b0a5c340513b8c0e082289cc8fd03a6276a849c09101e5232e46588ef03a22372341c0990d050c960a9909286470c9429c832283f7026414d8238806700cc20f81fb015d44de31a827a8fbb0a8411c477d8fba1df289ac3df214d44ce2b18f64a26319ac39c50198d760bba0c7c03b023a406202cc059031e00f2806c5a320194176378905c95732ae44168ac6a25f06141ed81cca25b199442186df204144ae2af807902c20662894cccb1b42) (ReplayFast.packedGroup 6 0x162c2bd85790ac615cc51781d51526070c3b1874f213a16e432f8a9909fa106c552843b105115ce0bc81c72366037c6f680c1154a29e454685a508fa3f7c0cf86ef0ae516a65568171155e1d5c3768599155214242cd8a9f13b6162c2bd86470a3a2a6484e87671522070c517865907920e8474741c393b615ec2c5859b153e1664554850902e22a44517819d0b5215dc1d19267151a0f441eb8a83155e05d437686df0eae1cdc42e8863236a1e6c23e81c3154a030477b851d1531499e4ed857b0b16166c54f8599155214240b88a91145e06742b1838d24ce0d145415267874628bc0ba92670ec60f842dc8a7909fa403c5525267945e2abc3ab8f7d216b21746009098952346cc8cf8f731e3a3c5489a8aa5151a2abc5488a83074629e42d2847d0cd6067c36f881b10ba1cf20b8c5991552166c54f89db0b1615ec47e81e1014e074c5498a2f233e3dcc78e8f15151a2a4454183a3033e0e341a38a7f02a60dc40b881bc91272ab444985630b6613847d08755155a05e40e381c9018210245499267154a42d489980df153e29e4866c647057a1aba85ac17903923e8420490b51525225602b90cc9127069c54689db071a068c7d0889311fa07845498f7308120d1c1a28aaf14fe2a0c17583bd1e49224e0d38a8d0dde276c0d281a30ac616cc2708fa10eaa05e444a8893236644cc7838f83154a2a7c54c8199036614745578aa91ee646f40b180d707ea0d226dbd267154a05e42b18db71f723ec42ce91331e0e2abc3aa85b3153e2a64332884313b6202c40387e510c249ec0d38a8d0de20eac39c527ba4ce2a945578665038e072406f812702420e8c53c8681057a33540dc8404a4f304940d181c69b6f23f48ce8db7152506be0d784e709ca2a647e78a9e835f1d945568763155e1d5493c8a9f03662a6490b8aa9035e074451741b38c8e11f42cb86650dda169c21d88432036200c29987f91802206c24b81b30e2d06be3b28aad24f22a7c323847d0b2e1d8c55786ed0b4e1d542848fe115323c1c2bd8f1d226a2a0c53c86df108e3b1c42e81af103549e63b18aaf0cca1d9455686ed0eaa3f3c7b2921d1532154c554843b0a12203c40e8a7f06822a0a933cdb711fa46ce27e9266a16b23f46dbc1e113b505ee0bd80db038d358e27291b29a8742d46b18d4305f236da6b1c30305ee358a85acdc71ade0bf47415021803a003c05c469d8d221a7476f414589ca4082045c2eb011605140cc477d8d8a42d211ec0990479107e3be841ea4ef026411a52758a2a143c0b751bd8abe05848de5273816604e207ec051004e03f403a51298bc2208420f87eb0f4d2a5e8948a969f2b157c7ca52718c7a08ea263c80118ba131a937c76321e549b61028284a4d70c5c841420980aa09ac1045129a4d644a4129825519c944a69358cd304be44a2935c26104c6095c6654a97a4d62a5c64c826522512a5e12d8a96a4d736ac65282591b81185630a9054a4d31bcc2ce875f0e513b8e31e823682ab3b8c0aa4fed8282059a3fac1791fda4992263c4c9098e14d43fa526781c246942bb857b09b215340e3526582f20732700c3c7040a3802931c6ff0e951efe0a9839b191114be29787be8c7f18fc11c51b18ebe46c27efc4e51fbd413e3ae904ea05b1b8c816507b8aaa41ea8dbc11d236d05fe0d1817ea1f7143c87d50ed803e43b2843d0872095415e3ab90569ff3138c7fc504d8b4e41327f0c4e51fc1413e2c9904ea45348a425a4a8980d62a22930c6c516a5497e1f69040a4bb0e7492b4a9784ba32723fec6c50ff923ee47d806d152d49562919254a4b71bb438b506b91fa01b454c45398e721cec2b885390a6a41aa872c73b0a6a439292cc66515cd110e22184d8a4af192438b5255830e12ea91ac4fb2469494e2a1833ea4a3193424b50638a22418a927c24d1c3148863778649244110b62168526a49b0a1c1b7524b81121894411524987da19ba923c6e707ba1d42776ceed10b940863329021109d11564028fbf08a949160a7851ea487003400f8166a3d73d34296855d0f753bb67bf83608fb70b048f547258fb618847768724a4370ebc90d52418a7e136289fc3a9227d3fa62938fe91e9948fe1d483b7140948f602481fc8353056c0d4523b83e607bc19f523987da3db42a08f76a46f087489d5235887a469a919c1f303e20dba918c5790e99115621d84e308a948be7228022a45b17d42f985248f8b19a43e2522b808605a2914c5f50ca9489e2e58654a44b05d40e14c138b1e304a911c5c90ca90a0e33482828db710ec36d47fd873a1ff2910c38b0e2d05462c78150a43f1d9c84e42e5805607e20d4c1a905c94876281865ca4370ecc55a47fd8c921c4a3c8c49124061c422b4c7910f2a1ff442b8568a063138c81851a98b361d9c7d04425884a11ca75cc6d51d713f9e2cd84f523523f9a90cc4f50b65485e282865ca42b158c2d94a0388f6130a215c42b233120f61c88a028f8b1ac441e84c886171f14185494f8a4e253c7a652139072214a3f1c4d50aa11dd63ba87e292df0ea41d78af8902720344098c5d0ffa25bc39b43e98dce0fa48204ec39d8648462fa842e9f273e4c20251b9887a13ec8dc46cb8d961b242ee477189da1dc2907c56109f216c2906c63f0909482e1d78e8ea41320d435952078b8219fa197c55b065d48162b0843d09f2)) (q (ReplayFast.packedGroup 6 0x279c40b875715e9205e40b8af5205621746008acb15ae0e347e7909915bd205e0b98559102e2bd428485a70dbe40ac42f881908762b9a40bcaf515da197490e84e115ce06cc56f453b8f9e0f7c1f1853b15ee46cc7b8876515d615842ad909b15b62bc45718fe113d514ee92c87550b4e1f3c1ed83df236643cc84e909b0a762afc5748aef15b22b840b986df0a12155c2c6843b0836205c4048fb313d114ee3aa909b213a43cc8d987cf07b60f7c7b885530b4e2af456b8adf15ce2bb40b986df0876210c284853aa4b30f541ef8acb23661bc43e78bf587c60f7c34083db157a2bcc57392591ee21d945fa85530ac2207421d8ad68f9f0f7c3e7897ca2270c5c88982008f9f0d1c1ea83df15960f6c1ef8abd07be2acc1f183df074646cc57387cf13cd2b56879909d15a9307e1ef840921e62bb23e7caf50cca1f3a157c0df1faa44d485182cd055e16040d285430a9e018c2e5861104760ab2157c0df1faa44d416682a9055e069460f52b7837206dc6474f918b463e427e3cfc720b94ad6430880720614ace7b885431ecd1c963798724a563161425952af87ee4ab606f9264a43f3c1c2ce921ea5570a5c169527fa4fe3202954c4e50c8e1bb422d8665212e212a953c7f7092d42468489098a54b3f3c282909d081a3ea27a9c0431ea605a27fcc6df078e3fe2951c7550b714a862cd8fa0a53f13f464052078c5e481c8124f17a1de420a30acf170c293eee14592768f9f1b7c3788fbb0e7b1f3c39e51538b1e454a608c0711821454e2aa851e86630cc48a94431809610c294ec55f02f2427c8de8ed5205d4a6e00e8021035a418a605c071029e302a94cc1d31281115e0388456a52f43e44fe87269e4b0e947924f8185b63e0294ac59d1fc71d547d04f0984e6015478480cf0f121eb23d9c4a71fc5128602384a0845f023c13c84c10f6608ba8a1c29322854a4e0f4808f00a21da2948c55f0a493c9e01b8f2685c304f41704951852a216a466c951014a02b4466528fa51e02940548a12a51f24e405688e082b3146401b813d0d6a0c040ac4951918602a44a8528d89ce10ec7fa5285a50a41ea878c04d21e14056811858720294a2e06f8fc4899310ec27484c89feb19ac7fa528987d61eba7d9c14f1f654a1e1e08f7aa50b2034400903089a73dbc1f786ff0a9e134c0e54fd19fa21c5a922c59124894a0e2cd84f509694a063b285b6a4ff16743b34f8f9f1e06f284fc179213d49e60bc8edb24f23e0a93ec3c10cd61bc439e527b899e1a023a9c1a70dfe0fbc1ba41cf87ee03bc3a985830b0e137c2a681cea4cf0aec3348284a4c33c3c31a8b9904751bde36685a10eca20bc8cc87270e5217d425286f70cad0ebe1d783a9164d495e9308b5886f307cc0f88378a44f144c178521b82f2071a3e2c0c70f89486649782bf15a523e616182c1058a23e28eacb1b0cd22aca8dfc7750809416651c8a4a949f026c07a4a3994e61b145374a37a0b228e452783a7146d28e61d283ad147144e630d8934a22b05c430d8b6aa0b30ea490d4ac18d8a2ab255bc2511b19179e2e0922688c347640c3444796ce2d943628b0e80bb118402e844685cb179c17244cb958228ec1dd8ab6838b0714265442f8bea129432c9059085e012c879871f065d3b9e88a8ee71d3e1a1475051159d463aac34d8eb0a1174454846908b1c1544566d08dc1048a3642883c3d71f150cb68f08335065943960bc9190a12f200462e884f0a6b14d439a50478b364862805c5970742495a7f9c5410b693e362bc8fa09ef7067c1c491be9e9f1bbc1c591be9e9b1bb48054ef79f6e161c81144d389a61d4a266c563030a1b9c1fa90231f5a49943d585810b6615442668f9e86c3067c1b047158dde411c38a4db78dde0b6c1c38f8c9b6b1f044164d619d6a371c1258e329a831b8442d483b9076477a657c6ed0eae1cd2499c23907a608ea47dd1d50a5a3d34257855d203d233e46788fb00e201ac49948cf919e2692642c5ef086932062b185b898ff0dac7a0445f88be1892554c543066a018e300821300c61542548cf4f03f10c1605a8093038d0216008800901090bee17d8d3d036a06dc657821719950bee17d8c7f037234fa17dc2fb0372355410b8d4685f7321410b8c8085ef0bec5488aa9060a0bdc6b04d3d836a06dc64e42fb85f634f46e283011b6534f617c83071b690bee69e8d3f05f63502554ca911abe0bfc6b64a9186120c0c17e8e809507004400480809127441c88a8265049e325a35ec6b70d7a0c720abc13d02ad11ae235862485bf1ad416f40358bce0c2401a81f88f6703443c487b290c70024100445b8eb2496a0d7c5051ef505c60b88971035e116a3cdc3df212d06be0b88971035e2a4c0ef89da8b533de489841af82e225c44ed81d1145e46cc55281af02e225c44ed81d1145e46cc55290f3213642745548a9f1fc22a622b9c3c92259131e1f18f8a838731744008665098e0704872417182e246745498db7145e07544ed417182e2224c517913902e2224c51785630b6613847d08aad22663c1c27e8a9f15322a944ed875503aa06cc5498763155d05c6556857b0b16166c2cc89db153e2aa4284817103862abc2d485a70dda1d5c541817d068a2a4c0ea8a2f038e46cc06f88411f0a2a9453c8a8d074611f40cf8ff32261070e0b88599155214242cd8a9f13b6) (ReplayFast.packedGroup 6 0x15fc1b986830ed609645ea8be7175a2f7c5ed8ba905be2efa3b5c29d21fd0b7e09e8321043e47d43b582de973f144c28886090be217725cacbb1091e2eba4ffc25504b22ee24d2c4490f1905b65e08bb51e1a2f340b68bc11dc22ed20b6cbc1176a16042bf850f17563c4c5e3851902da2f248b18f69173e0c345e28bc306ee06ec0ac838b13fd05b65d58bc1176a3c4c5e3851902da152429e81990a8a14f40b6861908ea2e545e3844f0a1e06344d2416d97822ed401f85810afe143c2ba926b179a05b45d5915d23423c4c2fb830d178e2f2c3968bc517860ddc28c870f02b20e245aa416d807e143c28a8315032605b28fac605041146961369236978346945e091f5173e0b5c2ba853d025a16ca8fac25f178946d610c8a9085c30d4c17050bd889e42f28d2cbc10aea14f420685b4a32f1c7c23051958a26143c36b4bc19782094c5e2519380a2041c03a518f8a7a16228c6c4c12282462e3d6878901a1461e1208ce4994b32948c38cb5049e332a8c3c26504a2382a652ccd31c2a093472c4c97992e095412e82431b31325e64b8ca5047e330a64bc24504ae325a8a3c7bb210a14928a1c5c10b8619f2078c017003a03c2895c14b20f544a63ad875d172513462a284d10b11291e50f86c5143927be4f78b0903aa291a666c5ed0dad0da61b4918682ef05dc6664421889e1082554c54f155128de37f9248899728dc26550bd805a44a281ec2bf20793ece0139146999f045c6674ae9a20e2ba20acc5e502b11a762ab8fb286631a9434e430185460cc2170c30105c142462ab92449e4f17947934e079c0e1312839d18b0989419607091a49df7027c906463f813e18fa618cc31098907ee14d8efb0b9607ea831c5a523e91abe27286aea07b031c81e505f8b264942816c58d20e5163e2c7905e9ef3166483247358e6a3de4264502b82f244ac06b4faf8076410a7a8c70120593d3602d91429dc3012418a81fc9dab26ec0ee8a1e885b167c2164ec983e2430c7649169046a005c07581829d9307c4004801d0132060a708c1ff03fa170c004823a9b13159403e8198999f04540878cce8d070a843414d7b8eba0ed47a641cf8cf2073a623c503235930b62cf925495d70f4c166840e917b16742db485b8a82216a293cee11d9214646bd431b8a4a0c6c29348b58826003c010816723de14aa459cf510a9e3dba249d19d205506c681888030ff2165423e85a508364a148da81b109251cee332875b0e75226e36f8cae90f3199436f87348b9f186c7d744c5898a228c43c888d0b9e105c288889b232617542e38655232d21e644288b303a221e244dc89b116713144518563116622340bc88411bda3b52459c88503aa30b4454489b9166226c2e748ad8a3235a244dc88510f222bc57588a91b1213944568fe1116a40ac879926f117a1d540d988c08b9f21bc2e7889b10f1203e0d390bc8b9f21bc2e7918f1119173e26288a3003a005c872928901e9131645984c50b9e203c44684c7118219948ce87651ee243cc43c8561116a22b422a88af213621bc44dc1dd1109203e62385cf917a13142e7875711823dcc30fcc2d1119173e30f8885117a0e3426288b30baa173c2e386550c9249bc460867b0cca3ac230fc8bd110a0e340078021116a187c43c8169029e131445985d50b9e35bc3b188c10cf619946b5461f916622f4442838d033e165c45a85091fde22bc26286ef1f9e22b48c6880f068e226a237c5650826105430f846e95d3131c5744d87845a361a623cc470989361e10282b51bc5307e7148e1104a636525fac1e1128113164548bf5110a36242624acd8eb62b325fac8a91166361c5fa8c1ea057104c007802122fa46643668166983f2bac4424bf59f722fd455f8885117a22d41bf819f0b2214247f78c1f115d3fbe37785a508fa42426c3c8a9116622b444288c10eb62b344308807108622bc5758c1fa26613125fac75d11792bbe06f921a95d7077c43c44c583c221ba13cce331cbe091475a426f89c611f421d9031098a09fc13782791bc52ba6379929a95c745f48429198912746244494ae19c12380c2608d1e95b70e3484c451b8fee203424887090a352b361d58ac688ab106c2ab92852062063422a4ac78de2199439c4ac38df22b0a0a8c55707260542562c55f0a4d2b0e0d39062957f16648ca4ab587be03d24f4c57b1b0d25ee8699042927b02b4052893c92130a4477d49038b3a16c229dc7ed1e69125621d841b10510f8e29d83df07c63f3c56b43e387be14ec1f18ad715e615847b843e387c60f7c57a8adf092a0f6c1ef89e70eae0e3484c884b18ba20b455e47cf8b4a11f43f792a68a770f7c1f18af50f9e14ec1ef8757120624244f481dd157d240e8ce83df0a76241c481897c8f9f0f6c1ef8abd092a20b455a897b10ba202424a86f1183e155429d83df0f9e1d942ce8bf50b6e13d456f841b0b1a3ecc4f347cf83161f3c4844ab587be2ad455fc97d233a2bca55ac495105a25ee60f849510ba30042c79220920707744f3449588120f541ed83df156a0f8c56786df0a76240c1d190f3159225ec7b885b90b6a2b344f084e10b16166c37687571fde2b1442e8647014e1fe47638495158e106c27c8ac292f7158c4bd81dd13c120666208817821630223e7c9e903ba25fa29dc3db07be2af48d9853b0f9e0f541ef83e30746)))) (q (q (ReplayFast.packedGroup 6 0x122c2ad8f651e0e259c93884ca903f002480147418da6408c4c781dd12311b4e46581dd03a6258213bc6f30dfe08f41d484b901421bec2c386eb0afe15e444790f30e821cfc3a18f1504ee1002265ce311b221b4c2f99188891708ac245835d1d261b4c8e185f3231236e2245ce812386326a200ca5f06c7074c4974277a1e61d542af85b30802050c0a5838d033e44cc78384fd1212259c41e8bd71cf22f4c73f8db309160d8c1158277099609248fe8cda8917165c3ea87cd0f26207c42581bd0e2e122c5af4967a386478a484c17d11a7185419f488f911e1bcc11e83a909720e3405084470daa2fa45f2838d033e165c2c386eb0af23e843aa8743219e3c5442588550fde3e8c5b28a5f02a614840e98749091224bc8998b5e911f0284587483d961e0b6c59447eb829a35ba25cc0a10dfe2cf411e85790ed61bfc4cc8f7303a2295211ec4b9047a15e43b18fa112a915f693786d4847b27c437f8a0107520e1c379857d0daa062c50e8a47047915f693784b9814228221d4c57d09721bcc05083a916cd1dae3b18fa08a2317bc2f685248973144425c8763248e0d32288c76b0a22028437981d114c11dae7b9858720460d2a288c6f3137512e625c874101421bcc2bc85111f42268a288c5790dd61bcc32f874109723e847b9896703a616dc8798fdd11a6138428184fd136e26a44d681b1136512e605086f30dfe12e459f8f7303a2295a25cc74121e612e209fc5c10afe15e486c8525002604fc213905489731d042bc8511035e062c0b584b9070a053405086f30b6a1b5425e8f5903a21a2e3128a390c4e35d2288c18b02d612e41c2814d0e82028437985790b6a12f47ac81dd03a223ca25ec6d5088e35b21d4c7631f19028605083a909731bcc59043a98b0e12f41d485110e863c521d4c7eb0dfe0ea4050868b09721d0c288cf8d097912e637f83fb014212e45ec8511097a15e43b5859703aa07845218a3511d6067c8d5913314923fbc4f745118fd612f41d486ff014212e4288876b814227c2288c5630dfe1dac28885870af207540f08fa10b661d0c7488f1511d619a427e8a488fd712f42bc8fe2897b0ea425e476b874e0eb457c468b948225bc52143a98b0e408c05089f101420e4e0ea8a4a84eb05ac17b423d8a2e05ac6b68153216102860508587204615e413a84bc81431bfc11e80a1075207541c985970af229540cf81df03c225944788fa10ac644cc3aa87430b66299c5ec84fd1fde29b21d4c6ff14020ea43a185791f4227342bac1d912a90ea6050823d072615e45ec89cd034207640ed895511c23e842b191330eaa16cc50984fd0b263fbc50c42ed8aea37d2050c58705da408c37f80a1139a0ea450040a183aa161c17690230142077c4b246058ab6253a050c6ff014218140ea8a008c0b0bb4050858720461daa050c58705da408c11e83930de61bfc1fd86fb0af20ea4050814308021b5451c8d6d07fe39744e686050ac63eaa302c1e102a606d44a0812919d110062af894e81430e9c1d4858705da408c0be86e7074608f41c986f307f615fc2bc833f07fe10040508a39139a28f42af81e10c0a23c2050c3a302fa1b9c19f857f01423a0472e835d1c620a1c13e832d032a0bda050c3a302fa1b9c19f8587204648ec37986fb0b0615fc2bc86d523de412436991c30be6157c4a791bd02ba45fc196814b00ca008c34582871212028405189cd0e93165c0cf8f8f1f791a2e727835d1c16025454b42ed874608f41c986ff0df6161c176868b0e923c9425e8f1514a11d2634587490ed71bfc52a474987460fec2c381c902f20d2a345c6ff075d1a0e0ea8a728c0b3c1c8d58614847b15f411e81d50de629ca288c7490e823a52191d2290cb108f62be86ff0de6161c11e8323039205e40ef899a86471bcc37f85790e86077c7d0899a847b15f437f86fb0b0e408c17686f30a2215e411e82db0c0a1d0c0e48179064518167d0832383be265211ec58720461bcc2bc81df047a265413ac1791f421d0c0e4423d8dfa1bcc37f86eb0af20e941b88e790fa21d0c3a483f70f9639fc191823d1f4225fa11ec27f04ea34ac11e8e1a8afb1bcc50f4575844e360a288c37b107912e61cc838113d9123e28a922688c713d423f90071fad108e323919b209d0c0627e907e85bf05ac82941119f9e1892017c9ff022200bc12c8be30d222f7a104c31f069d044605181110602082401782df08462e540dd846317de143c4ec8519062e2fca211c02f0412044416f80a30aea15f418084bb13ae06ec5d9868b17610b7e5f0868b17c50446088824302da41b42bf857522b10446121816d224e121c83682df0c1a457c104802f0a1e1c7c12c8bbf172e2eb45f18be70222009c8d280530f4e1eb43f5877b08461a0a231c48f0d162fc2104c25904ba2f8412c8209043a27fc8868b968413082412c8bbe88931124312420993fe090c0b6820905be096412e8be0860315f4287857520521e3423184b885bf07c428985110c6a17dc2ee42098c1a0824114825917bd08261048259172d08262e0915c805f096401741eb843e47d2017c02f04aa2ee2017c24302da18ec0f88b9f061a0b7c14f830104b22f545d68bdf177e07ac09e802f043e18143ee8ba9011a09ac02a82090f4e223c397468380ea26945ee42df862e0c34121816d03e218ec5cf82f50b02) (q (ReplayFast.packedGroup 6 0x485c5bb82f5148e41cc8798755148629cc2b9834516712bde56a8b8b0cd22bda56ac66722a9293e5278ab79eaa2a5a527cf79152d259e32e84fd0b32156c90b850f0f7643bc4b3917d2332174c35c889e949343bc8a3908323d5291e2e491f30a75290e204902a9483156c86f922d0a75010678e858507b63e140c291b3098a3d9484d85030a8248ec06b80b3096a010409cc40d02711bee2b186fa89a301842a2858909a2293a51cd17d094e20ba51acc571b8e089c757425199d63ad41288e32826b04dc01d81349447258487b49ff8df23d6c1bbc57b06ed27be4f789ff04a6095467449ffa24639724f7cdc51b5e096465449a58606397411f8e30860f34ec1838dae9077157c0c9883a9347307c4d28247134526964d28dbc8d6f1adc37449eda2a2452c09849d98426275e0038011017926fe6208247186526de6aa823f1a990c0e1238253060635224d9c53f0a82185a4d4c9a91c66096466449a98486090467549a5983e09046d349a39c5208fc72a499fa39a267c8ff8e5e933f3a1c1208db089af105420b84d709891b0684586c1133e090412d8d98933f36ac1278d8c8d83422c84682611d091af604a823a85cf1be417386c90d7a1b024cdc095126526568e88ee30e55263e6bf8d810482360a316c62d1bce08fc6f5462d84a6091c6f1422f8c5a08ba4c2c985224a094c12c8caa930b33ac6e382551cbd25fe2d291f892ef385c4bb8ce9048638c24bbc2590482331a4b7c96f043e0874601496f97f208a4658496b97f632b41108cd092d332944b4896b0486461a4b5c9691c5a0964661496984b609741228cb892c3006400580bc92bf40bc0c1495d813a256e2ce918f1ee10c1601d8faf060918de64b8636845b067c116494b846a49dc04e81c6845b1bc411683c11dda41a248cc765213516862d0852c91cf3c5c29246378c6e239c1318ab691cf32641258cb4828f002c0a38f429197006400580b4918f17ec82d48c588fa40b244fc81f1fda425242dc85b1ed5222627a85b690ef450c3b78681228630aa439c7570e7d21260ba900e82df43cc0b7483d944625ac0e889d28fd702848ed47d19e2a15ec7d047c78f8e1f444ad47c78f8e1f4446247c783ae1f1a3e8c7d103ae074446b47d191ce07744df47c783a6252a3b6c34701111d0e3b385b68e7f20b41c690b48e1313bc323830a8df705e40cc46a187c63c52345ccaf1f361aaa33ac59b0b6d18de64b8dab1c2a0924669437b8c6e0e441bd8a008c6f27c41bf8b02875f0ebc52883a514a906ae11c863f046e06ac2c4456fa382441c11b453ba332212419744b98c8e1d7438940f58542015c2678125013203d21eec0730eda44ea1d4c249049a2ee219fc5c122b50c962ce91ae861715bc2b88fd1092d0a9627e91c8847b0b3409c413f853604c2050c0a106161d0c09f80a11ee61c24185823d075212e437d86f30af21814152905905b307444da42a58af2181436a838d136a05346b6413f81421c2409f830b047a0ea425c838d0a2e05ac15286e706990a9637985170daa054c3628f730ec60f842cb85790ea216d47ee85430aa60d343e3868b05b21cfc152833e85db1bec37e867521a104fe18580a1047a1bec37985870af20bb40f981ed248604fc37383dd2476408c2a1894f0daa20f209fc30b05da028411e813f10e63dcc3e8413f86160bb492185c9014208f41d484b9071a1bec37983250a2e1b140a9813e864b0e3419287550a7649bc43b453b83e6053429d90f3113d14ee16d8d5e864b07b40f987631a850bb6185888902d61c2405084b9047a0ea429d832503a226d44c981530d8a1bac176432583a20f7437986d5136a0c941df897c8a770c2c050853b1ee6259229dc0a1118e0c2c444816b0e1214ec11e86fb0de605343b18f73248e28e436a8d7d1aba1a84352888d1af235d42f586368e13232c185823d1fee262a29dc0a1080e14ea2becc5518ae1c24629453b8dfe1bf411b82d111960c2c050823d075212e41c6857d0fd614ec4af895d12b6192411681f71c5a43e46c8453b8dfe1bf411b838d123225dc4b4864903ee14ec1ac8dc1183a002c0fe453b92d225dc37985870afe15e487c853b1b8a36fc362861b0ec62b5248cc22d077e38923f5c6ff0dfa08dc11e81d1014208f41d484b90fd61d54525814d06161bcc2bc8fdd21e605ac34547eb871a1bec37f87631c66122c11681430fd628d22bec0a10de615f2484c55b21b1232e7b980a089173a542458e82855707bc0f882aa918f0c2c1a64889a4de028241ec2f710e61f460e888888e8749bc0b54741800e404a39fc6c51a21132e0e881d3118d122e1ae8e3286bf0774475430b8af21dac05042ed871a067c16d83bb06be0c2c3e8427785da30a209fc16b0db235b2050c23d0142161c13b813f130a07445229023069904fe13b86f3047a0ea425c838d01421bec2c385790e8620f424587410d86111c78384cb233243cc32e855b243a012c219873f09fa04fa3a1c277047a0ea425c838d01421bec37986ff0af2050c265448b84ee1bcc11e83a909720e3405086fb0af220f424584cb0e86223e879816a907b0c7c1a5448b84ee08f41d484b9071a028437d86f30b0e15e43a084cb02d6122c87944cb8c0a12f40a9814d133d122e13b881f02d6052c37986ff047a0ea425c838d0df615e43aa87490146) (ReplayFast.packedGroup 6 0x32041a284fd14de2bb45c18b37077e2122055c139233a2e342c18b530156032638c8940815704e402092a5015613f439a8c8081572df4377838d01561d5416c85630b6a15e41f091db0e9a29bc59b86dd068e05d41dd8f81163d02ae1c6909910a620e442a87ff1096200432386ef0b2a06cc53888b711722e145ba847d1fde13948188fff092e1074285850d0cc2198c06480cb015616fa0d9c76b0ec60f842bc8c810e9e138432f90630d562db430d8aa2827328744da90ad00821f5c3fb89b90eaa3dcc0d391b320e60f54774854d0a864acc5be89910af216b41bc80d7171e06cc03d8471008e04e20d9c1b31705264602087d70fee26e43aa81a7226a3dcc8d9868113220f54407884125662df47838b8f22a206cc5728aa31c022cca0d9c1b316e526e61ea8ee90a86203c2dc81272155264685090a492cf13e42dc41b3971a13940d947d796a61fdc3eb87650b3a3f745b989b5215a01045be8f7323662e0c23e85a51ee2150c8518681033e144427087650b2a259c4c886f10cca40c44018807103621842998ba524fa048440e499195e219a481888051f7e173c5554967808202b45be487987be03bc847453190ba218440d88070a611f5e3fb87d710f1258e5928b431ff22d3a43cc9b50fee21e45c6889f16a601045be89538e7e2cda44fcf73171d21e63fb8f7300822df40ee894125162e345c78b53071a42644258c5d20ba2bb22c1c19d033e294a1b9c5830b0a0dca41ec5770b061ca2301c0a10c0501060208755254226d450e80410eaa42ba40ec3e3211d1f5e7b982d9971a1d5c5c7404180820b6440e919d0fad207616c8041103a4acc48c89cb215a258a40ec2d900821f5e7e7859b238a2e345c78a6f16e61bb44208f67101e2cdc2a180c10dbe3d942d9894109ea1b6c5c142d985b244cc94c8a1c808301045a9471983a629ba062d00b24261c62020c59b018a010238bc3e324c9010650e80410e2e250484d87358ec62e3a38bc7d703ba3dcc4dc404180822874378873512823d9448c8543107a1c5c41690a3103a264241ec85d1802402c5c64041943a1cd44a080410fef42a44da47d78fae07744b1473583ba26d236dc6650e691ade0cf85970d6d03168998563233a1dac2d989410db63f3c27a834501891f1615f87c4818b2cdc5c78b7317061fdc36f86650e6a0304062909f14dd1fde5c78b8315da031c1e087f68fd70d043f5481da15228723fbcb73251a2e0a16cc2d914391f5e0eb81d312a51f0611a90888f23430c81781cc8e73175c0114717905a417455d471187be103a36dc6f10dde2e4235bd2210fae3d3a345c0cd0db518563e088468ae7137c262452581623ed2288c59d2501016690b855b0b32487402c868b14910166879840d00b10f0e324864b15410cf619e83c31b7e099465143c384c2098c671433d9a02375412f8ea880b316642ad805921a648747e58659152d016602c9217243a3f2c8ef833d063247ca19ec33d242e48748ef80590a220c641a643879df60da219ed217243a477c02c85110b3249bc839865d09fa3f2c2878525067a0e1c8e98572870f485c90e91df0632016219ed217243a477c02c85110d9e0cf48098086867b197427e926f0b82016436792170c4a14441c3855b0a1e0f0c41e4059867a0d0402c452587b6035a02cc55b00b249bc90e92170a7617042e286250a1e1ba4031845d904605c219ec55b0b32487490b853b245a0cbc2888ab680b3197427e926f0b32487490b853b0b82156c2e28525065e012c2888059010e117478280130dd20d0486c433b86760cf430a468b8f760c6a2b9d045113d1446879865d24de41cc90b8fcb243a0d1c5238a43070e13f41a28b230cba138487987550ae6144458b4573949a2c6458a8b1d0ae62bfa288c79116350f0e4118aa90c2a0cdc35b4387870e485c2ad8599243a49bc7e582f514822be41e18b810c8e2de417a8aaf1492186c0fb8dd4878716642ad904b0a2214ea1c3caf9242e3f2c90e82f5148e49bc839865d09fa43cc3aa838714860f0c5bd8a6d0b26191c2b383451669159e37686df02ea0f2461b885d10be30043e5871121821c5a1e1d0f30cba485c90e8af90dda13843aa86650f222dac21d83c3165a1b7c43c901b10ba159c600925c87870d141c3caf90dda197427090f30eaa487490b868b070e1e445b589ab08760f0c5a4873914ce4a2c8978adf01820f047fa4739967e217c7df85cf153d0f0e1c3921d21e61d5432e84e115f21e44345884114ce26ac0e88a12870f1a2c57c921d0b32485c7e582f51482197427e90f30eaa49bc5bd8647103a0e1c5a883d110821fdc536868115ce0f2c76043878dda0e1c84c884b18ba1ce482e83c315ce4a2c536481d8cba13f44d8868b0cce2b9c945881c8fef3f2c90e82f512ce0b3490b85991482293a345caf9243a485c32e84fd09c243cc3aa87f713622cd47af8b510d16199c5738fd5103b29b40e88a188d17197427e9217243a43cc3aa84e115f21fdc59a8b7b0c8e1b7c5b7868b0c362a923fbc6ed0cca1e445968b6b13561b7c21d85590ad7406c2b5881c8f23199437685930c8e11f484b87f710961e4257ccaf91f961974270921716ee13f45c3926f172648745bf8843100a3efc4dd85cf15592cfe1e18ac68b9f156403885ce95f33f2c9378b93243a2dfc32e84fd170e))) (q (q (ReplayFast.packedGroup 6 0xae4185859114864a244788a7307322122521c8d11faa25920a8c2b90dda054424c83b512f928fe1d883ab164d28be53988411671272e1da83ab159526e65258a6714ca29b40a989918cca4a124bcca4b14e61c4c24c49638cce25f245dc34307f122de0d490e5034e036c8b6878e90a706a453988bb21ca036c3c7c1791db646cc262878e90a344b45a248498e0e0fec3b387db1f42037c0bc87d68fdf44b453647db8e0e44cc53383fb0ece4aa494f8a6c8f83309c20d8e9c85730c2c1fd81df03c207544de894514ea1f6c15c837f036e2d6c94487c08fb72c8c0a987b50f832bd48d98b8922662e043349285243e2de23dad28b06910ae68d98b8907f60d0c59d8aaf0f822bd43fa82b9075a081406084050fbe1ed493347c1917e23045579133170205e476d92ad01be0e8c0e38fc30af6068c3f08f071f0620245bc912b0df516962d290388f1f3e0c011815f0df51d261d883b714a11c4e1da83b71479038607090e48c2b0ed43ad82bd0c291ade1bf8fc68d071bc433281b08c33168c7a244638b36118a30ac6150809163e8bd8d7b120115c633484c88a5f36d47e14521a26225fc42e451f87e23c2a24cc75907321644362852f20dd12261da83b112f10e4e428851e86170e4c18588b71f72145c36a81e106f6164428484991222250c4938edd02a61bbc0cf8be90eba163c6098749109621542aa87ef1f4624d42908fcf091224e224cc8b71f720754185839306f6164428b8509226615c416c8a2f14aa299c82c8a7309320b1c0cf86ef0c8e3fbc28e91bb14da299491a89628ae30c2c79b4393916e37b41ca88b71bda0c2c2c8851722663ee41c981530722075424c905914e6299c25c864710aa214c7d1883922a61484532841900fe141423992050c3229b427282c30d650e4e45b8ded06160e4a24cc75d14e50c2e1858343116d0c2e45b8fb9061615c424c8682872b07841ca46838eba07844a1449986161d5445b8fa1190215ec24c8179255e071c76d8121024e049437d83150f8115c618588b71bda12663ae8682892f0af41638a78877f0dfc1cc8b58872b0754478430b916e0efc1858b39157a07545288ded10921adc593430b877e0c2c0f08849072a249c4a186b7120d0e5645b83fb072a44cc32c82c3092e192c3248b7e892f0b3c72c430b872a22dc1fd8ded03c207545398a3d11e20b0c1d6913314ce0c2c24b87e10809125e05686490b221e3c3fc8c01037a402c389856d0a321262185ca67015a19242c88571061614742708a65059e3ea21dfc395116e16442848991077e07840ea88f114aa29cc899819f0dde299c28e8fef14ca48d453643bf8ac607840ea8a7311e244cc24b8a6714da05c405684e508fa417c3fc88350fb61864313807f0a0a0efa4c8c3fb255e4a241fb839503c2264416182d71ca126d62d186f3196e1cac394864f23ee3502229c43b09c6114a424c849164e0eb45654991923a0e9449348b9857a0b2c48348b783be22dc0ef8991133222e44da897d074e0dfc37383f5030a07848118fad202a3bdc0e688d10b02038478389b1134e135427385510b5e3a2a4dac8b72516227a4c8c1df116e210445c4963947a0e9c52a4953924e0e9c48348b987f60d3a45bc1d512c91a2e273868a913f0784468486390c608e2424c3a7074a2af22a7c3f7039e430c262895e839f0fdc0e780ef0a9e0732414c5410a863d5a139c9a91cbd02de6878d4904e63512042c03b010a02da3ffc3f70f211fde2c081c68faf15ec0e3476b825e12da331c61b0d61173e27385ce81db039c07680228cc315e47f942d98ac60fd47c29023202a4994783858109aa45fa0d9c1b300822d943308aed0cc60b645c7875b076a2fd489991b316fa2e0c1bc8b531082439459b853181821b7c6b1437988fa13942ca86670b4e067c82e86f10a610b660bc856316ca3dbc7b68b5305b22e341bc8bf48e6b19a438cc0c709910de63778597033e44cc8d98b7d06f22e0a331cb6503aa29ba330c1b300822d943308a6f25122d4c3318b8f0eb60eac5fa817922664a2c8d980df16fa2cdc5c181c7225a15ec7838b728cc701045b281b30cc229bc9578bf48cc307545b245ad92824a2c53745838b3604e42d9406781b6019a2b4c4cf1f3d0de62728adb0cd20de22a6c59d0a1b1d7c2db44f3907e208220ec0ef09e506ce0d9841c8a173dbc2a18f64892f0fb427e8679234e152c820441d80822d921dfc47708e6152c21c841924be197c4144379a0c6212a16ccb650eba2e320d9c1df136904e61fa81850dce13fc8119015039a16042c384d51f6e16bc2a8404180822872064c565015701fc8dc40418272467409c80c903660d1c09c80ab00822e3416c919f16fa16543238b8f14de2cdc2b38b1e83671d8c05591c50dfe0f5c3a691c70dca06cc4a081390156467c38c41b38272320405584fd15d63bf486b40c9868a04e2055c139233a03240558b5503661d5c7b98b56836701045be80c916aa191c055859502723dcc1a28b57164a1bb436f81b31282029c2778ec7169e0de433382bf078e28fc7f54379959203bc38b41b39ee62d5c09c834502f201045be90a3254a46cc4b18aca819304e48ce80ab0192227a065c569037902ae09c919d16a602ac064c13900822df439882d9068a254c5c640ab81922d4c0558b8f0272160c0208b7d0ec6) (ReplayFast.packedGroup 6 0x6142ad9289093249947e790472186160c06084c5205e228443688bf247622c445586f10dba1b6a0bec59901da05f40c283f1251607840d88fc5218646f4436886f205d05f61ca80ed03be075432e90f3242e299c4b28a6509c213f43aa8595068629b42c781710c4e292c163839102fa29541968a7507e60fa4539865f0c8e109a196c6650c86210a0bec42314e60fcc53a90db159903b60a881b302fa16642ad80ed07f60cb42da85830ecd0cb60be81e103aa4874478417d8b32156c07683fb03c2077c0ea85b502fa241c4be8a3d05b21d9a0bec5990ab616d43aa85b303aa078407683fb065a06143b386e7204640541fa8f05034a07340be8568865b138453988f114ce165c1cc8f0709fa163c53686270c8e19a4213417d87ea0614783901509aa0732076c151036616742ad80ed03be07540d885b51eda25f44b28f6520ca21043aa89bd135626c41bc899881db156c287859d07f605f429480ed22fa0cbc2d98199237a1194196926b107605c489984a705aa0bea076c5290ab6167424b80ed03c207542d985b51f7223c451e8a4b09c21d5453a8f6524023c1c1da86670722299c536858f080a1dd442740ed892e14a42ad859d1f62205442087550b660dec0f080ed0a062514483892712a63f1a076c1e10ab616cc28780ed128a22fc57a88c120ca485c81592790d022e2419d8aaf228e18943348c1481db07842ad85b3108205740b0850f01da228c49388a11596419490b902b24f2199c340833b151a451c3128c1481db21044e581e106f6125c0cf86f101da10143ef8c5d0e6e14cc199845b0b2a1692199d05d15cd03b60be84fd01ce21bc436802301da111493283331e0919ae0be83f10f21185633587188b1f29b421d8a648ae7075453a456d882a105c2b94531894a3ad2176c2ed0cdd14ae87989408973191c3fc8c010922480c25c451f8fca3f0a24cc1610859109e3558ff1106a15b442643f9876244b20bdc66b256a44c2070c1791db6069c37c80e102f6162439c84848617136426242b9884e14aa142c7ed0ca905460a8830b03be08163ad8755137a3ec489441b183be227a0a8c2b902a20a144e581b1072207841028907124e22e47e34205850a08142b1815103620bd40ea82b922660fe451e8a5512f2299c1bc859d14da13f42d943f9840a06c415c8151050a272c24c839102a60c2c1fd91b307f2167478391331396125c20287df0fc23174404845b20f62d1482e8ad688b72d2482e8ade87f31a043b38af71d6d0a16102815103620e4417a81e105720fec14287b5124e0eac85d891d1f8a03bc49f817110b22b1a102c1510362054c17a81d503c2077c15c830b0a2e23440b58965133246cc0cf86f1075642ec4d88499132626ec945859d12fa3c1c34085210cd6269c4d584e70a0635ca0a8c1b1072207540f082b907f2054447889071082185448e415183620ae40a883f90e2612642b1839102a60bd40ea913308b608144bc445ba1ca030442091b322661c4c22d859d1e0e147c2988b350c2a2b9a298c665250a358c36f8b2a8a3f2b7c30a8b2c88b72bcc30a8a2e87f30544944828583aa078447891330ac606c41c882f505720c2c2c8884914e608162ce8f070b6613f44dc4151836207540f081df0572290c2448151137506c60ea81e103be0ae41fd81b11222292c4c591330f6a46cc58b8ab316360ed41028b03033e1bc42904205962e2104872853115f906c60f082b9040a06c44e58285120e22e435b8926850b0ae40d889cb050a167428f85630b660754185913309fa0fe451e8a5514ce0de453643f987f605c424b834307f21fd486180db024a049c8a8878f03da310a0d8c51f03c20ae40d8892706860dfc1d5845b123906c6142859d0a3e158c2d984e103aa0ae489984fd1e0e06c452a8a6714da1a0c53241b1850a1674783851f0ac616cc27e913309c20ae4956928b02e20e8c2c781b106fe06dc5a88991168906c615c81b116a214bc59a41b1857219943a48b2716561bc40d847498a5e21422c7cb49165a0dfc297451f850a16740ea81e103be0ae418588d112ca26648d98f0706fe1bc44d889a70cca139c0d889ab0a06147c3408ea28a3f0eac945899308b714bc0b8428583aa078415c830b0b220efc142851f08b60a1418583fb0ece3e842bd88bb1e29116e14283bf03aa078415c830b0b22116c28fc8f10fb629ca22dc28503c20ae418583fb0ece3e842bd859b15de147c49c8943123a1cfc4934285877e07540f081df05720c2c2c888d112ca46cc524420583aa07840ef82b908b6167424485630b66163c389820511e244cc78384fd14ce2994536912d06862942102c7130df23c8c87288b70182241c45c891d0cce211c43087b7050a08140b8458f8b3a4a24478913306863c1c27e8a6714a21d243f78a6489131be42ce88d112ca290c8d988411e0e069c4be89b1132612244d38667225a211c273843b135621847b288071406463a22dc1d503c2293422d88531285116e1cc8a4703aa078415c830b0b220fec3b3845b0fb623c222dcc8109c23e842cd85790732078415c859110824394060858f1096116c32388b71271163e3768c5d204e163c626929f16691c4e1d187af0e2529360ea81e103be0ae4185859111a225944dd91b3073229264d889bb07f64aa43b3909b1355291e0ea81e103be)) (q (ReplayFast.packedGroup 6 0x1640bc919f068a415c02e891b2176249202ec65d09c21bb4805884b02f2415c55f8345233e317432481e10ac6411c02c80a5018a199c3508717157206940d1904300ba40bc9118ce482a305440ae41c58c92192c4d6415d8b06262a0a8c05902a219640ae80bb01da0acc54b415d80b2054432c88cd01762594076815d1126332c1ed8841030a3eec0e6415180b223442ad88b50b3243b402c80a5058a3f3c823896502fe474c0ae83db10823c744948585034a1114616815082bb3b940e280590ab616641ea8703101e25ec66540bd81d602f40ae859d01360bac18281b30912158c16d8f07161e2d745af85b302a6192c276902d09fa11f45b143058b3a026c18292011e0e2d7c5ae8b630c96165405684ed08fa2094421430581c202ec2ad859d01363dac0e9892b0c96339438f922d204a14ec67383250cca24b2175c09b05b644cc4d042db81360d8a0aec09b091205748998b0f16ce2d7c8fd80ad088e1b545b28ce914461df20aec09b05b647ec22386d502b90b6e3b392a10911050e324864b16c102f604d8a5f01d6122417580bd0ac60b6c0d9859d0b66026c0a1850509fa1ed41f4856b0d023a6c18281531ad6288c26680ad16bd050e0d9859d1f42026c05d80e1161e24bc5af87bf058a192c6658ce505a63d1c38f907d2512050c0ae8c9d05fe336a266c56b0d02339a182cb0908362c1a070c09b01c10bae05e809b2266297c0bc82eb11960c1487b86fa85d744cc2b19047013624bc0528b630cca0b146738ccb25561a0414a926485b702f404d84cc82bb026c05d8ce901c30294056892a817b158c04d850f0b3203b48fd82eb226641cc900921714be05e416d8edb237a15ac34080bd1fd20574070894b092f370c67382491c5d0bae04d82eb14be02ec2b191fb01da166416d82d3152e4224916878085d7158c8fd809b208e297c49782c505b60b4c2b586811cb50b6e94482ea81d703ac24b89bd1646467416d8041033a054c28f81d30b5a43d45c9879510ae473a2d6c94522662e0216dc05903a62512075cb23092e03ac02089bd233a1b545c9919d0a3e054c32487fd1d66215432c8fa31f9e454c5bc40eb8b5a125c4de8a75233a43cc1a282db081a03aa16dd19d05b516b624b89bd233e29d216fc765233a0b7a2d4cb170a3a2c4a2c7c1d3128515ce0e985730b07010436a816b0efa26ea2b9c05911a115c687981b28ad3062c2b442df9f960b7a012c0251e4231922b5c6670cca2b422b4c04102d6053c6b7435f80b20d7a2accb170e7e2c0a0bfc0590b320cbc484881f0e8205fc55a90c28a932ce485d8b588a67139c2ac86df0a6505ee1e0817a8a67199421d856a89ab077449744b9857649b2175d19d013622a459e88a716d22c3c17584b8890b031c24242eb87e205e47c291bd0cd5032e2778709019503ae2b1826702f21a8438b83df0af616040d180ef01d60bac8d1929d00821b548f68b230a3e135459d451f8d8a2e4a26ace931d020c846fd44d387be1e6c07790dc86e31b141b844d1813647ec266c4470ece3ae225cd0bb16510dc62cb87b085b72cec5918b930ac6165c1b880410d8a2d6c0cf82db0e2a0ee457a43718b2e01644a28b5b15ea067c37783b906e236dc3e987d50f9a1b0c403879310960cbc56d814b170206f47e7904701fe2de42b88b88838b07144c942df85be010224cc64716bd125e04d8b688913026c4d044858b523f7a232c0470965116e00d9102888b02ec2cf90fa88631bb480544278b2216545be4421a286118a202c3b10e750fa67fe84310df501863eb8fa080bb143c2e585d70ba61ba42a8806100ba48ba036c06d00de25d21dfc06d00de25b20d8c4e503610ebe88981fc8333164c0cc4399917248621c8c4eb0f890dfe16c84cc86931784210418187be060219dc54915510cce3af885a855f164434e41e18abe12620efc0470f65075614b81271f0d06c63ae90cc83331d649544181a5160aba0bec08f1e1105966b381b519c505462cc855b0a1e0cbc302842d0dc61aec0c088d281db20ac571409b82a206cc1a490f30eaa19740ef855b01da026c0b2817d1eda14a40d88993135626f490b84fd06760e420bec16501360d2487987550cba07542cc855b01da0efc0f0817d02f23e540b181990d9e47748be417d81da077c8798755013605941df89bb132626644d5904f074a05f20f0c3af14e62954533904f02fb215c28f817082cb026c1a490f303aa07842ad850f01da0fec90e8165036221bc48e886d11e2249c294817906fe1d9c3ff88b9120e0b548f08fc902e1026e0ea81df03c203b41f4921d0666026c0be43338cba0fa427e9217243a43cc3aa84e103aa166428783fb0ece0ccc5398a6714da165c1cc864708fa05c431384b9058e48221f4c34921e607540f083fb036223c42948ded0ecd07164cc898b217626f204dc55b1eda43cc3aa865d0b32143c37c8ac3034e16241f487af251205e487291bd0136071424285cb0ba61ba42a884d100ba391407043e9891226f20bed0f30eaa07540f0817d14cd0d261fd80ed06910e561fb82ec872326c489689a686770e9451f8b5a8667069c269417d8b32156c07688f114a248047838a6d1eda29941fc857281db0544076817d03c207542d6417d81da05f40f081df03aa43cc90e88d111e21d54199416582ca10b2199d28b07e2) (ReplayFast.packedGroup 6 0x92471545959b7238941248cdc84c712ac2ac419784c633aa0c8c05b03220d140cb91ec8b07160c6d08c41044e395a083c1070b2a3102086c5c10b8604341084713800e45d2384c0951e2118e6499840e820b041440c45958c723952082c595020a34a2382c905013623620a4c1491f051c0e2bd92b08d6f1adc63c810517f91b9e0ff81fd0b8641da371c579202d19ae69e8d3e817f159c8e380bf238e19aa36ec68d0d323ac236dcdc3049638ba34ec69d1d511b3e60d8c53049630d2321c6431d411ae67128db904963a3a35bc0ff021e3022337c20f041a1704003820084ef19bc13b46ab9a5e31e41318d1680230834107801122d51a863a592631dc51a766df824b1c5519be337821b0442306a341cd170496348a337cdbf18a208646fa466ba4e21d3a329cea11b7a098c67046439c52092c6de4639821234a2311c6090c15021e0088009010d17862f8876e8ba70a847c3410d802208e2083c107189e0434604457f889e464a2a3c5470afe1d2a017c02f174516b66fd8df10a32351a2d4c5f11e35169e5f38bdd0a322eb22cac115102d164612b8ea88b1f0a6420745838b06306c1148dbe8b0708941118c508233046c75041078232041c69645738c5e0a348e881ab0df21bfc8a186548ad70a341684569851a18ec4314567851a446a2acc12d01750cde19b85508207023408180328a9302340f58055231500ce225848d0bc200ca29dc5f5203d14d61108eae8a63037c1fb908e8a3f15ec2bc83f71ee90eb628f83ad13c20e944ef451f93f6278c1dc89f4875b0e9c1d689f28a1f13bc27688de89a315844b344cd897a199433389e480c305e403044cb924201c447b40c38996453c06180cd1259132e4778a5d018e28ea261c665143112f64f586691435122650b841b1421111e1248cea885b16f42c441d783ae25521edc3db138623540f1894887b7188c46e81d911850f56324864b14290e4e47189cf03ae255a1b8d199094a19721afc5c50ba61952197c63d0e090c1604d8b5f16ba3f845b1415390822ca20a8c47d0cca13940a840cb8b2e191c05380ca82a3169c40d880310ba14d4261405d80ba062c0a9888f02a2054c02e8d6f029e43cc04d8569161905460a9805d03160542175cef10e5a49c4360415380ba054c07542db82ce3fb4329417f89023c3c499837282a71d940c5835081d7054c268805d01d615a402c818b02fd08b601d8639016905fe41780ed1b8e08b440f900519d6098c124817f1d6a38cc8cc8635030d08b60768dc7105e45f40bf8ceb147202ea0bfc0a5015a098c298890c82bb0f6c207415380ba062c0758151829a223c6b740eb80ba062c0a8876701d601640b580410daa053c6b681d120b246cc0a9928b0699054e34091d51ad503ae3b3815102a601042ab8591029e07740754153831605443b3815d029607441af815306990576076855b0b320cbc4a791d30d72061c87d815c82a3062c0a68f3f02a205ac0bf80410daa1df46b6851f03ba3b740e8905907b621049458d6524ae0f04579417f83160b6c0a8c0ed0ece01640bf818b029a3cfc3b3815300b203b47e7865d02a2207c80282eb01da08b2175c18b103e40148e9904b030e0cf40e8862682a70164076859907b6061442090c30f56054c48486590176474c11d889285b705ac0a6809b097908b68cc84a502b905fe32c80bb02bb103454b41538cba0164076855b208e05440bf881f200a474c11d8187112505462ad917d094a34fc6b4842d04c6092c6448eff1a9903ae76e89150726244a062c1d114bd02f62af882b1e2e4a4202ec0eb017a01740ae859d233a1d9406281511f96262402080ad19d602ec0d787c1130d0546062919d1232132a062c765233a16740a88fcb008205ac0a980c5035e35c428884e11356192c4d888c5134d054648c919d02a1057602e815d045a0b6c1758041060a4a9459086ed0b510c16873865903a602ec36a890d1dba02b468442eb80b202ec32c81d31226243432482df815a339216dc22d2266074c488422d833a08b416d8041084e054c16f92a505d62dfc1a28b77015a2ce4276841b20f60f2436f881285d7054c3fe906f10aa15543c990f516d50b7e02086d50cb2163c05d86490d8a4a3c68442db845a016405d865903a60b6c49d80ad0c96339216dc5970c92159c1a2891c845b44cc2c785630b3616cc270904722661bb4805884b03a6070c49f415d8ae6262a0a8c1d311a1017602e919d13160b7c02e40c5919a02ec64a405d82a2031402e8a4b0cb2439c8cf834515fa1b7c2ac8b05077a08b41f18e8e80bb031402e815d0cb201040a986d505b6416453480ad0c9635e45118d0882bb196402086c50c921b5475940c580ba158c2cd9133208e16cc270815d16421bb4805884b018a31740bc919f068a415c580882d15f505762b1859b0b6613848238fcf00820bac83783710aaa212c5328b6f02f2415a02ec59921e603b402c805d017619640ae83d511e629a4325830487ab19244788305814a33920aec179233e46f454b889308163b2202ec15d164205742b190470cba138402c805d018b0314475405d8dda402c4258563208e1974270805902f2415c02e890e82bb0574175ca7305b7467c1a2854882bb016432e84e10ac6411c0ae88f1018b1bb4062866514d90576376900b1096158c823865d09c2))))) (q (q (q (ReplayFast.packedGroup 6 0x7b400f800d06ba36e420682fd02de359220bc899070607c40f6801f001a07cc70d8d9105fa3534206816e85ff22641c181f103da07cc36084171c36364417f88b91c61105e0f881ed082e0d746d1823f1b71105e0f681f3217d10562e090ea882715e4865420da1f207f4022896880bf08344f6866f00be275c36084ab026d0c2e03f91a10c26189488f42a18df23b8a078c25f1b2d02e68ce8021961e007604d89f0802f27dc500882d1441003e4348021002e104c00785d5003a171c02c8ae3016a23fc32d402190d2124c00bc0170136221200bc8a90baa171c00b8655098a00848d9861e804330c481085c7001e08042b64017910a005c262802109ea1764839886510d61d9405c401783a6005c44640218bb241cc00b80f111120c2c26b82a1052e11bc010888b013621ea010c5d920e6005c078830b09ae0a5c2628417082a41c4438809b0042221a438c8890bb241cc26b801701e20c2c1508297115211be007801d0eca02d4139402187f6026c1db886510fe0764730887109e211bc440401790d22224262800f0042007400b859d0eca35c49598879016a45a41688273921609ca2ecc8850bb2167457448af8b3a483a444c90d0eaa16742628889115d24363aa80b890d322142ecc09b115102e6262859d090e003c2ea85d9003a171c6b8865701721c9c890856c90cb219404d88688cb7196c2b6490b9352493c66c456d8baa00744498a970ada08e247fc4c50826105c941427991fe09e470c824f1ced21fe43f82cb10c9242638f86d482fb07040be49059d3a06e467c49018ec6426a47fc2790482096c72548f79ac223dc6ee824f1b3923de12382611c9523d604d888291e72cf404d8a0091df1a3c3448dd511db381410c8c6691d7301c65582271a0923a64f18a0d0796270a473c24f1a25238e4718c7304ca346a471c26104be31f246fc24111b3320c28c8cbc91a709641268d490a32383a466c28b05a1231654b91650d81230e54b8eff0d810c6e789831a917720ac473456d851a0a2c2b647598eb223fa1dcc8bb077227ca331c2bb0cc5210e276861b181520a60ce92248ff71fec37685171052210c43b81d10dda14744d348779e0e15dc43b4843833a07444be852113611b362ce85111fba141a1e3c3c711851b0e36186cd108522ae30d8b7681d71d543b180ea88af34fc6dd85191b890f1e22b88e9078e22aa461c91f11ea0f1448548c1918225120afc3c70cce057a460c7571285115e1e488aa88a728ac514862708a628b20b9cb2d17022dac5bd81730dbe186c22b48778a0a3e9443b903e917f287c3ab8a208c07180c1a648bb8772277c1e089f88e1b1c3463643b991760ee41e38a04917727841de89ea91731c7c20748b79e52333245ac765081d0f5e1eb8763081d22ce41187c69163171417748ab92020f2c47648a3a33e21041a647f7873e03aa078c0f11c0d184e53f861b162512d6259916f096912e604486b6870b1594312415f8972211a0adc385161d019e03f86130aca05e476d815f02b60d0c3fb80231e56019a450c3df0fb5227e2c3857b13fa43e439647f7a2a21fdc8f04895836e06e464a486f878e39923efc09b167a0e3440947538af63d8a3a0c3ef11661f7c3a94283857e0a0a241c0930e8105fe241817e8a9304042a447718aaa1dc2297c75b0a5d216e3789286903f138c40f471782121c5a218c7570861216604d923e8a7712bc29d48578b3229020a3c019028d0cb6272832c8a5f0eac29744238eba108a429c96f12d518b6316898e8c0b166430244b99f2e12e2141c0c705051cee93b823522ca1cea428c9d10136298a250c4ad09411cf61de86df0de2199c39e484f940221044e6484d9ab6399c28c8e7490930adc1608a768abb164c7f742b98aba0ae205fc095017d210e84880409077074c418c1d111a120a60e889aa904f273447081db1411207e20d858d103d147e1fb851f105216d2412c50519011b4e04d86d287f31d6c1fc473d8e7a3dea102c2051341207e21d8826903707744084819a33a287a40bcb690eae2d9a409ca1f01362d9a408c9bb0eae26f2407ca730eae29d2401c1d91399135626a89a08fff07444d047b18f6224c2200c40114111ff652d809b13891fee4de81d114e91fd69028b628b9f186c3fd85ce83af23840eb89cc8fdf0744478417b8de205ea3f2ca27152a2a1a3f0c83124b51f7e3ee90c68fb7430c4af47d78a0649ca3eac14b01951f4e8998574884b13fc21247ab81361eac47044958cd21252071c0e309fa136a3e2c09b07f63c1c1ed47c1a482411a089cccf188a044c5fd47b794be074450447b5876e27023d9c1d314bd1ec650581d314c11eae0ed89cc8f37026c47081e312a9136e26d84dc8f2b07744d044db89b614fc4084791a2e22b4a3c7c78f00d601bc4d3478f926a1e0603888d08efb283c03889548eeb41ac4b8475980da2a7238bc051045d0cde2fb8202821b18d4143810d0f0219542d181aa8037006c38b4335866a0cda124cd230492345a1a4c02d06911d2608e88948e83232c0d6473f9c4e353428c8e308e77021c09847399c5609246df47379ace1464756430b882a105c18541ab8c6a06ac8e8423787a20f6411b425597722f3c12a8ba283571be40d5402f805e2f3a38ccc8919be14646744717803e06b21d4c16d07522e8a38acdbf19c6) (q (ReplayFast.packedGroup 6 0x104009805f029e26f202fc081007a22d47b885611232016402080130302064402f80b7058204d205bc3d30fce07444c0405f80260164020803d123222d404081810322144427e8f710ac2189429e87650b3a099c15a813507a20e1c7ad834d00be0c5c18c8823024a02da0c8c9af03a229aa0c0c081007a3dc42b08765116a246402c804100264acc0c0815d07c61cec15a805f026a2d346c38b30826b02b41128389133a210c5a34081807a22d402c87651ee2158448c851109fa01040098971029e074422992b3030205741f1873b00be2a7c0408a9d1fc22a9a040ca9920f620343e6880110b609bc545403d80b201040098191007a25cc558814f0102103c84e909b15362a840e8907b1462203485583e30f9a216c5474081802625cc558840901d629fc1a08a8503a228c40c091b314f62b5434082b710dd00f60c88059002600f409a89ad0cb207141608081036e396209ac0590082053c01e8191002619641608b7f010302b43258d5b1ea6334a01ec19100b20104040814f0079020600989ba807b003c84d84091f9e18940408013007a0854043820d0a0602cc09a9009007e422417d829b18bd08560078fcf0c4a1f5c106c0d703a2189c1608d58807b003c84d840900b23f3c31285030102004c770816b221e0c3c01e83410fae160c09b882301ae07441c4821506de295a0c8c3a103222abc10680590082004c4de8b81029e07440568a7503022bd415a82259aaa3d4c665420d9f9e18941608e570c362de20c8c7570742124c1a086490862212c62e81710582396432c85e71f9e140c78f8e551cae186c347889b1655004e00989db068e467402c86d5008244cc32c801314fe0e6c56083c31d65004e1a3919d0026022e899865880270644045875500264a844128c810c4a04b419e81550c2601e488a81f72305064604587550322004c166820d001601240228347206e43e40ff86e7068a101c2e28cf105de0dbc7d087d10af21d3452c420d868e07f2045c3470115064e0c98dd5048e39020c9c261049e365a086c0ad2229022e0c88013059a022c1a2840d18ae2fb42b1882523c2189429a8dfc811704348828013021a04b41068191059a064c2b2834508e611dc203840d0a8a3e9c220822522ca022c47b8437095e148c32c8de1017108960078047002a1dfc23c80951dde12841e64193841a05540c9410d841a064c0c88013044a103408642f98c362d12112cf13247a3e9c88c8154821b23ac20b819704be30945de8d9d044204346c5420d8322004c7b486251e9208941068417032e3d2c79a8501017204cc0fb91371b3908967a480131ed20b341859067081a23da0c9c013059a064c1068225220a3762112c1f504c2391c8b78ed6841b10340094193881a3414132825f1dae43e46ec4191802604bc2068c80827f04fc32941499d3e099467d413f86ba09841328ca080ef04a43b5401380264a94312401380260d141a3807713fa468470881fd21f207fc373800b008a171409f83d305de214c2078f891de24a940a484c504b2097475441498c2603ac03c4077801e004c1a380150292025403b819300fe3e0c28a8191032a184c0fb81551c1a360a0cac1951b7e164472b4193829201dc2c18193032b065412982611cdd06566ea825b1b51064e0a4801310460d140fd81370c02160c04a834702aa15942808ffb08e90556309839b00f1052600983471b1e052441181fb0261052603f81930c2607dc03c839b0cd501e630d8a0e80ef003c0098347002a0d14798809502aa01dc03c8f830efe14540a4836d028d055641181fb026e12ac19f89d880270d141a3820d21121b0418581550c02135c2c1822522663d1c32c833f01720cec107821303ee47040098bb70dd20bbc2a88d9f032a0be469d44d7801e0d1c00a834500ee06448ab85150a4a0cfa112d11f045208942c1843f8482305a0aac347041a4224360830b223e18b410f815486173c7c7a58625087e12bc2558dee82ab0d1c106862d1e021b0484483450316447c411821b1c1a01fc0c9830b236e36341cd853b1a760c1c68a8da505f200dc2f98055011e10446cf90190d7604ec36b851702a913167378e5704ca334202fd14b00bd124e1d0805c860f0c1c6d04149801e064c0a440eb85ea0e6c075448f9a1a33e428c8c9488df39346a985191c7910b6247842c888f366c12f8cc4882f105c1238446882f371c1268caa832f065c6e38cab04ca37720cbc417032e3ad220bc26104be342a1aecdcf04be33f2155c649055504fe8d0813e85ff192c3248b2e85fb192c3248b4a8557192c5344015802a09c647a88a68497463c2d9416f83e207b484440158bb607b400f800d0b9207cc44c8015049643cc0b786d905ed092e00a840d0103175c0f881ed0b9219543604015802a101c0f881ed21120d74360401583e207cc1b78899049600541cd887c802b07c40f9836f1f1622942eb85d1002a19f444b82710cce38ba00ac1f11f1607bc00a91a305520aac2678510802b0bf40f881f306de07b400681ef002a0b34433889103ee36e46c18321113a0d1443a808100d6306a138c1f103e60dbc45285d703de174433e88970cce3a441388df885fb07c40f9836f03da36cc0fb8890849722640f881ed03e60e0c17f841705fa326c6d9824b06b20d768f284ab0a210bf620b88990706) (ReplayFast.packedGroup 6 0xfee1fd83b3076a2142220c35105c60d3a209c44108a6104c60c445384ae096c60d4441989230841298c528827098462043db8da60f6a1abcdff1b96086462d431380a61e948d242818a82494a06dc4a9108900fe84d803d01b6011401f85030fae04cc06f82ce81b71d9c2d18f070882442c28185a30b66150c0f684b70966104c1ab8585118e421418981c71fca036c1404441a43a1e320c1c5cb0902060a205c03b0086314c0c68d688793101c1d8c00721110c9e1d88326878739b46ab83091b4d0ee60b683b9048208fc5dc43b9979e091c5db43af832a12ac6c743578b3a1cb21aace530e7e09144568e98802305c400380a321122a5c31a8011046e22d2008c765000e0d540088823233a0d5c00380a3152e422431a8a830c710d5e00380a321122a5c31a856f0079004600380a32112163c00843558eca001c0518177152d0cee464896d00de265a185cc57187e0934603425d980e33e465990bd1a0905de3128ef31e9505963c7877482b3056419d8e6e82b3090412d8e40821f010412e815904b2096c079ccf51a121464648406b92ee0f2472987190486353428c8e26800f3c340798007021e002424d806a82b321341328176821f0f0c087830d1f121d947ad410f87860c2c0ff81fd113e171400582ef2165001e1e180070df20dbc1ba830d113d001e003800901e71d941d74007800e01ae3b28726800f3b8478985a100820f0c18587070bee43e48b3820122ba0c34003806b081a0562035c3470b4201047c5840f0ea601ac74485a70b3a3dc4288803d0fda3f742a1846b0392195c27a80f30d6e245c313816511a901ae035810f198e324c67983571809043e0dc824d1aa230f471d8e23031a0d544a6406b808201ac0dc824d081614646a78c0f1a960ee40878355059a236a205ce351c3a0d54500406b808223640358c8d19da2ffc1abc1b7031a0d5c4a6406b808214646438bf719160d542058c8f089e05c44cc8b4500d611cc2828926881718947a483cb9de6195a1e1cee11e261c1c2048407252e0ebc18b830d001201142d0872700820f0c24d815992ee05641e4c8d311be05da1e1c3d318be27fa0acc9771ca61c6473d82431a9a389c0da8158872b1f1c934803c86bb0d64127835d06aa387c1108de486bb0d741108de8870f134c338867704190d7675f8e37049e3a3219dc24f1c250c2e1a08765252d0bee05980d684bb394c38c825d1ad23a6428c8eb285db260c1c5898c85bf1e8c0fc400f801e2282033c00f00cd0ad600787da8567003c1ca429b801e26d2140c00f0a4909be00782ec81b3003c06c420d801e1b2a0c8c00f146d060e007900c81af003c06b4173801e060a09ac00f0cd904360078fc0816f003c37040ad801e3baa040c00f0bb9008e007802280bf42242068059882e38cc664825f1b3900f605b803d059a02b4340808100b20104009805f1ee214442ce89190eca309c29e8625025a04bc093813502e63aac0868ce682e718940c88215071206e488a81d119ee106c0b98626832306e468141358c4a04d40c8820d0d1a06e4601420d8372301a0c8cc570d1a314209ac625184e06441068eaf0d0e3aa40d58134841b309c0c886250712101c0dc92b719de341463d816b06321ccc1408f5b159d06463468905089e2b5c333866916e104d60b2820d19c5017e01e813500be196209ac0b7007a0b3405686810102189409a85030b363b9c1d08af7044a3b4c130824f032108964558aac8323375c7218f130c7e12d209ac08100b20104112814f016e00f416680ad0d02004c0c88af7026a192c5bf4225802626ec05b803d059a02b4340808100260e8431282151d56258c4de4215934e186c4b8420d866e1ce20c8c649074218947738ea9025a0b7c88a41359aee3ac47a981b91a0d02b602c80ad1f9e21da056c4fd0a22020401e82cd00b201040098135015a2abc4de8b8110862de2056c03d09fa144402c82cd026a19643128171032222ac5bb80ad16fd06460098059008200f404084fd0a220b3409a91b30c4a19640c883a10c921d5c754862707961fea0c8c62515be064456b861b14f1064632580ad1d520e8456c40ad89da192c7654081807a0b3405680b713b602040c884fd236614443128079117e0f5432c8ecb1dae102c75f820d0796279a106c9c709da27120c8c9db016e02b401e82cd00261a040c885110c4a01e409789e70cce1df46344191807a0b3404089db016e02b41ea86590d02189403c8ed30cce279a0c0c84f13ed04d67f391430f7a118a05bc0b7007902b601e80ad016f103484e40ad80b2010400989590aae00f44ee82cd05662844038861b0102285c244858d09da192c22c87f11f7e1fe441b84910d5a1acc23d865f097a1d5427e90610b71020601e805f881a426a01ec03d144200f44ed803d00b2017c84e85051f9e21dc3b283d50cb20b047348a1309ca286202fc03d0026189403c82c100be22fc507895500b201042ab8e730812398c72b8071143e0e7432489f10fe60d0450c89f723660f244e6405f807a016402080130a22246427e84c3143225545078455142500f604082c1007a0164020801312323dc42b0851109fa020402f80b703a213842a98041029e1d942848135015a210c1128a65071205ce9598b44826b05cc0ae8a66816f26ac32589a71362199440f405f80b2))) (q (q (ReplayFast.packedGroup 6 0xa121aed2a11de643cc04484871e1a44147708417061a096446787c706ba16b41b682211d2d0efe33a85030b863bcc2cd92a10762111c1df8f0d22c602248e286bd087d0efe2e183b10d82266c20743b180223bcc1d892690ada166c9508f73213616d48e285b70a7a150425583bf0bee115c3a8840f220203c431387c7107601e222bc40707c208d484443b18022166c87985b7095611842cd85b50a82471484d8f772382265479683b0888f16743b0443f82ca105e23b82250c71096e63e8c7904b6093c63b833b18e9090663b8c79048231d21f1c59b012d0efe32a87bd0dfa1d2a19dd01122021d441f086a085231a342e4425985220cea12ac02b1521094e129825504b2097c5db43498c7618bc360429189960efc544402380ae008a106c5930a3505760a6875b125d053639888c111c21d542958731082e00441a488d1041a24440a6839b0eaa145c0b5829111e24acc288892709ea1f2449f891d0cca44bc0ae913d1ad50a461a48830841b105c00885a306921d54468820d0ea63d6c49381d111e20d047b8891d0a861cf41f1420d882e00441a488d110da193c3aa820d0d8620343e68291124e4acc3f7429183a2216c4788907103a3dc42888711052e0a4429f854108d6185a20bc3490eaa105c39389e911c216748c088d1124e1b0c0e8880d11e21f347b8885b0a860f8e1f181c8882f1d541a488e112221674468839b029a3f747e58935011205ac60888fc86931cc48ce88c0806f104401b834925261fa2121c16d04862e8c1208ba0848709341218bce86ef091c5ce426386ee364c12f826284a7094c12a43958b4e097c68943778b2a0934131433f867e33443468cd4867f0cfc1208ce30d22339a19fccc50d223302131c5951976091c64f42539742094c5ce4039851a182a008c659007218d432b843f224e098c008840f226e164431a856f0a223dac2d5803d0d9a14f429f857309bd00462f985eb1eba4744315829f130a363c008868d0af9085618690f883af0ddc1b78407009900e61318659067e00e42ce843f1fba3e8431083b10b1e00f422380f103ae4a3c20b868d070e40942f98395042a077489c4387870e125a223c0070cb1013684490f1009a01240358040870f111c12685508073115c1c3803904c6195c2fb80f1081a1964263803d0d9a4a3c43c84170c961a3467384470aa3091c653438788ae103432c84c71e8e47942e1863121e600f43668f330dae0e1c16844578cb20ec4131c0bb04c604ac288865884c7098c32c845722ee22d222bc26322ce3d2c05d84570cb2004c4b085511ea61bdc79d4551a23e004c11f85050429115e19f8f1f0aa2098c8b3840922ee115a2a8c263116a196222bc99f13461a8c88f42638cb2098c288443f8eca196211fc23f0aa2115c0c6843f183108fe2f3823f031a26da11fc9bf047e30d22f3cd3f031a306a2a8c253048e407222bcd3b048234e2109c633081a422433081550e3e196425781870c62115c1dc82dd22fa11820aac7650c6610348448155068e1c4c7e983410cc2179c1098f1f1165055620690890c66232c33084570cd63cec3b28551086e179c310911f02aa1f1a335c633081a198484480bb0956485422bc7210962196221bd08911f6422402084371ca61cfc11f84568cc31034360465b9a3a091c693442189ea3f9c32e84208ca734dc1308d1c8c97450c81246438d361a3c2e3463998ce31441278c388c671d8c01e45518eca1542316c7650bce3c7a2ecc5d91d51187e7e780ba8a4b149435c42859c421a0c13082848bbb190c2ee824f04c236522eece3f048e373a2edcc17049e3082142c8e71c41092612485a6816b02ec05a84b10126025c38d82848bb3176466082651c811766127824d1a01175e2dc85b70a8248c22d0c7510cc21d3a2c7c6590b1e3e2a078c71501e209342d045d5807a0f5c20783e1118a19642ce83331ae2481a2e8c5f32049173e3b185cb807a02ea2e4ce491d62091c6ed45c79a0e3ac412f8dda8b8b0aac325864920f20712174c6d505d21714302458f8b1e0cca2d3cc7518e6091c63c45a1848e328a2c8c6590c6620f42f986568b1f196481282950be649a48a1458d918222fc0e9880e8b0b204446081dd117d135e2ce84d6846b18fc1b482348327064c34e457d99ce329c1298cd48637156c2cc831a882f105c66442358c7e3b8c5cc82348adb179c3104565927a33922a2c6250b3a15122abca810926274a2a9c901007915467e786588a93007453e45459e0e15847b882d681e303c4660453b91c61aaa29ac1fd03fe002c45845258a4a093c1238dca8a4b364c1308e388a4702547ce4515895602ea280d1d11189135e150872a880b1b7c20241838b86060a269c3fb11d1118e1a2846286370c6c45d44c584d61522197c6bf065d0f5e1eb803c897b139c2e741478a2a051a25ad211205240d454b44b3821a1caa1bbc57906ed12a64df8c18848b05b41228241049e2f42122cbcf048a2f820b4c169063912864b48f110d8112465ae809b141d122617a87f6890320ac88290f9096d11ee35e8f0f0b8645e21b6d0bd0e6d0cbe1b6832e88f30f94797425784ae2edc5dd825b1771095e12b825304c22f4212bcbe104ae2f3a23bc57d08ee1c3463844778e161c3c637446386862c3a22ac09b11c1114e29f904687f7026c1fd87b513d5) (ReplayFast.packedGroup 6 0x2a5c00982ed812a08962068a97004a401417b849683fb01ac0f0840d0826103454b863303fa02ec7e7878e84270b041a48f49032a089c6d586851b5907f631987c683c302d4035840d1e263c3477081e10636043a0f0c6330e11060e72c81139d521a4475840bd87420e2c50040b5881a01ac4b486c1008a07f40039161048a1024186836f017e18cc05d91e707c63c42035c40d016a060c02080bd211217dc1018f131e1a01aa05ec7650022044c0bf8635017a02d420686331f9e166c31686c7064602241d7822502e201e41d08582830f0904690824d1a51060e00881830c6a1d9432a81870855060e00880b5081a422432e84a515c502f620680b500220d1c0c1859f017a157c91690890c6a1d9432a4183868e02d4008840d21f21d947e786d50ada27bc6c780410c261b1411240b58306084c05a8013030600442588113081a05e422d840922ce0d1c0e2804303c23624484843705ee184c312911c85d30c7400a4213a2ce084a0e2d04302e502d600884ab096216cc2a1853d0cba1d9423086330c3e060c089840d119608b491580b5042608fc21b831d05ee3d9c17640b5808a17dc05a4183802212ac25884af02263cc48b38183038a18cc8be85b3232e150c18e82f71ece41d20e2c011095612c490a4183812a05563199004822f40a47e7878c8227009418690f9004b10340128113022e2a5a089c0250226045e38f831121c1044e01286bb03e610343608257012a0c442e781171e1e1af493885bd0225045e01283110d76045c17786331195045e20686c106d600942048311068a3cf43b282e88227170c2c481830b3e1b42075c11711a100962638011081a02fc3b2859b004a4854255908904a60cbc06d836b24c100963b28633017e131c008840d0eaa044c7e783710ada01040b5834d01120cac4118557158203ac4f788d709560092089c4c70022166c3b28633017e10347e783410eda18940aa90891b1e094c197926106d605c406d82c1022644e20aac4c70eca0d7c008859b0c6602fc25588cb0b660bcc29e85431ece07140aa44c7881a2a5c3608095098e0d1c3198f9d0176104c7e7816486130c246aa442d9e1e10b435e44c7881a2a5c31980bb092e10343b28fcf01d6189417e8194892f103454b80bb1f9e184c312819488ef33f467d868519fd11d63a287e2889f014c227802d00ea0adc279877688cb28cc51243c39b9a1a246eb411b82361a6c3478dda8237373c3428dd0817f1d8c05f4025804a0f0c08b8c4a804b046c08a802488bf287404d8b6488af10341a841a58922186c0d28a92888f48544d043cd96be026c50942db840a0172050c16b012a0f342cf80431fda49d405091d70b120b6c1f6863e87830cac29a416995a62cf41e08b68813302640488636816f17cc38f826f016e254200fc7ad0f124512006c1f3001a007c0b443d7870e1a3407843d5a1360c12102c3d5040a0efc04d8b6907ae0f5410283bf0136111c5b191b30189111e3aa909b097e0f5410283bf01361d5440b859d035e0c142b843d783ba05721eac3bf01364a5440b43bf94121d6c51043bb9de63f3427a882f20650ec62ce836d895616da1aed0c50dae195c840426384c616520f6c1ed03e21b021aac4ab0cb10cee32c84ab0bea013a17fca971186119405d42fd80f2276a17cc61b16b90ac677a874d0c5e02da070c75f239502a607080a883af17240eb824f04c2366a155c32906560ac2148c72b050b1be493842478d9e176c1308247187501b63ac806d0f0109e662b826118dd02a646e80a9140d0756409839703a9069604d89da81cb069407281c684b736141308e0283eb09840fa828711da089c10d8c2e83eb098412381f50326089c61d41d78db617220eac813074228220e2c32f18fd05666ec8d8b04423092079c699052102fe1ae80bf02b2101c2d082790bc2156405f87eb02b2101c2d082791e1a0d741d884471ee603cc27e909d00260b340e284150c0618ec100830d19e2075c0ea85d906b20be40b840f3817e0c6c77080410fd6056420385a104f20d748148f0d0762111c7b982d10ad619e467885070ac23f742bc90d70e9a152c23a91a1061a07541ac892301e5075617e82ff07760aaa0e2c0bf04f2056420385a106ba0ec42238f73213a004c16684fd0cfe1054372886303aa17640e282ab03a20f520eac3b102b2101c6788f730b4209e40ea835d088e445431382250382193412d8d25049a34ba13cc159080e175a0acc0bf06363b841ae90291e1a0ec408780bf06363b841ae90291e1a0ec4223916322c2170c05d83d70d7a09e484e804102b24454112864d0d4a21320acc15906aa335a05fc35d076202fc54b85d5017502fe1d884070b4202fc449833b051a150437285b91dfa13f416840bf880e0d741d88f73017e149405d909d023e1894142435d87620db41ae916108be0efc22b445f86da0d748b08ef30b360ec47b98407017e16842da85b70a4a07542358285850a445c0c944578aa60db41ae91610762230a1dfcef3254202cc01d816508250db6779859b07620db454b896906361e3425d86e302fe476c186853486db166c1d884070b4216d48e291010a82224c3a68f130dc50d7633a84f50a063bcc2cd83b1088e3dcc25383bf080e02fc2d085b5238a075420a853d0a82150c133829308be0d740c98525222e)) (q (ReplayFast.packedGroup 6 0x9040c380a5056e1c120aec74107b50526391871f06323e84447413f87720b72049c09501260ee47a0411b85862122079c0bb25423bcc0b240d781ae392c1328cc881af09341278d0a8173035c0e2409195063e72011c03b0122008a02dc05b2291000e14680f3023602e4001840d1ed205243438ea704c2374a001c0b9023603cc143828b051a0a243228f6905ae04fc094800302921a1c0ae8dc91ba634646de81c108ae0ff49568a4482bb09840158d2d236a37ca0a4cea304c2374205cc11b01e60a34344869f0c923da40a4845701722c820a4ceb704c2377a08dc0f3050e0a2c1468289023605240acc00f05ad05267b482cd029214ec2e384c10c4a3be400e8b0a82930b347b4812902920d5c2a44149803a29f40ae815904322b840a48d1e82b3376c0ac8d1a829307040a4415d981a31ac0acc1c10982052652290d51615046e0798f69050e0a246e78ea11d7a380c09f800f05ae04a463083fd043229f2079c28705160a3407981491dce056408d825f02d63b347018cfd0d1a086c767815d081a04a416b416b8236190c34786a31dbe3824206821b05ae04a40ae415990564684239861282930a34773869b04c2099408d910508ed03ce1468ee701e605ac0ac9105029105ae344826502b2441468140f3850e0a341448ebf1da63b2c773816b105644148d0848108e63b1468080f3091a1134588416b8d263b5c20682d7067a04a447783fd14f9057608d82610bc60574630825b1d9a0954699415d8bc60984347865318d60144084802b08a20b7a0acc261078503ce63380030d1231a201cc15d128d003e00789f1007205640fe802521e646740b5800f017e00f40c490e301e5062644a805c82b300940ac87268073003c05f8188801f003c1ce839b1032003c1cd8383073a009405f803d14020d3442080391eba0e4a01cc02507a2103c8798039017e00f436a86d71ee21aec168924d0501003e01c81ff03f6065401290f3007202fc00786d5232a431436b81590b3a3dc48ce85110dea0d741e585cd0d76127427a895b210e19ec027926103560d9c1438212809f0f5c02c400f804a43cc1128011254209d401282250022166c2db84a50b6a4a8477981fb032a43cc05f803d002a05ac1a6846b05a20224195804f04ee003c3e34225804a1c9c0fd8893032e065405f803d044a05c40fb928f1939089601280bf007a3bcc95088cd097223020fdc02503fa08940ac823303f5056601290f30072005436a86d70b9a0562119c727017e00f477992a10112189421f422583fa00e40ca802521e6005404a856703c21b5411286bd20ce0a1c0fd859b1de64a842da8625069a26cc7a88080844b18f40128195017e00f420382d104660a1c0fd859b254216d4216821385020d320fdc0bf0b9506560128039081e07fc0fd81fd0d82025449983491e92065419886dd1cbd07f60128011095619d20fdc039004a07fc2078a972112004431a92a1046e0d320f0c59d052105662ce84b281db18d432a4039804a00e491e80bf007217ec2fb882b01da00f40f080bb00821c9c0ac818883c302fc01c85fb0bee1c9c2f8882b01da170c2e0803d1f9a4a8433d8ed91dba01040c486c51da9056694787190f7e0e7450f403983c200e40088025254202fc01e834d06520564168840e83c300e400885f3085600949508275017e00e4008859b0bd6194401285b706aa4a84779803d069a184c0ac82d11b1d06265918b210eae124c4f84039804a00e2079c15d122900e60c480390b8602fc01e80f301762a5c449827b1ec2072e05f803d118222fc2c681dd00c220420c4c039017e00f40cb80bb01e7166c0c440398b8202fc01e80f30bfe00e405d84ad094e16da079c5c101e600e60cb833d11262a5c05f803903931a3434c85c681e743cc2e185c1017e00f405d859b077619ec36a91810d7a23dc0798192831300947ee862482b300941ec80bf007a17cc008859b08563bcc9508089230a16dc0088651002a0d5424385f50bd6099c0b5833b056a16343e3805f146a0a1c0aac25d04be056205ac0b50cba141421740dd8d020e1c3c8809b0999034e2828503086502d62ad844505a64222043c8f307120df4504406b8d7a440454b4025816a00943198523004a02d4035840d152e46842048347010d027e2e18933013a027c11a83690b120f848f34087952e45742fd85c323423c4c770830d021e14b415c8f89010e08ea000c0d300020352012c0b500d610340f08a97012a104c01281ed01ba0554007804303120c7445186bd042605c20c4c40d01ba02d40f0802500d62a5c04a815507be07b400781890af2161c93882850e0207240e5854303f6434c36885ed08b9062620680dd016a0784012806b152e02540aa81ed001e011c02190c90d7a1d948be91d882ab140477790c881bb18cc0aa8225016a01ac20681e1152e02540fe92710e020a142bc84130312411436a85ed0c0a010c06e842502c9062605a802508120bbc035840d04ae2a5c1a080bb0e26232c3e382ff1f9e062492585af23d9055605a806b081a078454b8095004a0bb40aa831c85db18cc0f0806b081a02d41768a96844b02d4035840d03c22a5c04a81fd050a004c1a382250af2411436a90050bf22b12177c3731e1d07f6035840d03c22a5c05a81fd00260d1c3b2856305de111436a42ef881a) (ReplayFast.packedGroup 6 0x3ec6fb8055004e3a840978c53036a06340368fb30eee20fc3c191411d6201141338295040e033c90589d4804f00a402384e10266011c697802919ca023407d81b522be3c4c75480331d310016016800518a604bc750802919ca011c697915f1e263aa474c8103036a02a2002c0471a5e00a4672808d005a014401380371d5217c40298e2d04fa15a47898f69040237dc7588e99001201240f38607082235a4786830d1d6639f42f2813d0d6a16fc00286290f860b8411d4053806e3aa42f882031ad2014c28b80631d6614640a44063862e22da029c0371d5217c41018d6903d200a46728027008e34bc028808d1e263da47868e9905ea0c3475984111cfa04f43b4878b0fd2055c0388f26806f011c697802d044237dc13e8e2d00573c4c7868ee11d323acc6b48519006e04f473e830d078100a601680471a5e03ec094812d18a63a84028806d0056458c7549105005208841678df7061a0a1c14782931c5a0d641178eb0805300b40948c53005644140298029062a35a2029c02d025a3a840948c530056458c754845100da011c697805101f601d43bb883f059e099c4108ee7052637da015c02d0252314c6e0802b025a3a840238d2f01f60114133805300c637dc0358e2d0ace0a247588e8f098245040e087ad0f120002035c02d0252314c015805300c637dc133806d008e34bc028812d1d4203ec047806b1d1e0a548c68eb080d7023c015805102fa07042dd80cf0f0e1e84307877903f2081c03982f5063e3ce2031c02d04ce011c697812918a601440968ea101f607bc143828f052638b47478eb1011e07042608717019e0d643c382ab0ef2180403984dd08160ad45164053805a01b40968ea10252314c0238d2f17c208641138df71d520a1c14782930c1a38b4758871706a60d64155833900c60e141a7404580da0b3c016c0451cb200b475886951d6a009408d4045805a3ac472c81ed008e34bc0228dc10d822a5c34b869503063a8475a812b004a314c11180531bee0a6474783ff0382289c945867302e5014e0228dc1152e00b47588e590d2e3a840958c530056088c0c180fb08920c4a022ce59005a3ac434b81831d42458c2368047026100b60298df700d616a475480531bee396404a8969018601ac0298df7012a25a402280471a5e39640f68c53045200b41518e8f02e60ffc0e086a51d6a0094513402d9cb201ac0298df7012a38b46298047026e00b420a916112d100b611480471a5e0144047826901f612fc27d84f701a21eec3c38e990ef200b42bf40958c220a74233911b229a47c2035c0531bee1b043d48a9680d311a474c405380a63964034821d042e314c8af8dc080d3014c72c80471a5e01a4629915f0d822a5c1a4806b223604ac7ea829f024e3a3c01283ff0382289a034c0530c12011c6978e5904d6015407d8069026e04c40ef8e99005a0264039818b031a35a48b18dc10d820d2403585e922360d4c14f8e8f07fe070404a879d03f20bd405083010cf502563c187d901290266029804700d204c43048d2f1cb209ac02a80fb0eee1e0c3ec91630d820d24035911b06a60a7c74783ff038202561e780d50e6212fc33d40539d52014c4b486c1012a04ac62980451cb23aa410f80fb089e3a642fe80d2812b026472c40539cb23aa40298c53012a030e09580998d4e3a8204ace59008e34bc0f587ad0f1209ac02a80fb19ca023426280cf097e0704747829f0d021d1c3528eb480a701a472c8047026204dc04a821f01f6113c74c84a71ff5011e07f8047024225a43ee8047024a314c0908ce5004e03fc54b8e5901f63ac40c185f10b5237dc061821d00a609b41ee404781fe39640938025026a197408b86c1152e011c08e80991f9e15848dc8f190b8217bc81d81128133197408b8a97008e026436084b5086a40cc2568f650b8615043ee82eb08f608e492f8742826b3a8407f8e99024e00940ae809b026a3f3c0b2848d09ca339408e87f482cb026c07f8127004a2d7a09acea101fe3a640938025026a12420aec0ff024e3a8472c86971d62057474c8135141d057601280ff1cb23c1c2ce8767004a1d1c74783ff141104d62258134824f3a8472c86a91d6903fe0938ea101fe3ad484e86250d463aa207fc0ff0516053620682ce82933c4c74c40ff823e33940938ea10246224c07f823d1e263a6425b848d079904d63128ea881ff01b416740c3831a080c6b440a99dc235a2036c0251d6a02fc01e80a9029a239403680bb0ac901b605f803d01523ad40a68ef3254224dc044806d18a502a605f803d015202ec77992a1045a03cc62940a9817e3ad467280a50152001c45f40a9912633941628e5901520a2c07f8d2e815302fc01e82d08087426c2ce8f330ba20382017c2d7008600bc04d88f90152332a017c741005e026c1d087b08153029449740438176166c0ae86ff242a145416b80430e123c4412280968087057405d859b242a145424f8fcf0ac6411c04d88c304ae1b0401d804306d240dc82084670c4a208c549402f82ba1bfc2b18ded0b3a1d7c799890301c217cc0b585150ebe3ccc2ce80e105a605242f98903013605bc05485130486151c8ca802f0ba604d40618ba703762e6a054c2d30ebe16740708f330be6026c0b281ab115e442413987250152409419f416b87da48cc0c8416581360b4c06180f70356)))) (q (q (q (ReplayFast.packedGroup 6 0x2fc007800711820d1c0108ed4806300ac014800f061a25a41b783d305a100ae78680291e262b8c0188ee1021e101c020800f068e00ac0128007119a072c84785c50a4d00c6003906c805700a4789802b061a003a015c17f0b3612ea014c709220a0d1c01291610bf6458c8b3800701e602ec7798089082d009e40d88be80471bfc1584021817a1924036401b87120d8200ac0d704a100362d1810d001a1b24394400d821a02b47cc400b80160024012919d0aa63bcc0fe822d01e6091a005c00900160f247c5400b8012009477983c90a22422401282630a8a03c4027801f0062423c88b40098036002405880b3004612bc25184ab004e1c6c38f80150b4644cc8cc800d0b66463c0158029063a11040d680b906520d3a004c023004e1c6c38f801b002a168c0198021006a0024005850324d2037430c91b31f22012c0d6831d06ca098c26983fb018a111a01ac0210046009c38d8035016a008c013871f233100d60108fcf0046009c00d8651086a18643af80dc8043006c899834f002a11e4844801b1f9e04440788023004e1c7c2819269251632fc313868f070e0a54131802110b20be2018c5a7049209341ca402b8282051c18e4027a136006e0118651002a009c01580312112016401982d3006a0814379816b0536006c06d4035804e22f2018c0270762008a015c5a3004e00ac2db402d8dea1c7487e402b804e008c328803509560b4c02c820504e20aca013c037005a168c011871b004e23e446580290062025c7ce86fb05ae268c254823f01d5009e3af80230e361c7c00a85a3004e00ac01d82d321120ee401a813f0126232c7a0831d05a6268c84480f7035a3e74171836511f2368c25483c707f6041c08487910cb500ee011871b0b4600b425584a30496008c016802b004e1c6c38f80150b46160416e831d09060d94389909305ae0ab2015c02b005b0b5c844402b804e00ac016803185ae0ee2016c0150046128c38d88cb0ebe193c33d86110d021c7c2d18589012e0b7418e81ad06ca0b5c154402b8e26424a013c75f0046193c27a8fe7004e0b4c33e908900621c4c8f4402780461c6c38f86510c9e00542d18677004e232c2298f03255603a41dc813f1f2200b404082e70359009e27a847f21124aac3e040238d82009c011802b0b4610047838625034a064a015c6c11126168c04d8023005604b48998f070bba25540ec87fd09ce2722015c7ab0047000c36088931f9e00ec059811f025a48747b28c470a8600ac0e38023190a1c0a018c47f088500863f2913f08c9005600a9133001e0d4200ac0430042168c7cc800f002a00c2010c00f0086008400a86f90dea081447b80590e3a378446582f08087008400785a300861c7c38d8159008a23e418389a506060c22022c13f2111010e007803b85ae1b0201bc2d7006b422425586c0806705b41d4824d06ed00860078020806308141b68058802b02fc00a86c1211212ac2d1850c802b00c400a800324d2193c05b82d322660d2a018c0310de61d7c021833280630fcc169402d83e60ba2015c2950d0100a632e92152455009e0018fcf09ea11fc7f3904708420a5c92040238a06064c0eb868f0bb9004e83d845e800716740704001800201b40018012800b00943b34003800639640158029000639640028eb10046133c0134023805a00ec014800303da00147588001006234bc02b8023031e1d2484981a309fe0a9c78a80828063000c0858e58805b00a40018e59000a3ac46728969020203d4697402b822a314a014c00302323962013c10b1a5d007e14b927a80271154497400580063964000869511f2009475a4003800201b416b40018002314c00f8044800300b401480fb008e34bc672808d000604bc75080131bee009c75880011d5200143518eb4800b00b4014800511260a340a64013805a04bc000802a8007000475480051b8200b4113821b18a600cc6fb400197c2000401b85c1000637dc107821100ca0cd42b086248007011c697800318a6014400080370bde3a6420885ed1d66170c0148ce5000a370401881e511260234016821900921e7c39782e5006a04ec17a82391ad20024167801302cd01260238d2f005233940028dc10062000401b85df0bde3a640018c530432012475087a722823ac427e841480931134246841f01f9000e02480031d6101260168001005200144498623017e0b3a001c001006e17bc74c802919ca00b40978ea1091a016c6fb8077008e34bc32f827f09822b7477c8624800300a467280051b8200c444980471a5e023401680fb04ce0a3414482871d623a3c6fb860700aa007c629812f1d42070401384c1000207dc3c387850006183c3b9820b064239f41878d69036a02bc243848d00d1007e0238d2f00520014449802d050e37dc02a82891d1e0a3475882671b82339404680fb0432007c89d4037808e34bc0168f1b1bee01540148ce5011a03ec01b8c53025e3a843b78eb10c0e09fc26080d10d261e1c75a860f081a1894105807f041100de0238d2f005a3c6c6fb8055000a37040148ce5011a03ec10c876f1d6209fc8a087ad0ef61e247d980cf03820764747840714ed001600280a8804f015413f918c800b00b400285a9004e00ce097802b9e9a3b9a013cc53005a001413e85a91d5238b4023802b1a5d001600280471a5e00a4672808d005a) (ReplayFast.packedGroup 6 0x54015800b005a204c504800111e61f7c5f5800700ba067c5b4855d10e62d8c59491b30686135200ac007005a28248d4909b09a9002e0038001005a28243ef881314be08143b3800b00560054753850306c5002e0038beb000223cc504819f0aba074c0e8800b16c500b60038813013644a4002802f139a026c0ed88e1005a001c00088f303420e045f5809b0aba076450c929f12a900be003809b10260004479838114420eac8948e9507e2005c003885d1802026c409800111e60e0401788e1225242640f1802b23522552017c0070136288440991b314321d9c0cc802da13600ae00383cc803b166c00cc00714be28240e881d3088e13f4497400b93424a7c497400180020b040b84001800e002c04d8001125e074c00c8a5e8003001c005809b000200745af4001800e002c04d8fd5005e00045b4802d005613f48b9402f89c200b6003802d0016026c0008b690032007432e8a5f16be2d940ce81d303a224bc4d08447190215dc2ce8755054a204c2448b630dda2c3c4bf834310ba3df4594402d800e0004005809b0cbe00745af801914be07444d0802b09c249fc223402b800e026c52f81d3125e07445b482051ce220cc41a81c318022d8c21884fd16ce1674223401d800e166c005809b0032297c0e981d1125e140c2234019800e026c1f587af1faa135200ac00709c2166c04d8ef30b62003c29f84f109ce24bc7ed8b628003002c003802f013648e47ea881303aa297c32481d10002022c4d0400b800e282401689cd0056005451083b70062002c4fb83e50032287c2ba80070b3a0f941a18f070c4a069400e838f1d19002e0038a09076e07644aa80330b1616740058a1e806744cc50985631e0e16cc00784fd225a2862018c007141200b43d54019800e1c1c1cb8018802b001c50489cd0f56001c5048271002a075450f864900021f4c32c402d9faa4a243cd402b800e026c441875d040a005450f4023800e00845048007005600845b380310046001c1a74023800e00d40d980310042003c011802d13420e342cb819f006621549104033800e053c3c98fa3037a41ec15780a316be10648118fad027203e2016c007006a06cc010803113421d540164031800e00d40d98023071a165c377819f004200ac0078563006e1d549518fa100c2166c1f48033083600c424c8b630002133c30e8e9b0d1a3a5a01bc007001e00d40d985550046158c377802102e2186c28e8b5f2266411c4978b6300de0b2432487f2806b001c011838d004200ac007855b0b3200d40bc8fa1237a1d5401b892f0072411c5b182710876153c56983910c3605c201cc007071a477c0a580cb16bd00de003859902f246f489991df02c6215c24c8000806b001c01a802116be00d4011838d005600a201ac0070042487426a4033800e2d7a018c4e308fa14242aa841b0b4a0832016c1dd125e46cc1ea402b800e1d7c7d88815069d008e3a0800711e5008600380210136008c0168a19006200ac47940318eba026c0e789e7074e1e6c2b190470022284a016c0070136008c4708021001e00ac479838105961d7401689e7074e46fc39a402d800e0084011802b11e6026c1c0802d07ee00c409c89f7074a189417e8e8c8063008404d88e10702003c27481710c4a01e474f402d81362384165800f09d2284c17e8422805737b43cd4023800e008404d91b31432008c47983ef1faa431c28589e7018206c45094023813600ac01189f6805700841c0809b23662864007818525160fd48118ef7202a279c0e6858109ce0e9c23a85af0049008e04d8021070246cc50c8707001e0e9401184e7004a140c50980298c8e009e32c8000804b3a2c1fb874713ce19a47514023801e46cc50c909b0a6243cc50989e7092a2872010c09b001e287c3af80031f6219044aa81e311c2426c8d9833321e6284c50c865f103e2872005c649072e002a00cc7671d2900561f6875f000649a42f9802280230e0482782bd1f25003e0038490801b0af4828400b8fc245ea003c007017e00f2003c025001600a4015828b051a0a1c203826703e2001c00780bf211e0d1c3e38015006200440bb84870b363bcc2da85b70eda26cc252827702aa1614328800c802b00a400580150462003c1a3802b080e0a2c84780bf03fa02440f0858d00410056014802b080e002c145908f001e0d1c3e3828d050e001c00c8f310d7a02440798f49004209dc0fa80148033002c78780290056101c145908f001e0d1c3e390f3068202fc146828704ce001c018801102ee126c243859b003202748888a830b6a16dc13b918f094a02f40168155004e00e2018c1970b0a07242a2833c805700a40058007081e02fc1ef8299001e0d1c3e3924b1fba3bcc2ce8011017616340cb40298016001c0078347005245bc04880f305a2104a014c0290016001c01580110b360b44076840f04a6027a015c00f068e02fc01480070b0a065a014c00b054218fc014895d18bd00a626b800a8043001c0cb80f30041002e00380290022002c0fe802b00bd00a601880070052224a018c00711ee224c05d802b817e4a842c24029801602ea010c2791849005661086871845001e0158029004a3c4c00380bf15c6010400a80110bee0cdc950859b1de608048ae8461009a0854203836f0b0a11bc247830b049a122c12c4015806200ac0148025002a)) (q (ReplayFast.packedGroup 6 0x1414281800f004200ac1df8a2107f205ec0c04009800e00045048ad3001624bc00b80150012006452f85050a06003c011802b16d21e44102903106f2201c47988611082004a00cc0070012138400b8015001624bc0008ad30a0a140c007802b08761a2c334880510023efc41981710cc6186c3aa8771005100260038001002e006c3c88019002a002c4978a0904e2167400e8a5f1e0e197490a85b30d02003c22f89a10a7a139c1828ea3007e06e40048cff046a0bea00ec00700321674504800703a2111a00dc54d0033006c00c87551901006600380190036204c504801d0912118a00ec007003600644098007002e0054005892f00022b4c89982d9005612640b88a5f05760334357401b800e0064005892f1412268400d8005018a3eb478380228037001c00e80191342204c005892f141220bc22f81d114be426c2db801b00550076003801913421d54102800714123bdc062401b800e005c00a800115a628244208fad11e62d045b48169033e148200cc007069e001c5948813002e0054005892f14120004138865d2266117c01580190036297c0338b0f09ca00c200dc007002e00540008ad3141206740ba83c5201d00660038017002a00045698495001d005e003800b125e00045698a0904e2006c52f8017003a13f40138019005a2684899802b242a16744098031161e118c59483c50066030441487970f32300441c814315b623cc0d4817101b20aec00f81a50d6500ce00384fd242a16742bb91330a2e142426d900109b2003c21c8555083641345b4874702863aec9088ebc8063145c17a839f0d8a1b547524019800e002c49784fd1412006c00c8a5e804f001c005892f09fa009a00ec00708be002c900892e802f006c00b801d0055005e00b84ed001d00b6003801b0f6d009e00d8a5f14121d5400ccc810ffd005e00b800709c2006c005892f0032007e2b0843d00f611c42148fd90aee1dbc81f4017800e005c005892f0036297c504801f0b3603243ff401f8036006200bc0170037001c00591b3125d005e2cc80188027211c594400b800e28240e981dd14be26842b1800b0eaa16d487985b91f62162c2cd845f09c2204c0158509014e081424c8ded004623cc27c819f0dde1f3c00a400b800e28240e98a5f03ba26840058013000e37b47dc87de8027001c00b8015003600ac504800b036e07744d0800115a62da401388f30fbe417400f832510ba14a400788090025009e003800115a628240e98a5f03ba26840bc884123222ca4060815f02e1005e003801b005628240ee89a103a6297c0008ad3207a031c7ef8b67100e3ee4430801716d1006e0038a0903ba26842b181d314be00045698fcf208e003c011801516d218544038861002f4174423815311e5002e0038a0903ba26842b180fb00022b4c0058b671f722da41cc8667002e411c34082d51cb5005e00380fb0002158c1cc859d0b663ee401580a705aa396c665868124f60c9404281048017001c50481d314be07744d087070016001c8d48fcf0045002e003800115a60afc50481d314be07744d0817901f600ac05380cb207a052c00a86fb01ce42e416a8cca8003001c138800b002e2824000801b125e009c409802d0eaa00c452f802303ba153c7e789a100fa00ac3ea86fa8063001c00b8a090002006c1b1402d800e005c000801b125e28243d9851f0015009e00380170002006c4978a09001609c401683f70f6500060038001010d006e00380170016006c52f8a09004e2d9c2ce875f1f421ffa013c007002e1c1c01889a1226612640134031800e005c504800b00360312016d26900061d7c2f9826e805343cc22f401b80460fdc06f85052359005e005809b002e006c01489cd0af60fdc8534017802e1e6a014c09b0016006c4e68f070041006e04d8575002f002c00b80150cf2038c00581cf0f55005e04d800b002e1d747dc8a1e802f001c005800111e609c400b817900420fdc8d8854f1f9e3c544098d890056066c1c081610aba142422f40178f56001c00088f30ac6002c899802b1eda204c1c080288017001c005859d040a005c00d809b144200b44aa856322663c1c2d9802b001e13f400a8171034a0b1c196402d800e0004479801b013628843788017040a002c2ce8031002a07644e6928b1e0e00b44fb40318036026c00b802fa366200a00dc007002e0814005859d000223cc5048b69033e007c378801b134200bc00a91b3003100be00386f103a2297c9458f07165200b6299800e8037001c2ce91330a5200ac213921508be13f428481510029005e0038017013624bc3d98007000223cc102801701362da40168b29105a21747bf83bd125e1bc4005859d010e029447c801b045607744d08179242a039416b84a10a2a332a016c007002e026c497800111e6007c1a18794803f001c04d815b05b5005e003800b0b3a00044798a091442238416583ab005a00bc3cd9215002e0fc47e2834301de0dec2618e51003e3a4200bc00702e2282400088f314420eac3788205001627dc00b86df0a5e217442f886106f63efc3e588390a52117c01883251f9e0054015814512fe14dc1ad83268063001c50482cb001e01e403785550d62116432f84c308363f9c015402f89de13ac278802b002a1074007402d800e209a00ac0071432026c5b1400b800e1d9c0038205000e) (ReplayFast.packedGroup 4 0x4004809b13ce000c06681bf097e19a4002875f102606c4015800d1a6a1f4c07b400d8012000404d89e7000603340d8802b0b3606fc005c4eb09ce238400791330f89001600480010136279c334800509d6139427388e10056003c2cd81ae800b3a8c2018ed080070004004809b13ce19a4004809b139a002c00184e509ce0032001c00700060024000809b13ce0af425f801b018246b400e83bf0d023b44002859d1e0e48540078955097a05c200ec0070746002404d802307de158484e88f31eda00941c088128037001c00180010012026c4f38017004615847e78f6d005600660d88812802f001c00480010136279c15e84bf077e1a047688e6b1a6a0014091859d18c63c1c90a80138efa05c2001c0090136238427580130006166c90a879a8027002404d88e109d600044f380c7099242dc006c00f1f9e00aa005c009013600044f384e1001a002c47080c7099242dc00784ff00550036003880710c21384004809b139a00044f3800b000613fc01083bf14424174202818080070004004809b13ce2384063802b0362287c2ce80030eaa3e843cd4003800e002404d800113ce031c0d88a1f100e2184400883310161ee40068641000628841da905d080a121414188f313ee1bac11581a707ce0dd2005c0070012026c4e6800113ce))) (q (q (ReplayFast.packedGroup 3 0x160038003002a158c823802b0002002404d89e71442199c10282bd10261d9c6bd864709a24a7c430850f21d1000e003800b000a0004004809b13ce000c06681bf0f560764281895500563ee400c400b800a138400080090136279c00183b3019a06fc25f84cd14421d6c29c87ab10c21414403868b001d001600080090136279c00180cd037e12fc00284cd0f5607644aa8017226613940154005800a002404d800303b232044aa4005800e001400080090136279c00180cd037e1d7c3a38813057a06c4015859b0016166c00080090136279c00183b3019a06fc25f8d311cc203dc091913318b23c1c0094005800e) (ReplayFast.packedGroup 2 0x3400784ed0836001c31281a51d863b2a006d20109fa158c00f80aa8017000c00a800901362554017879a800b001c10280090136288400180150002279c002859d242a13f447081db0016417442381808017001c0018015000a167490a84e1064a003c00080090136279c5108667040a218441c866302e1)) (q (ReplayFast.packedGroup 1 0x279c0058563000a411c7b6802b10261d7400687ab06fe37b41d6801111e500360038003002a002c2b19047005600147b688130c8e13f4900921508be) (ReplayFast.packedGroup 0 0x70006005400080090136))))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok25386 : (runProg 6 (evenMask 217) (s25386,get4 s25386 0) p25386).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit012347.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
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
  have Z158 := (m.upC 3 0 [7, 11, 19] (by decide))
  have Z159 := (m.upC 3 0 [7, 11, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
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
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z221 := (m.upC 4 1 [5, 6, 0] (by decide))
  have Z225 := (m.upC 4 1 [5, 0, 12] (by decide))
  have Z226 := (m.upC 4 1 [5, 0, 20] (by decide))
  have Z227 := (m.upC 4 1 [5, 0, 36] (by decide))
  have Z232 := (m.upC 4 1 [6, 0, 20] (by decide))
  have Z233 := (m.upC 4 1 [6, 0, 36] (by decide))
  have Z237 := (m.upC 4 1 [0, 12, 20] (by decide))
  have Z239 := (m.upC 4 1 [0, 20, 36] (by decide))
  have Z244 := (m.lowC 4 1 [5, 6, 12, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z261 := (m.upC 5 0 [7, 13, 21] (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z265 := (m.upC 5 0 [1, 13, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z269 := (m.lowC 5 0 [4, 7, 1, 13, 37] (by decide))
  have Z277 := (m.upC 5 1 [4, 7, 37] (by decide))
  have Z286 := (m.upC 5 1 [7, 1, 37] (by decide))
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
  have Z315 := (m.upC 6 0 [4, 14, 38] (by decide))
  have Z318 := (m.upC 6 0 [2, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z321 := (m.lowC 6 0 [7, 4, 2, 14, 22] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z324 := (m.lowC 6 0 [7, 4, 14, 22, 38] (by decide))
  have Z325 := (m.lowC 6 0 [7, 2, 14, 22, 38] (by decide))
  have Z328 := (m.upC 6 1 [7, 4, 14] (by decide))
  have Z330 := (m.upC 6 1 [7, 4, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z333 := (m.upC 6 1 [7, 2, 38] (by decide))
  have Z334 := (m.upC 6 1 [7, 14, 22] (by decide))
  have Z335 := (m.upC 6 1 [7, 14, 38] (by decide))
  have Z336 := (m.upC 6 1 [7, 22, 38] (by decide))
  have Z340 := (m.upC 6 1 [4, 14, 22] (by decide))
  have Z341 := (m.upC 6 1 [4, 14, 38] (by decide))
  have Z342 := (m.upC 6 1 [4, 22, 38] (by decide))
  have Z343 := (m.upC 6 1 [2, 14, 22] (by decide))
  have Z344 := (m.upC 6 1 [2, 14, 38] (by decide))
  have Z346 := (m.upC 6 1 [14, 22, 38] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z351 := (m.lowC 6 1 [7, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z355 := (m.upC 7 0 [6, 5, 15] (by decide))
  have Z356 := (m.upC 7 0 [6, 5, 23] (by decide))
  have Z357 := (m.upC 7 0 [6, 5, 39] (by decide))
  have Z358 := (m.upC 7 0 [6, 3, 15] (by decide))
  have Z359 := (m.upC 7 0 [6, 3, 23] (by decide))
  have Z360 := (m.upC 7 0 [6, 3, 39] (by decide))
  have Z361 := (m.upC 7 0 [6, 15, 23] (by decide))
  have Z363 := (m.upC 7 0 [6, 23, 39] (by decide))
  have Z364 := (m.upC 7 0 [5, 3, 15] (by decide))
  have Z365 := (m.upC 7 0 [5, 3, 23] (by decide))
  have Z368 := (m.upC 7 0 [5, 15, 39] (by decide))
  have Z370 := (m.upC 7 0 [3, 15, 23] (by decide))
  have Z371 := (m.upC 7 0 [3, 15, 39] (by decide))
  have Z372 := (m.upC 7 0 [3, 23, 39] (by decide))
  have Z373 := (m.upC 7 0 [15, 23, 39] (by decide))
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
  have Z481 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z483 := (m.lowC 9 0 [8, 11, 1, 25, 41] (by decide))
  have Z484 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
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
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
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
  have Z673 := (m.upC 13 0 [12, 15, 5] (by decide))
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
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z772 := (m.lowC 14 1 [15, 12, 10, 6, 46] (by decide))
  have Z773 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z774 := (m.lowC 14 1 [15, 12, 6, 30, 46] (by decide))
  have Z775 := (m.lowC 14 1 [15, 10, 6, 30, 46] (by decide))
  have Z776 := (m.lowC 14 1 [12, 10, 6, 30, 46] (by decide))
  have Z777 := (m.sepC 15 (by decide))
  have Z778 := (m.upC 15 0 [14, 13, 11] (by decide))
  have Z779 := (m.upC 15 0 [14, 13, 7] (by decide))
  have Z780 := (m.upC 15 0 [14, 13, 31] (by decide))
  have Z782 := (m.upC 15 0 [14, 11, 7] (by decide))
  have Z783 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z785 := (m.upC 15 0 [14, 7, 31] (by decide))
  have Z788 := (m.upC 15 0 [13, 11, 7] (by decide))
  have Z789 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z791 := (m.upC 15 0 [13, 7, 31] (by decide))
  have Z794 := (m.upC 15 0 [11, 7, 31] (by decide))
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
  have Z907 := (m.lowC 17 0 [16, 19, 25, 1, 49] (by decide))
  have Z929 := (m.upC 17 1 [25, 1, 49] (by decide))
  have Z930 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z931 := (m.lowC 17 1 [16, 19, 21, 25, 49] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z957 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z1042 := (m.sepC 20 (by decide))
  have Z1044 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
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
  have Z1148 := (m.sepC 22 (by decide))
  have Z1151 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1154 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1155 := (m.upC 22 0 [23, 18, 54] (by decide))
  have Z1158 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1159 := (m.upC 22 0 [20, 18, 30] (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1163 := (m.upC 22 0 [20, 30, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1165 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1166 := (m.upC 22 0 [18, 30, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1168 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1172 := (m.lowC 22 0 [23, 20, 30, 6, 54] (by decide))
  have Z1173 := (m.lowC 22 0 [23, 18, 30, 6, 54] (by decide))
  have Z1175 := (m.upC 22 1 [23, 20, 18] (by decide))
  have Z1176 := (m.upC 22 1 [23, 20, 30] (by decide))
  have Z1177 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1178 := (m.upC 22 1 [23, 20, 54] (by decide))
  have Z1179 := (m.upC 22 1 [23, 18, 30] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1181 := (m.upC 22 1 [23, 18, 54] (by decide))
  have Z1183 := (m.upC 22 1 [23, 30, 54] (by decide))
  have Z1184 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1185 := (m.upC 22 1 [20, 18, 30] (by decide))
  have Z1186 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1187 := (m.upC 22 1 [20, 18, 54] (by decide))
  have Z1189 := (m.upC 22 1 [20, 30, 54] (by decide))
  have Z1190 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1192 := (m.upC 22 1 [18, 30, 54] (by decide))
  have Z1193 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1194 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1199 := (m.lowC 22 1 [23, 18, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1201 := (m.sepC 23 (by decide))
  have Z1202 := (m.upC 23 0 [22, 21, 19] (by decide))
  have Z1205 := (m.upC 23 0 [22, 21, 55] (by decide))
  have Z1206 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1208 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1210 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1211 := (m.upC 23 0 [22, 7, 55] (by decide))
  have Z1214 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1216 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1217 := (m.upC 23 0 [21, 7, 55] (by decide))
  have Z1219 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1220 := (m.upC 23 0 [19, 7, 55] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1249 := (m.lowC 23 1 [22, 21, 19, 31, 55] (by decide))
  have Z1250 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1251 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1252 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1253 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1281 := (m.upC 24 1 [25, 26, 28] (by decide))
  have Z1286 := (m.upC 24 1 [25, 28, 8] (by decide))
  have Z1287 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1293 := (m.upC 24 1 [26, 28, 56] (by decide))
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
  have Z1330 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1335 := (m.upC 25 1 [24, 27, 17] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1337 := (m.upC 25 1 [24, 27, 57] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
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
  have Z1387 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1388 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1389 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1391 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1393 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1395 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1404 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1412 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1413 := (m.sepC 27 (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1442 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1445 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1451 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1461 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1462 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1463 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1464 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1465 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1467 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1468 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1471 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1472 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1489 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1490 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1491 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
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
  have Z1533 := (m.upC 29 0 [31, 21, 13] (by decide))
  have Z1534 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1536 := (m.upC 29 0 [25, 21, 13] (by decide))
  have Z1537 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1538 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1539 := (m.upC 29 0 [21, 13, 61] (by decide))
  have Z1572 := (m.sepC 30 (by decide))
  have Z1573 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1574 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1575 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1576 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1577 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1578 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1579 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1580 := (m.upC 30 0 [31, 22, 14] (by decide))
  have Z1581 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1582 := (m.upC 30 0 [31, 14, 62] (by decide))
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
  have Z1620 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1625 := (m.sepC 31 (by decide))
  have Z1628 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1633 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1635 := (m.upC 31 0 [30, 15, 63] (by decide))
  have Z1641 := (m.upC 31 0 [29, 15, 63] (by decide))
  have Z1647 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1656 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1658 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1660 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1669 := (m.upC 31 1 [27, 23, 63] (by decide))
  have Z1675 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1688 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1771 := (m.upC 33 1 [35, 41, 49] (by decide))
  have Z1773 := (m.upC 33 1 [35, 49, 1] (by decide))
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
  have Z1849 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1850 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1853 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1856 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1858 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1859 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1862 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1866 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1867 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1869 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1870 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1875 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1876 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1877 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1879 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1880 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1882 := (m.upC 35 1 [39, 51, 3] (by decide))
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
  have Z1939 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1943 := (m.sepC 37 (by decide))
  have Z1950 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1953 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1956 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1962 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1964 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.lowC 37 0 [36, 39, 33, 45, 5] (by decide))
  have Z1966 := (m.lowC 37 0 [36, 39, 33, 53, 5] (by decide))
  have Z1967 := (m.lowC 37 0 [36, 39, 45, 53, 5] (by decide))
  have Z1968 := (m.lowC 37 0 [36, 33, 45, 53, 5] (by decide))
  have Z1969 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1972 := (m.upC 37 1 [36, 39, 53] (by decide))
  have Z1973 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1976 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1979 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1981 := (m.upC 37 1 [39, 33, 53] (by decide))
  have Z1982 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1983 := (m.upC 37 1 [39, 45, 53] (by decide))
  have Z1985 := (m.upC 37 1 [39, 53, 5] (by decide))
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
  have Z2006 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z2017 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
  have Z2018 := (m.lowC 38 0 [39, 36, 34, 46, 6] (by decide))
  have Z2020 := (m.lowC 38 0 [39, 36, 46, 54, 6] (by decide))
  have Z2021 := (m.lowC 38 0 [39, 34, 46, 54, 6] (by decide))
  have Z2026 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z2029 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z2032 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2035 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2038 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2041 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2043 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2044 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2046 := (m.lowC 38 1 [39, 36, 46, 54, 6] (by decide))
  have Z2047 := (m.lowC 38 1 [39, 34, 46, 54, 6] (by decide))
  have Z2048 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2049 := (m.sepC 39 (by decide))
  have Z2050 := (m.upC 39 0 [38, 37, 35] (by decide))
  have Z2052 := (m.upC 39 0 [38, 37, 55] (by decide))
  have Z2055 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2056 := (m.upC 39 0 [38, 35, 7] (by decide))
  have Z2059 := (m.upC 39 0 [38, 55, 7] (by decide))
  have Z2061 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2065 := (m.upC 39 0 [37, 55, 7] (by decide))
  have Z2068 := (m.upC 39 0 [35, 55, 7] (by decide))
  have Z2076 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2077 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2079 := (m.upC 39 1 [38, 37, 7] (by decide))
  have Z2080 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2082 := (m.upC 39 1 [38, 35, 7] (by decide))
  have Z2084 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2086 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2088 := (m.upC 39 1 [37, 35, 7] (by decide))
  have Z2090 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2093 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2098 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2103 := (m.upC 40 0 [41, 42, 44] (by decide))
  have Z2114 := (m.upC 40 0 [42, 44, 56] (by decide))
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
  have Z2180 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2201 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2202 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2203 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2204 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2205 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2206 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2208 := (m.pinC 42 0 (by decide))
  have Z2209 := (m.pinC 42 1 (by decide))
  have Z2213 := (m.upC 42 0 [43, 58] (by decide))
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
  have Z2238 := (m.upC 42 1 [34, 58] (by decide))
  have Z2239 := (m.upC 42 1 [34, 10] (by decide))
  have Z2240 := (m.upC 42 1 [58, 10] (by decide))
  have Z2241 := (m.lowC 42 1 [43, 40, 46, 34, 58, 10] (by decide))
  have Z2242 := (m.sepC 43 (by decide))
  have Z2244 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2246 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2251 := (m.upC 43 0 [42, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2270 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2272 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2273 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2277 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2295 := (m.pinC 44 0 (by decide))
  have Z2296 := (m.pinC 44 1 (by decide))
  have Z2299 := (m.upC 44 0 [45, 36] (by decide))
  have Z2300 := (m.upC 44 0 [45, 60] (by decide))
  have Z2306 := (m.upC 44 0 [40, 36] (by decide))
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
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2495 := (m.upC 48 0 [50, 52] (by decide))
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
  have Z2574 := (m.lowC 49 1 [51, 53, 57, 33, 17] (by decide))
  have Z2575 := (m.sepC 50 (by decide))
  have Z2576 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2579 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2588 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2602 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2604 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2605 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2613 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2614 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2616 := (m.upC 50 1 [48, 58, 18] (by decide))
  have Z2617 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2626 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2647 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2679 := (m.lowC 51 1 [50, 55, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2681 := (m.sepC 52 (by decide))
  have Z2682 := (m.upC 52 0 [53, 54, 48] (by decide))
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
  have Z2746 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2747 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2748 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2749 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2750 := (m.upC 53 0 [55, 37, 21] (by decide))
  have Z2754 := (m.upC 53 0 [61, 37, 21] (by decide))
  have Z2768 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2777 := (m.upC 53 1 [49, 61, 37] (by decide))
  have Z2781 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2782 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2783 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2784 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2785 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2787 := (m.sepC 54 (by decide))
  have Z2790 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2793 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2795 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2796 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2797 := (m.upC 54 0 [55, 38, 22] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2827 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2828 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2829 := (m.upC 54 1 [52, 38, 22] (by decide))
  have Z2830 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2831 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2832 := (m.upC 54 1 [50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [62, 38, 22] (by decide))
  have Z2834 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2835 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2836 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2837 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2838 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2841 := (m.upC 55 0 [54, 53, 51] (by decide))
  have Z2842 := (m.upC 55 0 [54, 53, 63] (by decide))
  have Z2843 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2844 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2845 := (m.upC 55 0 [54, 51, 63] (by decide))
  have Z2846 := (m.upC 55 0 [54, 51, 39] (by decide))
  have Z2847 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2848 := (m.upC 55 0 [54, 63, 39] (by decide))
  have Z2849 := (m.upC 55 0 [54, 63, 23] (by decide))
  have Z2850 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2851 := (m.upC 55 0 [53, 51, 63] (by decide))
  have Z2852 := (m.upC 55 0 [53, 51, 39] (by decide))
  have Z2853 := (m.upC 55 0 [53, 51, 23] (by decide))
  have Z2854 := (m.upC 55 0 [53, 63, 39] (by decide))
  have Z2855 := (m.upC 55 0 [53, 63, 23] (by decide))
  have Z2857 := (m.upC 55 0 [51, 63, 39] (by decide))
  have Z2858 := (m.upC 55 0 [51, 63, 23] (by decide))
  have Z2859 := (m.upC 55 0 [51, 39, 23] (by decide))
  have Z2860 := (m.upC 55 0 [63, 39, 23] (by decide))
  have Z2861 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2863 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2864 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2865 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2902 := (m.upC 56 0 [57, 48, 24] (by decide))
  have Z2921 := (m.upC 56 1 [57, 58, 48] (by decide))
  have Z2924 := (m.upC 56 1 [57, 60, 48] (by decide))
  have Z2928 := (m.upC 56 1 [57, 48, 24] (by decide))
  have Z2934 := (m.upC 56 1 [58, 48, 24] (by decide))
  have Z2937 := (m.upC 56 1 [60, 48, 24] (by decide))
  have Z2942 := (m.lowC 56 1 [57, 58, 60, 40, 24] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2971 := (m.lowC 57 0 [56, 61, 49, 41, 25] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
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
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3037 := (m.upC 58 1 [56, 62, 42] (by decide))
  have Z3041 := (m.upC 58 1 [56, 42, 26] (by decide))
  have Z3042 := (m.upC 58 1 [62, 50, 42] (by decide))
  have Z3044 := (m.upC 58 1 [62, 42, 26] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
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
  have Z3186 := (m.upC 61 1 [60, 63, 53] (by decide))
  have Z3189 := (m.upC 61 1 [60, 57, 53] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3238 := (m.upC 62 1 [63, 60, 58] (by decide))
  have Z3239 := (m.upC 62 1 [63, 60, 54] (by decide))
  have Z3241 := (m.upC 62 1 [63, 60, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3252 := (m.upC 62 1 [60, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3264 := (m.sepC 63 (by decide))
  have Z3266 := (m.upC 63 0 [62, 61, 55] (by decide))
  have Z3268 := (m.upC 63 0 [62, 61, 31] (by decide))
  have Z3273 := (m.upC 63 0 [62, 55, 31] (by decide))
  have Z3279 := (m.upC 63 0 [61, 55, 31] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3455 := (m.bitC 13 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3458 := (m.bitC 13 5 (by decide))
  have Z3462 := (m.bitC 14 1 (by decide))
  have Z3464 := (m.bitC 14 3 (by decide))
  have Z3465 := (m.bitC 14 4 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3543 := (m.bitC 22 5 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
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
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3688 := (m.bitC 38 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3738 := (m.bitC 44 3 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3765 := (m.bitC 48 0 (by decide))
  have Z3769 := (m.bitC 48 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3842 := (m.bitC 57 0 (by decide))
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
  have Z3980 := (m.poolC true [7, 13] [32] 0 1 (by decide))
  have Z4006 := (m.poolC true [7, 28] [16] 1 0 (by decide))
  have Z4012 := (m.poolC true [7, 31] [32] 0 1 (by decide))
  have Z4020 := (m.poolC true [7, 37] [32] 0 1 (by decide))
  have Z4038 := (m.poolC true [7, 59] [16] 1 0 (by decide))
  have Z4040 := (m.poolC true [7, 59] [32] 0 1 (by decide))
  have Z4052 := (m.poolC true [11, 13] [32] 0 1 (by decide))
  have Z4070 := (m.poolC true [11, 25] [16] 1 0 (by decide))
  have Z4078 := (m.poolC true [11, 28] [16] 1 0 (by decide))
  have Z4098 := (m.poolC true [11, 41] [16] 1 0 (by decide))
  have Z4112 := (m.poolC true [11, 59] [32] 0 1 (by decide))
  have Z4124 := (m.poolC true [13, 14] [32] 0 1 (by decide))
  have Z4146 := (m.poolC true [13, 28] [16] 1 0 (by decide))
  have Z4152 := (m.poolC true [13, 31] [32] 0 1 (by decide))
  have Z4156 := (m.poolC true [13, 35] [32] 0 1 (by decide))
  have Z4178 := (m.poolC true [13, 59] [16] 1 0 (by decide))
  have Z4180 := (m.poolC true [13, 59] [32] 0 1 (by decide))
  have Z4188 := (m.poolC true [13, 62] [32] 0 1 (by decide))
  have Z4202 := (m.poolC true [14, 25] [16] 1 0 (by decide))
  have Z4216 := (m.poolC true [14, 31] [32] 0 1 (by decide))
  have Z4244 := (m.poolC true [14, 59] [32] 0 1 (by decide))
  have Z4259 := (m.poolC true [19, 22] [32] 0 0 (by decide))
  have Z4270 := (m.poolC true [19, 28] [16] 1 0 (by decide))
  have Z4302 := (m.poolC true [19, 59] [16] 1 0 (by decide))
  have Z4304 := (m.poolC true [19, 59] [32] 0 1 (by decide))
  have Z4378 := (m.poolC true [22, 28] [16] 1 0 (by decide))
  have Z4458 := (m.poolC true [25, 59] [16] 1 0 (by decide))
  have Z4460 := (m.poolC true [25, 59] [32] 0 1 (by decide))
  have Z4470 := (m.poolC true [26, 28] [16] 1 0 (by decide))
  have Z4490 := (m.poolC true [26, 41] [16] 1 0 (by decide))
  have Z4542 := (m.poolC true [28, 59] [16] 1 0 (by decide))
  have Z4544 := (m.poolC true [28, 59] [32] 0 1 (by decide))
  have Z4550 := (m.poolC true [28, 62] [16] 1 0 (by decide))
  have Z4578 := (m.poolC true [31, 59] [16] 1 0 (by decide))
  have Z4580 := (m.poolC true [31, 59] [32] 0 1 (by decide))
  have Z4610 := (m.poolC true [35, 59] [16] 1 0 (by decide))
  have Z4612 := (m.poolC true [35, 59] [32] 0 1 (by decide))
  have Z4640 := (m.poolC true [37, 59] [32] 0 1 (by decide))
  have Z4662 := (m.poolC true [38, 59] [16] 1 0 (by decide))
  have Z4664 := (m.poolC true [38, 59] [32] 0 1 (by decide))
  have Z4684 := (m.poolC true [41, 59] [32] 0 1 (by decide))
  have Z4689 := (m.poolC true [41, 62] [16] 0 0 (by decide))
  have Z4691 := (m.poolC true [41, 62] [32] 0 0 (by decide))
  have Z4722 := (m.poolC true [59, 61] [16] 1 0 (by decide))
  have Z4724 := (m.poolC true [59, 61] [32] 0 1 (by decide))
  have Z4726 := (m.poolC true [59, 62] [16] 1 0 (by decide))
  have Z4728 := (m.poolC true [59, 62] [32] 0 1 (by decide))
  have Z4733 := (m.poolC true [7, 11, 13] [] 0 0 (by decide))
  have Z4735 := (m.poolC true [7, 11, 19] [] 0 0 (by decide))
  have Z4738 := (m.poolC true [7, 11, 25] [] 0 0 (by decide))
  have Z4740 := (m.poolC true [7, 11, 28] [] 0 0 (by decide))
  have Z4741 := (m.poolC true [7, 11, 31] [] 0 0 (by decide))
  have Z4743 := (m.poolC true [7, 11, 37] [] 0 0 (by decide))
  have Z4745 := (m.poolC true [7, 11, 41] [] 0 0 (by decide))
  have Z4748 := (m.poolC true [7, 11, 59] [] 0 0 (by decide))
  have Z4749 := (m.poolC true [7, 11, 61] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4752 := (m.poolC true [7, 13, 19] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4757 := (m.poolC true [7, 13, 28] [] 0 0 (by decide))
  have Z4758 := (m.poolC true [7, 13, 31] [] 0 0 (by decide))
  have Z4759 := (m.poolC true [7, 13, 35] [] 0 0 (by decide))
  have Z4765 := (m.poolC true [7, 13, 59] [] 0 0 (by decide))
  have Z4766 := (m.poolC true [7, 13, 61] [] 0 0 (by decide))
  have Z4767 := (m.poolC true [7, 13, 62] [] 0 0 (by decide))
  have Z4768 := (m.poolC true [7, 14, 19] [] 0 0 (by decide))
  have Z4770 := (m.poolC true [7, 14, 22] [] 0 0 (by decide))
  have Z4771 := (m.poolC true [7, 14, 25] [] 0 0 (by decide))
  have Z4772 := (m.poolC true [7, 14, 26] [] 0 0 (by decide))
  have Z4774 := (m.poolC true [7, 14, 31] [] 0 0 (by decide))
  have Z4781 := (m.poolC true [7, 14, 59] [] 0 0 (by decide))
  have Z4782 := (m.poolC true [7, 14, 61] [] 0 0 (by decide))
  have Z4783 := (m.poolC true [7, 14, 62] [] 0 0 (by decide))
  have Z4788 := (m.poolC true [7, 19, 28] [] 0 0 (by decide))
  have Z4789 := (m.poolC true [7, 19, 31] [] 0 0 (by decide))
  have Z4793 := (m.poolC true [7, 19, 41] [] 0 0 (by decide))
  have Z4796 := (m.poolC true [7, 19, 59] [] 0 0 (by decide))
  have Z4798 := (m.poolC true [7, 19, 62] [] 0 0 (by decide))
  have Z4814 := (m.poolC true [7, 22, 26] [] 0 0 (by decide))
  have Z4815 := (m.poolC true [7, 22, 28] [] 0 0 (by decide))
  have Z4816 := (m.poolC true [7, 22, 31] [] 0 0 (by decide))
  have Z4823 := (m.poolC true [7, 22, 59] [] 0 0 (by decide))
  have Z4824 := (m.poolC true [7, 22, 61] [] 0 0 (by decide))
  have Z4825 := (m.poolC true [7, 22, 62] [] 0 0 (by decide))
  have Z4830 := (m.poolC true [7, 25, 37] [] 0 0 (by decide))
  have Z4831 := (m.poolC true [7, 25, 38] [] 0 0 (by decide))
  have Z4835 := (m.poolC true [7, 25, 59] [] 0 0 (by decide))
  have Z4836 := (m.poolC true [7, 25, 61] [] 0 0 (by decide))
  have Z4837 := (m.poolC true [7, 25, 62] [] 0 0 (by decide))
  have Z4838 := (m.poolC true [7, 26, 28] [] 0 0 (by decide))
  have Z4839 := (m.poolC true [7, 26, 31] [] 0 0 (by decide))
  have Z4842 := (m.poolC true [7, 26, 38] [] 0 0 (by decide))
  have Z4846 := (m.poolC true [7, 26, 59] [] 0 0 (by decide))
  have Z4848 := (m.poolC true [7, 26, 62] [] 0 0 (by decide))
  have Z4850 := (m.poolC true [7, 28, 35] [] 0 0 (by decide))
  have Z4851 := (m.poolC true [7, 28, 37] [] 0 0 (by decide))
  have Z4852 := (m.poolC true [7, 28, 38] [] 0 0 (by decide))
  have Z4856 := (m.poolC true [7, 28, 59] [] 0 0 (by decide))
  have Z4858 := (m.poolC true [7, 28, 62] [] 0 0 (by decide))
  have Z4860 := (m.poolC true [7, 31, 37] [] 0 0 (by decide))
  have Z4861 := (m.poolC true [7, 31, 38] [] 0 0 (by decide))
  have Z4865 := (m.poolC true [7, 31, 59] [] 0 0 (by decide))
  have Z4866 := (m.poolC true [7, 31, 61] [] 0 0 (by decide))
  have Z4870 := (m.poolC true [7, 35, 41] [] 0 0 (by decide))
  have Z4873 := (m.poolC true [7, 35, 59] [] 0 0 (by decide))
  have Z4875 := (m.poolC true [7, 35, 62] [] 0 0 (by decide))
  have Z4880 := (m.poolC true [7, 37, 59] [] 0 0 (by decide))
  have Z4881 := (m.poolC true [7, 37, 61] [] 0 0 (by decide))
  have Z4882 := (m.poolC true [7, 37, 62] [] 0 0 (by decide))
  have Z4886 := (m.poolC true [7, 38, 59] [] 0 0 (by decide))
  have Z4891 := (m.poolC true [7, 41, 59] [] 0 0 (by decide))
  have Z4901 := (m.poolC true [7, 59, 61] [] 0 0 (by decide))
  have Z4902 := (m.poolC true [7, 59, 62] [] 0 0 (by decide))
  have Z4903 := (m.poolC true [7, 61, 62] [] 0 0 (by decide))
  have Z4904 := (m.poolC true [11, 13, 14] [] 0 0 (by decide))
  have Z4905 := (m.poolC true [11, 13, 19] [] 0 0 (by decide))
  have Z4910 := (m.poolC true [11, 13, 28] [] 0 0 (by decide))
  have Z4911 := (m.poolC true [11, 13, 31] [] 0 0 (by decide))
  have Z4913 := (m.poolC true [11, 13, 37] [] 0 0 (by decide))
  have Z4915 := (m.poolC true [11, 13, 41] [] 0 0 (by decide))
  have Z4918 := (m.poolC true [11, 13, 59] [] 0 0 (by decide))
  have Z4919 := (m.poolC true [11, 13, 61] [] 0 0 (by decide))
  have Z4920 := (m.poolC true [11, 13, 62] [] 0 0 (by decide))
  have Z4921 := (m.poolC true [11, 14, 19] [] 0 0 (by decide))
  have Z4923 := (m.poolC true [11, 14, 22] [] 0 0 (by decide))
  have Z4924 := (m.poolC true [11, 14, 25] [] 0 0 (by decide))
  have Z4927 := (m.poolC true [11, 14, 31] [] 0 0 (by decide))
  have Z4931 := (m.poolC true [11, 14, 41] [] 0 0 (by decide))
  have Z4934 := (m.poolC true [11, 14, 59] [] 0 0 (by decide))
  have Z4935 := (m.poolC true [11, 14, 61] [] 0 0 (by decide))
  have Z4938 := (m.poolC true [11, 19, 22] [] 0 0 (by decide))
  have Z4939 := (m.poolC true [11, 19, 25] [] 0 0 (by decide))
  have Z4941 := (m.poolC true [11, 19, 28] [] 0 0 (by decide))
  have Z4946 := (m.poolC true [11, 19, 41] [] 0 0 (by decide))
  have Z4949 := (m.poolC true [11, 19, 59] [] 0 0 (by decide))
  have Z4950 := (m.poolC true [11, 19, 61] [] 0 0 (by decide))
  have Z4951 := (m.poolC true [11, 19, 62] [] 0 0 (by decide))
  have Z4966 := (m.poolC true [11, 22, 25] [] 0 0 (by decide))
  have Z4967 := (m.poolC true [11, 22, 26] [] 0 0 (by decide))
  have Z4968 := (m.poolC true [11, 22, 28] [] 0 0 (by decide))
  have Z4976 := (m.poolC true [11, 22, 59] [] 0 0 (by decide))
  have Z4977 := (m.poolC true [11, 22, 61] [] 0 0 (by decide))
  have Z4978 := (m.poolC true [11, 22, 62] [] 0 0 (by decide))
  have Z4980 := (m.poolC true [11, 25, 28] [] 0 0 (by decide))
  have Z4981 := (m.poolC true [11, 25, 31] [] 0 0 (by decide))
  have Z4982 := (m.poolC true [11, 25, 35] [] 0 0 (by decide))
  have Z4983 := (m.poolC true [11, 25, 37] [] 0 0 (by decide))
  have Z4988 := (m.poolC true [11, 25, 59] [] 0 0 (by decide))
  have Z4989 := (m.poolC true [11, 25, 61] [] 0 0 (by decide))
  have Z4992 := (m.poolC true [11, 26, 31] [] 0 0 (by decide))
  have Z4996 := (m.poolC true [11, 26, 41] [] 0 0 (by decide))
  have Z4999 := (m.poolC true [11, 26, 59] [] 0 0 (by decide))
  have Z5000 := (m.poolC true [11, 26, 61] [] 0 0 (by decide))
  have Z5003 := (m.poolC true [11, 28, 35] [] 0 0 (by decide))
  have Z5009 := (m.poolC true [11, 28, 59] [] 0 0 (by decide))
  have Z5010 := (m.poolC true [11, 28, 61] [] 0 0 (by decide))
  have Z5011 := (m.poolC true [11, 28, 62] [] 0 0 (by decide))
  have Z5015 := (m.poolC true [11, 31, 41] [] 0 0 (by decide))
  have Z5018 := (m.poolC true [11, 31, 59] [] 0 0 (by decide))
  have Z5019 := (m.poolC true [11, 31, 61] [] 0 0 (by decide))
  have Z5023 := (m.poolC true [11, 35, 41] [] 0 0 (by decide))
  have Z5026 := (m.poolC true [11, 35, 59] [] 0 0 (by decide))
  have Z5027 := (m.poolC true [11, 35, 61] [] 0 0 (by decide))
  have Z5033 := (m.poolC true [11, 37, 59] [] 0 0 (by decide))
  have Z5034 := (m.poolC true [11, 37, 61] [] 0 0 (by decide))
  have Z5035 := (m.poolC true [11, 37, 62] [] 0 0 (by decide))
  have Z5039 := (m.poolC true [11, 38, 59] [] 0 0 (by decide))
  have Z5040 := (m.poolC true [11, 38, 61] [] 0 0 (by decide))
  have Z5044 := (m.poolC true [11, 41, 59] [] 0 0 (by decide))
  have Z5045 := (m.poolC true [11, 41, 61] [] 0 0 (by decide))
  have Z5046 := (m.poolC true [11, 41, 62] [] 0 0 (by decide))
  have Z5054 := (m.poolC true [11, 59, 61] [] 0 0 (by decide))
  have Z5055 := (m.poolC true [11, 59, 62] [] 0 0 (by decide))
  have Z5057 := (m.poolC true [13, 14, 19] [] 0 0 (by decide))
  have Z5059 := (m.poolC true [13, 14, 22] [] 0 0 (by decide))
  have Z5063 := (m.poolC true [13, 14, 31] [] 0 0 (by decide))
  have Z5064 := (m.poolC true [13, 14, 35] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 37] [] 0 0 (by decide))
  have Z5066 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5067 := (m.poolC true [13, 14, 41] [] 0 0 (by decide))
  have Z5070 := (m.poolC true [13, 14, 59] [] 0 0 (by decide))
  have Z5071 := (m.poolC true [13, 14, 61] [] 0 0 (by decide))
  have Z5072 := (m.poolC true [13, 14, 62] [] 0 0 (by decide))
  have Z5075 := (m.poolC true [13, 19, 25] [] 0 0 (by decide))
  have Z5078 := (m.poolC true [13, 19, 31] [] 0 0 (by decide))
  have Z5080 := (m.poolC true [13, 19, 37] [] 0 0 (by decide))
  have Z5082 := (m.poolC true [13, 19, 41] [] 0 0 (by decide))
  have Z5085 := (m.poolC true [13, 19, 59] [] 0 0 (by decide))
  have Z5087 := (m.poolC true [13, 19, 62] [] 0 0 (by decide))
  have Z5103 := (m.poolC true [13, 22, 26] [] 0 0 (by decide))
  have Z5104 := (m.poolC true [13, 22, 28] [] 0 0 (by decide))
  have Z5105 := (m.poolC true [13, 22, 31] [] 0 0 (by decide))
  have Z5108 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5112 := (m.poolC true [13, 22, 59] [] 0 0 (by decide))
  have Z5113 := (m.poolC true [13, 22, 61] [] 0 0 (by decide))
  have Z5114 := (m.poolC true [13, 22, 62] [] 0 0 (by decide))
  have Z5116 := (m.poolC true [13, 25, 28] [] 0 0 (by decide))
  have Z5119 := (m.poolC true [13, 25, 37] [] 0 0 (by decide))
  have Z5124 := (m.poolC true [13, 25, 59] [] 0 0 (by decide))
  have Z5127 := (m.poolC true [13, 26, 28] [] 0 0 (by decide))
  have Z5128 := (m.poolC true [13, 26, 31] [] 0 0 (by decide))
  have Z5135 := (m.poolC true [13, 26, 59] [] 0 0 (by decide))
  have Z5137 := (m.poolC true [13, 26, 62] [] 0 0 (by decide))
  have Z5138 := (m.poolC true [13, 28, 31] [] 0 0 (by decide))
  have Z5140 := (m.poolC true [13, 28, 37] [] 0 0 (by decide))
  have Z5142 := (m.poolC true [13, 28, 41] [] 0 0 (by decide))
  have Z5145 := (m.poolC true [13, 28, 59] [] 0 0 (by decide))
  have Z5146 := (m.poolC true [13, 28, 61] [] 0 0 (by decide))
  have Z5147 := (m.poolC true [13, 28, 62] [] 0 0 (by decide))
  have Z5149 := (m.poolC true [13, 31, 37] [] 0 0 (by decide))
  have Z5154 := (m.poolC true [13, 31, 59] [] 0 0 (by decide))
  have Z5155 := (m.poolC true [13, 31, 61] [] 0 0 (by decide))
  have Z5156 := (m.poolC true [13, 31, 62] [] 0 0 (by decide))
  have Z5162 := (m.poolC true [13, 35, 59] [] 0 0 (by decide))
  have Z5164 := (m.poolC true [13, 35, 62] [] 0 0 (by decide))
  have Z5169 := (m.poolC true [13, 37, 59] [] 0 0 (by decide))
  have Z5170 := (m.poolC true [13, 37, 61] [] 0 0 (by decide))
  have Z5171 := (m.poolC true [13, 37, 62] [] 0 0 (by decide))
  have Z5175 := (m.poolC true [13, 38, 59] [] 0 0 (by decide))
  have Z5177 := (m.poolC true [13, 38, 62] [] 0 0 (by decide))
  have Z5180 := (m.poolC true [13, 41, 59] [] 0 0 (by decide))
  have Z5190 := (m.poolC true [13, 59, 61] [] 0 0 (by decide))
  have Z5191 := (m.poolC true [13, 59, 62] [] 0 0 (by decide))
  have Z5195 := (m.poolC true [14, 19, 25] [] 0 0 (by decide))
  have Z5197 := (m.poolC true [14, 19, 28] [] 0 0 (by decide))
  have Z5198 := (m.poolC true [14, 19, 31] [] 0 0 (by decide))
  have Z5199 := (m.poolC true [14, 19, 35] [] 0 0 (by decide))
  have Z5200 := (m.poolC true [14, 19, 37] [] 0 0 (by decide))
  have Z5201 := (m.poolC true [14, 19, 38] [] 0 0 (by decide))
  have Z5205 := (m.poolC true [14, 19, 59] [] 0 0 (by decide))
  have Z5206 := (m.poolC true [14, 19, 61] [] 0 0 (by decide))
  have Z5207 := (m.poolC true [14, 19, 62] [] 0 0 (by decide))
  have Z5222 := (m.poolC true [14, 22, 25] [] 0 0 (by decide))
  have Z5223 := (m.poolC true [14, 22, 26] [] 0 0 (by decide))
  have Z5224 := (m.poolC true [14, 22, 28] [] 0 0 (by decide))
  have Z5225 := (m.poolC true [14, 22, 31] [] 0 0 (by decide))
  have Z5232 := (m.poolC true [14, 22, 59] [] 0 0 (by decide))
  have Z5234 := (m.poolC true [14, 22, 62] [] 0 0 (by decide))
  have Z5235 := (m.poolC true [14, 25, 26] [] 0 0 (by decide))
  have Z5236 := (m.poolC true [14, 25, 28] [] 0 0 (by decide))
  have Z5237 := (m.poolC true [14, 25, 31] [] 0 0 (by decide))
  have Z5239 := (m.poolC true [14, 25, 37] [] 0 0 (by decide))
  have Z5240 := (m.poolC true [14, 25, 38] [] 0 0 (by decide))
  have Z5244 := (m.poolC true [14, 25, 59] [] 0 0 (by decide))
  have Z5245 := (m.poolC true [14, 25, 61] [] 0 0 (by decide))
  have Z5247 := (m.poolC true [14, 26, 28] [] 0 0 (by decide))
  have Z5255 := (m.poolC true [14, 26, 59] [] 0 0 (by decide))
  have Z5262 := (m.poolC true [14, 28, 41] [] 0 0 (by decide))
  have Z5265 := (m.poolC true [14, 28, 59] [] 0 0 (by decide))
  have Z5266 := (m.poolC true [14, 28, 61] [] 0 0 (by decide))
  have Z5267 := (m.poolC true [14, 28, 62] [] 0 0 (by decide))
  have Z5268 := (m.poolC true [14, 31, 35] [] 0 0 (by decide))
  have Z5270 := (m.poolC true [14, 31, 38] [] 0 0 (by decide))
  have Z5274 := (m.poolC true [14, 31, 59] [] 0 0 (by decide))
  have Z5275 := (m.poolC true [14, 31, 61] [] 0 0 (by decide))
  have Z5276 := (m.poolC true [14, 31, 62] [] 0 0 (by decide))
  have Z5282 := (m.poolC true [14, 35, 59] [] 0 0 (by decide))
  have Z5289 := (m.poolC true [14, 37, 59] [] 0 0 (by decide))
  have Z5290 := (m.poolC true [14, 37, 61] [] 0 0 (by decide))
  have Z5291 := (m.poolC true [14, 37, 62] [] 0 0 (by decide))
  have Z5295 := (m.poolC true [14, 38, 59] [] 0 0 (by decide))
  have Z5300 := (m.poolC true [14, 41, 59] [] 0 0 (by decide))
  have Z5302 := (m.poolC true [14, 41, 62] [] 0 0 (by decide))
  have Z5310 := (m.poolC true [14, 59, 61] [] 0 0 (by decide))
  have Z5311 := (m.poolC true [14, 59, 62] [] 0 0 (by decide))
  have Z5330 := (m.poolC true [19, 22, 31] [] 0 0 (by decide))
  have Z5337 := (m.poolC true [19, 22, 59] [] 0 0 (by decide))
  have Z5338 := (m.poolC true [19, 22, 61] [] 0 0 (by decide))
  have Z5342 := (m.poolC true [19, 25, 31] [] 0 0 (by decide))
  have Z5349 := (m.poolC true [19, 25, 59] [] 0 0 (by decide))
  have Z5350 := (m.poolC true [19, 25, 61] [] 0 0 (by decide))
  have Z5360 := (m.poolC true [19, 26, 59] [] 0 0 (by decide))
  have Z5361 := (m.poolC true [19, 26, 61] [] 0 0 (by decide))
  have Z5363 := (m.poolC true [19, 28, 31] [] 0 0 (by decide))
  have Z5364 := (m.poolC true [19, 28, 35] [] 0 0 (by decide))
  have Z5366 := (m.poolC true [19, 28, 38] [] 0 0 (by decide))
  have Z5370 := (m.poolC true [19, 28, 59] [] 0 0 (by decide))
  have Z5371 := (m.poolC true [19, 28, 61] [] 0 0 (by decide))
  have Z5372 := (m.poolC true [19, 28, 62] [] 0 0 (by decide))
  have Z5379 := (m.poolC true [19, 31, 59] [] 0 0 (by decide))
  have Z5381 := (m.poolC true [19, 31, 62] [] 0 0 (by decide))
  have Z5384 := (m.poolC true [19, 35, 41] [] 0 0 (by decide))
  have Z5387 := (m.poolC true [19, 35, 59] [] 0 0 (by decide))
  have Z5388 := (m.poolC true [19, 35, 61] [] 0 0 (by decide))
  have Z5389 := (m.poolC true [19, 35, 62] [] 0 0 (by decide))
  have Z5394 := (m.poolC true [19, 37, 59] [] 0 0 (by decide))
  have Z5395 := (m.poolC true [19, 37, 61] [] 0 0 (by decide))
  have Z5397 := (m.poolC true [19, 38, 41] [] 0 0 (by decide))
  have Z5400 := (m.poolC true [19, 38, 59] [] 0 0 (by decide))
  have Z5402 := (m.poolC true [19, 38, 62] [] 0 0 (by decide))
  have Z5405 := (m.poolC true [19, 41, 59] [] 0 0 (by decide))
  have Z5407 := (m.poolC true [19, 41, 62] [] 0 0 (by decide))
  have Z5415 := (m.poolC true [19, 59, 61] [] 0 0 (by decide))
  have Z5416 := (m.poolC true [19, 59, 62] [] 0 0 (by decide))
  have Z5417 := (m.poolC true [19, 61, 62] [] 0 0 (by decide))
  have Z5518 := (m.poolC true [22, 25, 59] [] 0 0 (by decide))
  have Z5521 := (m.poolC true [22, 26, 28] [] 0 0 (by decide))
  have Z5522 := (m.poolC true [22, 26, 31] [] 0 0 (by decide))
  have Z5525 := (m.poolC true [22, 26, 38] [] 0 0 (by decide))
  have Z5526 := (m.poolC true [22, 26, 41] [] 0 0 (by decide))
  have Z5529 := (m.poolC true [22, 26, 59] [] 0 0 (by decide))
  have Z5530 := (m.poolC true [22, 26, 61] [] 0 0 (by decide))
  have Z5532 := (m.poolC true [22, 28, 31] [] 0 0 (by decide))
  have Z5533 := (m.poolC true [22, 28, 35] [] 0 0 (by decide))
  have Z5534 := (m.poolC true [22, 28, 37] [] 0 0 (by decide))
  have Z5535 := (m.poolC true [22, 28, 38] [] 0 0 (by decide))
  have Z5536 := (m.poolC true [22, 28, 41] [] 0 0 (by decide))
  have Z5539 := (m.poolC true [22, 28, 59] [] 0 0 (by decide))
  have Z5540 := (m.poolC true [22, 28, 61] [] 0 0 (by decide))
  have Z5541 := (m.poolC true [22, 28, 62] [] 0 0 (by decide))
  have Z5544 := (m.poolC true [22, 31, 38] [] 0 0 (by decide))
  have Z5548 := (m.poolC true [22, 31, 59] [] 0 0 (by decide))
  have Z5553 := (m.poolC true [22, 35, 41] [] 0 0 (by decide))
  have Z5556 := (m.poolC true [22, 35, 59] [] 0 0 (by decide))
  have Z5557 := (m.poolC true [22, 35, 61] [] 0 0 (by decide))
  have Z5558 := (m.poolC true [22, 35, 62] [] 0 0 (by decide))
  have Z5559 := (m.poolC true [22, 37, 38] [] 0 0 (by decide))
  have Z5563 := (m.poolC true [22, 37, 59] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 37, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 37, 62] [] 0 0 (by decide))
  have Z5566 := (m.poolC true [22, 38, 41] [] 0 0 (by decide))
  have Z5569 := (m.poolC true [22, 38, 59] [] 0 0 (by decide))
  have Z5570 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5571 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5574 := (m.poolC true [22, 41, 59] [] 0 0 (by decide))
  have Z5575 := (m.poolC true [22, 41, 61] [] 0 0 (by decide))
  have Z5576 := (m.poolC true [22, 41, 62] [] 0 0 (by decide))
  have Z5584 := (m.poolC true [22, 59, 61] [] 0 0 (by decide))
  have Z5585 := (m.poolC true [22, 59, 62] [] 0 0 (by decide))
  have Z5586 := (m.poolC true [22, 61, 62] [] 0 0 (by decide))
  have Z5587 := (m.poolC true [25, 26, 28] [] 0 0 (by decide))
  have Z5591 := (m.poolC true [25, 26, 38] [] 0 0 (by decide))
  have Z5595 := (m.poolC true [25, 26, 59] [] 0 0 (by decide))
  have Z5596 := (m.poolC true [25, 26, 61] [] 0 0 (by decide))
  have Z5601 := (m.poolC true [25, 28, 38] [] 0 0 (by decide))
  have Z5605 := (m.poolC true [25, 28, 59] [] 0 0 (by decide))
  have Z5606 := (m.poolC true [25, 28, 61] [] 0 0 (by decide))
  have Z5608 := (m.poolC true [25, 31, 35] [] 0 0 (by decide))
  have Z5609 := (m.poolC true [25, 31, 37] [] 0 0 (by decide))
  have Z5610 := (m.poolC true [25, 31, 38] [] 0 0 (by decide))
  have Z5611 := (m.poolC true [25, 31, 41] [] 0 0 (by decide))
  have Z5614 := (m.poolC true [25, 31, 59] [] 0 0 (by decide))
  have Z5617 := (m.poolC true [25, 35, 37] [] 0 0 (by decide))
  have Z5622 := (m.poolC true [25, 35, 59] [] 0 0 (by decide))
  have Z5623 := (m.poolC true [25, 35, 61] [] 0 0 (by decide))
  have Z5629 := (m.poolC true [25, 37, 59] [] 0 0 (by decide))
  have Z5630 := (m.poolC true [25, 37, 61] [] 0 0 (by decide))
  have Z5635 := (m.poolC true [25, 38, 59] [] 0 0 (by decide))
  have Z5636 := (m.poolC true [25, 38, 61] [] 0 0 (by decide))
  have Z5640 := (m.poolC true [25, 41, 59] [] 0 0 (by decide))
  have Z5650 := (m.poolC true [25, 59, 61] [] 0 0 (by decide))
  have Z5651 := (m.poolC true [25, 59, 62] [] 0 0 (by decide))
  have Z5657 := (m.poolC true [26, 28, 41] [] 0 0 (by decide))
  have Z5660 := (m.poolC true [26, 28, 59] [] 0 0 (by decide))
  have Z5669 := (m.poolC true [26, 31, 59] [] 0 0 (by decide))
  have Z5677 := (m.poolC true [26, 35, 59] [] 0 0 (by decide))
  have Z5684 := (m.poolC true [26, 37, 59] [] 0 0 (by decide))
  have Z5685 := (m.poolC true [26, 37, 61] [] 0 0 (by decide))
  have Z5686 := (m.poolC true [26, 37, 62] [] 0 0 (by decide))
  have Z5687 := (m.poolC true [26, 38, 41] [] 0 0 (by decide))
  have Z5690 := (m.poolC true [26, 38, 59] [] 0 0 (by decide))
  have Z5695 := (m.poolC true [26, 41, 59] [] 0 0 (by decide))
  have Z5705 := (m.poolC true [26, 59, 61] [] 0 0 (by decide))
  have Z5706 := (m.poolC true [26, 59, 62] [] 0 0 (by decide))
  have Z5714 := (m.poolC true [28, 31, 59] [] 0 0 (by decide))
  have Z5715 := (m.poolC true [28, 31, 61] [] 0 0 (by decide))
  have Z5716 := (m.poolC true [28, 31, 62] [] 0 0 (by decide))
  have Z5719 := (m.poolC true [28, 35, 41] [] 0 0 (by decide))
  have Z5722 := (m.poolC true [28, 35, 59] [] 0 0 (by decide))
  have Z5724 := (m.poolC true [28, 35, 62] [] 0 0 (by decide))
  have Z5729 := (m.poolC true [28, 37, 59] [] 0 0 (by decide))
  have Z5730 := (m.poolC true [28, 37, 61] [] 0 0 (by decide))
  have Z5731 := (m.poolC true [28, 37, 62] [] 0 0 (by decide))
  have Z5732 := (m.poolC true [28, 38, 41] [] 0 0 (by decide))
  have Z5735 := (m.poolC true [28, 38, 59] [] 0 0 (by decide))
  have Z5740 := (m.poolC true [28, 41, 59] [] 0 0 (by decide))
  have Z5741 := (m.poolC true [28, 41, 61] [] 0 0 (by decide))
  have Z5742 := (m.poolC true [28, 41, 62] [] 0 0 (by decide))
  have Z5750 := (m.poolC true [28, 59, 61] [] 0 0 (by decide))
  have Z5751 := (m.poolC true [28, 59, 62] [] 0 0 (by decide))
  have Z5758 := (m.poolC true [31, 35, 59] [] 0 0 (by decide))
  have Z5765 := (m.poolC true [31, 37, 59] [] 0 0 (by decide))
  have Z5766 := (m.poolC true [31, 37, 61] [] 0 0 (by decide))
  have Z5771 := (m.poolC true [31, 38, 59] [] 0 0 (by decide))
  have Z5776 := (m.poolC true [31, 41, 59] [] 0 0 (by decide))
  have Z5786 := (m.poolC true [31, 59, 61] [] 0 0 (by decide))
  have Z5787 := (m.poolC true [31, 59, 62] [] 0 0 (by decide))
  have Z5793 := (m.poolC true [35, 37, 59] [] 0 0 (by decide))
  have Z5796 := (m.poolC true [35, 38, 41] [] 0 0 (by decide))
  have Z5799 := (m.poolC true [35, 38, 59] [] 0 0 (by decide))
  have Z5801 := (m.poolC true [35, 38, 62] [] 0 0 (by decide))
  have Z5804 := (m.poolC true [35, 41, 59] [] 0 0 (by decide))
  have Z5806 := (m.poolC true [35, 41, 62] [] 0 0 (by decide))
  have Z5814 := (m.poolC true [35, 59, 61] [] 0 0 (by decide))
  have Z5815 := (m.poolC true [35, 59, 62] [] 0 0 (by decide))
  have Z5820 := (m.poolC true [37, 38, 59] [] 0 0 (by decide))
  have Z5825 := (m.poolC true [37, 41, 59] [] 0 0 (by decide))
  have Z5835 := (m.poolC true [37, 59, 61] [] 0 0 (by decide))
  have Z5836 := (m.poolC true [37, 59, 62] [] 0 0 (by decide))
  have Z5840 := (m.poolC true [38, 41, 59] [] 0 0 (by decide))
  have Z5842 := (m.poolC true [38, 41, 62] [] 0 0 (by decide))
  have Z5850 := (m.poolC true [38, 59, 61] [] 0 0 (by decide))
  have Z5851 := (m.poolC true [38, 59, 62] [] 0 0 (by decide))
  have Z5852 := (m.poolC true [38, 61, 62] [] 0 0 (by decide))
  have Z5860 := (m.poolC true [41, 59, 61] [] 0 0 (by decide))
  have Z5861 := (m.poolC true [41, 59, 62] [] 0 0 (by decide))
  have Z5862 := (m.poolC true [41, 61, 62] [] 0 0 (by decide))
  have Z5872 := (m.poolC true [59, 61, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 20] [40] 1 0 (by decide))
  have Z5994 := (m.poolC false [3, 29] [40] 1 0 (by decide))
  have Z6006 := (m.poolC false [3, 39] [40] 1 0 (by decide))
  have Z6030 := (m.poolC false [5, 6] [40] 1 0 (by decide))
  have Z6042 := (m.poolC false [5, 17] [40] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 20] [40] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 23] [40] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 29] [40] 1 0 (by decide))
  have Z6089 := (m.poolC false [5, 54] [40] 0 0 (by decide))
  have Z6102 := (m.poolC false [6, 9] [40] 1 0 (by decide))
  have Z6134 := (m.poolC false [6, 29] [40] 1 0 (by decide))
  have Z6182 := (m.poolC false [9, 20] [40] 1 0 (by decide))
  have Z6198 := (m.poolC false [9, 29] [40] 1 0 (by decide))
  have Z6206 := (m.poolC false [9, 33] [40] 1 0 (by decide))
  have Z6218 := (m.poolC false [9, 53] [40] 1 0 (by decide))
  have Z6222 := (m.poolC false [9, 54] [40] 1 0 (by decide))
  have Z6298 := (m.poolC false [17, 20] [40] 1 0 (by decide))
  have Z6302 := (m.poolC false [17, 23] [40] 1 0 (by decide))
  have Z6314 := (m.poolC false [17, 29] [40] 1 0 (by decide))
  have Z6334 := (m.poolC false [17, 53] [40] 1 0 (by decide))
  have Z6346 := (m.poolC false [17, 63] [40] 1 0 (by decide))
  have Z6366 := (m.poolC false [18, 29] [40] 1 0 (by decide))
  have Z6402 := (m.poolC false [20, 23] [40] 1 0 (by decide))
  have Z6406 := (m.poolC false [20, 24] [40] 1 0 (by decide))
  have Z6414 := (m.poolC false [20, 29] [40] 1 0 (by decide))
  have Z6422 := (m.poolC false [20, 33] [40] 1 0 (by decide))
  have Z6430 := (m.poolC false [20, 51] [40] 1 0 (by decide))
  have Z6434 := (m.poolC false [20, 53] [40] 1 0 (by decide))
  have Z6442 := (m.poolC false [20, 57] [40] 1 0 (by decide))
  have Z6458 := (m.poolC false [23, 29] [40] 1 0 (by decide))
  have Z6478 := (m.poolC false [23, 53] [40] 1 0 (by decide))
  have Z6497 := (m.poolC false [24, 29] [40] 0 0 (by decide))
  have Z6498 := (m.poolC false [24, 29] [40] 1 0 (by decide))
  have Z6499 := (m.poolC false [24, 29] [46] 0 0 (by decide))
  have Z6569 := (m.poolC false [29, 30] [40] 0 0 (by decide))
  have Z6570 := (m.poolC false [29, 30] [40] 1 0 (by decide))
  have Z6574 := (m.poolC false [29, 33] [40] 1 0 (by decide))
  have Z6582 := (m.poolC false [29, 51] [40] 1 0 (by decide))
  have Z6586 := (m.poolC false [29, 53] [40] 1 0 (by decide))
  have Z6590 := (m.poolC false [29, 54] [40] 1 0 (by decide))
  have Z6593 := (m.poolC false [29, 57] [40] 0 0 (by decide))
  have Z6594 := (m.poolC false [29, 57] [40] 1 0 (by decide))
  have Z6595 := (m.poolC false [29, 57] [46] 0 0 (by decide))
  have Z6597 := (m.poolC false [29, 63] [40] 0 0 (by decide))
  have Z6598 := (m.poolC false [29, 63] [40] 1 0 (by decide))
  have Z6638 := (m.poolC false [33, 53] [40] 1 0 (by decide))
  have Z6642 := (m.poolC false [33, 54] [40] 1 0 (by decide))
  have Z6694 := (m.poolC false [53, 57] [40] 1 0 (by decide))
  have Z6705 := (m.poolC false [54, 63] [40] 0 0 (by decide))
  have Z6714 := (m.poolC false [3, 5, 9] [] 0 0 (by decide))
  have Z6717 := (m.poolC false [3, 5, 18] [] 0 0 (by decide))
  have Z6719 := (m.poolC false [3, 5, 23] [] 0 0 (by decide))
  have Z6722 := (m.poolC false [3, 5, 29] [] 0 0 (by decide))
  have Z6724 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6725 := (m.poolC false [3, 5, 39] [] 0 0 (by decide))
  have Z6726 := (m.poolC false [3, 5, 51] [] 0 0 (by decide))
  have Z6729 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6730 := (m.poolC false [3, 5, 63] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 29] [] 0 0 (by decide))
  have Z6742 := (m.poolC false [3, 6, 39] [] 0 0 (by decide))
  have Z6744 := (m.poolC false [3, 6, 53] [] 0 0 (by decide))
  have Z6751 := (m.poolC false [3, 9, 20] [] 0 0 (by decide))
  have Z6755 := (m.poolC false [3, 9, 29] [] 0 0 (by decide))
  have Z6758 := (m.poolC false [3, 9, 39] [] 0 0 (by decide))
  have Z6779 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6780 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6781 := (m.poolC false [3, 17, 23] [] 0 0 (by decide))
  have Z6784 := (m.poolC false [3, 17, 29] [] 0 0 (by decide))
  have Z6787 := (m.poolC false [3, 17, 39] [] 0 0 (by decide))
  have Z6788 := (m.poolC false [3, 17, 51] [] 0 0 (by decide))
  have Z6789 := (m.poolC false [3, 17, 53] [] 0 0 (by decide))
  have Z6790 := (m.poolC false [3, 17, 54] [] 0 0 (by decide))
  have Z6792 := (m.poolC false [3, 17, 63] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 18, 23] [] 0 0 (by decide))
  have Z6797 := (m.poolC false [3, 18, 29] [] 0 0 (by decide))
  have Z6800 := (m.poolC false [3, 18, 39] [] 0 0 (by decide))
  have Z6801 := (m.poolC false [3, 18, 51] [] 0 0 (by decide))
  have Z6802 := (m.poolC false [3, 18, 53] [] 0 0 (by decide))
  have Z6803 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6806 := (m.poolC false [3, 20, 23] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 20, 29] [] 0 0 (by decide))
  have Z6812 := (m.poolC false [3, 20, 39] [] 0 0 (by decide))
  have Z6813 := (m.poolC false [3, 20, 51] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 20, 53] [] 0 0 (by decide))
  have Z6816 := (m.poolC false [3, 20, 57] [] 0 0 (by decide))
  have Z6817 := (m.poolC false [3, 20, 63] [] 0 0 (by decide))
  have Z6820 := (m.poolC false [3, 23, 29] [] 0 0 (by decide))
  have Z6821 := (m.poolC false [3, 23, 30] [] 0 0 (by decide))
  have Z6823 := (m.poolC false [3, 23, 39] [] 0 0 (by decide))
  have Z6824 := (m.poolC false [3, 23, 51] [] 0 0 (by decide))
  have Z6825 := (m.poolC false [3, 23, 53] [] 0 0 (by decide))
  have Z6827 := (m.poolC false [3, 23, 57] [] 0 0 (by decide))
  have Z6833 := (m.poolC false [3, 24, 39] [] 0 0 (by decide))
  have Z6850 := (m.poolC false [3, 29, 39] [] 0 0 (by decide))
  have Z6851 := (m.poolC false [3, 29, 51] [] 0 0 (by decide))
  have Z6852 := (m.poolC false [3, 29, 53] [] 0 0 (by decide))
  have Z6854 := (m.poolC false [3, 29, 57] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 29, 63] [] 0 0 (by decide))
  have Z6857 := (m.poolC false [3, 30, 39] [] 0 0 (by decide))
  have Z6859 := (m.poolC false [3, 30, 53] [] 0 0 (by decide))
  have Z6863 := (m.poolC false [3, 33, 39] [] 0 0 (by decide))
  have Z6869 := (m.poolC false [3, 39, 51] [] 0 0 (by decide))
  have Z6870 := (m.poolC false [3, 39, 53] [] 0 0 (by decide))
  have Z6871 := (m.poolC false [3, 39, 54] [] 0 0 (by decide))
  have Z6872 := (m.poolC false [3, 39, 57] [] 0 0 (by decide))
  have Z6874 := (m.poolC false [3, 51, 53] [] 0 0 (by decide))
  have Z6875 := (m.poolC false [3, 51, 54] [] 0 0 (by decide))
  have Z6878 := (m.poolC false [3, 53, 54] [] 0 0 (by decide))
  have Z6879 := (m.poolC false [3, 53, 57] [] 0 0 (by decide))
  have Z6880 := (m.poolC false [3, 53, 63] [] 0 0 (by decide))
  have Z6883 := (m.poolC false [3, 57, 63] [] 0 0 (by decide))
  have Z6886 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6888 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 23] [] 0 0 (by decide))
  have Z6892 := (m.poolC false [5, 6, 29] [] 0 0 (by decide))
  have Z6896 := (m.poolC false [5, 6, 51] [] 0 0 (by decide))
  have Z6897 := (m.poolC false [5, 6, 53] [] 0 0 (by decide))
  have Z6902 := (m.poolC false [5, 9, 17] [] 0 0 (by decide))
  have Z6903 := (m.poolC false [5, 9, 18] [] 0 0 (by decide))
  have Z6904 := (m.poolC false [5, 9, 20] [] 0 0 (by decide))
  have Z6905 := (m.poolC false [5, 9, 23] [] 0 0 (by decide))
  have Z6906 := (m.poolC false [5, 9, 24] [] 0 0 (by decide))
  have Z6908 := (m.poolC false [5, 9, 29] [] 0 0 (by decide))
  have Z6909 := (m.poolC false [5, 9, 30] [] 0 0 (by decide))
  have Z6910 := (m.poolC false [5, 9, 33] [] 0 0 (by decide))
  have Z6912 := (m.poolC false [5, 9, 51] [] 0 0 (by decide))
  have Z6913 := (m.poolC false [5, 9, 53] [] 0 0 (by decide))
  have Z6915 := (m.poolC false [5, 9, 57] [] 0 0 (by decide))
  have Z6916 := (m.poolC false [5, 9, 63] [] 0 0 (by decide))
  have Z6933 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6934 := (m.poolC false [5, 17, 23] [] 0 0 (by decide))
  have Z6935 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6937 := (m.poolC false [5, 17, 29] [] 0 0 (by decide))
  have Z6938 := (m.poolC false [5, 17, 30] [] 0 0 (by decide))
  have Z6940 := (m.poolC false [5, 17, 39] [] 0 0 (by decide))
  have Z6941 := (m.poolC false [5, 17, 51] [] 0 0 (by decide))
  have Z6942 := (m.poolC false [5, 17, 53] [] 0 0 (by decide))
  have Z6943 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6944 := (m.poolC false [5, 17, 57] [] 0 0 (by decide))
  have Z6945 := (m.poolC false [5, 17, 63] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 18, 23] [] 0 0 (by decide))
  have Z6950 := (m.poolC false [5, 18, 29] [] 0 0 (by decide))
  have Z6954 := (m.poolC false [5, 18, 51] [] 0 0 (by decide))
  have Z6958 := (m.poolC false [5, 18, 63] [] 0 0 (by decide))
  have Z6959 := (m.poolC false [5, 20, 23] [] 0 0 (by decide))
  have Z6960 := (m.poolC false [5, 20, 24] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 20, 29] [] 0 0 (by decide))
  have Z6963 := (m.poolC false [5, 20, 30] [] 0 0 (by decide))
  have Z6964 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6965 := (m.poolC false [5, 20, 39] [] 0 0 (by decide))
  have Z6966 := (m.poolC false [5, 20, 51] [] 0 0 (by decide))
  have Z6967 := (m.poolC false [5, 20, 53] [] 0 0 (by decide))
  have Z6968 := (m.poolC false [5, 20, 54] [] 0 0 (by decide))
  have Z6969 := (m.poolC false [5, 20, 57] [] 0 0 (by decide))
  have Z6970 := (m.poolC false [5, 20, 63] [] 0 0 (by decide))
  have Z6973 := (m.poolC false [5, 23, 29] [] 0 0 (by decide))
  have Z6975 := (m.poolC false [5, 23, 33] [] 0 0 (by decide))
  have Z6976 := (m.poolC false [5, 23, 39] [] 0 0 (by decide))
  have Z6977 := (m.poolC false [5, 23, 51] [] 0 0 (by decide))
  have Z6978 := (m.poolC false [5, 23, 53] [] 0 0 (by decide))
  have Z6979 := (m.poolC false [5, 23, 54] [] 0 0 (by decide))
  have Z6980 := (m.poolC false [5, 23, 57] [] 0 0 (by decide))
  have Z6981 := (m.poolC false [5, 23, 63] [] 0 0 (by decide))
  have Z6983 := (m.poolC false [5, 24, 29] [] 0 0 (by decide))
  have Z7001 := (m.poolC false [5, 29, 30] [] 0 0 (by decide))
  have Z7002 := (m.poolC false [5, 29, 33] [] 0 0 (by decide))
  have Z7003 := (m.poolC false [5, 29, 39] [] 0 0 (by decide))
  have Z7004 := (m.poolC false [5, 29, 51] [] 0 0 (by decide))
  have Z7005 := (m.poolC false [5, 29, 53] [] 0 0 (by decide))
  have Z7006 := (m.poolC false [5, 29, 54] [] 0 0 (by decide))
  have Z7007 := (m.poolC false [5, 29, 57] [] 0 0 (by decide))
  have Z7008 := (m.poolC false [5, 29, 63] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 30, 33] [] 0 0 (by decide))
  have Z7011 := (m.poolC false [5, 30, 51] [] 0 0 (by decide))
  have Z7012 := (m.poolC false [5, 30, 53] [] 0 0 (by decide))
  have Z7014 := (m.poolC false [5, 30, 57] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 33, 53] [] 0 0 (by decide))
  have Z7019 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z7021 := (m.poolC false [5, 33, 63] [] 0 0 (by decide))
  have Z7022 := (m.poolC false [5, 39, 51] [] 0 0 (by decide))
  have Z7023 := (m.poolC false [5, 39, 53] [] 0 0 (by decide))
  have Z7024 := (m.poolC false [5, 39, 54] [] 0 0 (by decide))
  have Z7027 := (m.poolC false [5, 51, 53] [] 0 0 (by decide))
  have Z7028 := (m.poolC false [5, 51, 54] [] 0 0 (by decide))
  have Z7030 := (m.poolC false [5, 51, 63] [] 0 0 (by decide))
  have Z7031 := (m.poolC false [5, 53, 54] [] 0 0 (by decide))
  have Z7032 := (m.poolC false [5, 53, 57] [] 0 0 (by decide))
  have Z7033 := (m.poolC false [5, 53, 63] [] 0 0 (by decide))
  have Z7036 := (m.poolC false [5, 57, 63] [] 0 0 (by decide))
  have Z7041 := (m.poolC false [6, 9, 23] [] 0 0 (by decide))
  have Z7051 := (m.poolC false [6, 9, 57] [] 0 0 (by decide))
  have Z7069 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7070 := (m.poolC false [6, 17, 23] [] 0 0 (by decide))
  have Z7073 := (m.poolC false [6, 17, 29] [] 0 0 (by decide))
  have Z7076 := (m.poolC false [6, 17, 39] [] 0 0 (by decide))
  have Z7078 := (m.poolC false [6, 17, 53] [] 0 0 (by decide))
  have Z7079 := (m.poolC false [6, 17, 54] [] 0 0 (by decide))
  have Z7091 := (m.poolC false [6, 18, 53] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 20, 23] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 20, 29] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 20, 53] [] 0 0 (by decide))
  have Z7104 := (m.poolC false [6, 20, 54] [] 0 0 (by decide))
  have Z7109 := (m.poolC false [6, 23, 29] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 29] [] 0 0 (by decide))
  have Z7139 := (m.poolC false [6, 29, 39] [] 0 0 (by decide))
  have Z7141 := (m.poolC false [6, 29, 53] [] 0 0 (by decide))
  have Z7146 := (m.poolC false [6, 30, 39] [] 0 0 (by decide))
  have Z7159 := (m.poolC false [6, 39, 53] [] 0 0 (by decide))
  have Z7160 := (m.poolC false [6, 39, 54] [] 0 0 (by decide))
  have Z7167 := (m.poolC false [6, 53, 54] [] 0 0 (by decide))
  have Z7189 := (m.poolC false [9, 17, 20] [] 0 0 (by decide))
  have Z7190 := (m.poolC false [9, 17, 23] [] 0 0 (by decide))
  have Z7191 := (m.poolC false [9, 17, 24] [] 0 0 (by decide))
  have Z7193 := (m.poolC false [9, 17, 29] [] 0 0 (by decide))
  have Z7200 := (m.poolC false [9, 17, 57] [] 0 0 (by decide))
  have Z7201 := (m.poolC false [9, 17, 63] [] 0 0 (by decide))
  have Z7203 := (m.poolC false [9, 18, 23] [] 0 0 (by decide))
  have Z7206 := (m.poolC false [9, 18, 29] [] 0 0 (by decide))
  have Z7215 := (m.poolC false [9, 20, 23] [] 0 0 (by decide))
  have Z7216 := (m.poolC false [9, 20, 24] [] 0 0 (by decide))
  have Z7218 := (m.poolC false [9, 20, 29] [] 0 0 (by decide))
  have Z7219 := (m.poolC false [9, 20, 30] [] 0 0 (by decide))
  have Z7225 := (m.poolC false [9, 20, 57] [] 0 0 (by decide))
  have Z7226 := (m.poolC false [9, 20, 63] [] 0 0 (by decide))
  have Z7229 := (m.poolC false [9, 23, 29] [] 0 0 (by decide))
  have Z7232 := (m.poolC false [9, 23, 39] [] 0 0 (by decide))
  have Z7233 := (m.poolC false [9, 23, 51] [] 0 0 (by decide))
  have Z7234 := (m.poolC false [9, 23, 53] [] 0 0 (by decide))
  have Z7236 := (m.poolC false [9, 23, 57] [] 0 0 (by decide))
  have Z7239 := (m.poolC false [9, 24, 29] [] 0 0 (by decide))
  have Z7246 := (m.poolC false [9, 24, 57] [] 0 0 (by decide))
  have Z7247 := (m.poolC false [9, 24, 63] [] 0 0 (by decide))
  have Z7257 := (m.poolC false [9, 29, 30] [] 0 0 (by decide))
  have Z7260 := (m.poolC false [9, 29, 51] [] 0 0 (by decide))
  have Z7261 := (m.poolC false [9, 29, 53] [] 0 0 (by decide))
  have Z7262 := (m.poolC false [9, 29, 54] [] 0 0 (by decide))
  have Z7263 := (m.poolC false [9, 29, 57] [] 0 0 (by decide))
  have Z7264 := (m.poolC false [9, 29, 63] [] 0 0 (by decide))
  have Z7270 := (m.poolC false [9, 30, 57] [] 0 0 (by decide))
  have Z7280 := (m.poolC false [9, 39, 54] [] 0 0 (by decide))
  have Z7285 := (m.poolC false [9, 51, 57] [] 0 0 (by decide))
  have Z7287 := (m.poolC false [9, 53, 54] [] 0 0 (by decide))
  have Z7288 := (m.poolC false [9, 53, 57] [] 0 0 (by decide))
  have Z7289 := (m.poolC false [9, 53, 63] [] 0 0 (by decide))
  have Z7292 := (m.poolC false [9, 57, 63] [] 0 0 (by decide))
  have Z7398 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7399 := (m.poolC false [17, 18, 23] [] 0 0 (by decide))
  have Z7402 := (m.poolC false [17, 18, 29] [] 0 0 (by decide))
  have Z7405 := (m.poolC false [17, 18, 39] [] 0 0 (by decide))
  have Z7406 := (m.poolC false [17, 18, 51] [] 0 0 (by decide))
  have Z7408 := (m.poolC false [17, 18, 54] [] 0 0 (by decide))
  have Z7410 := (m.poolC false [17, 18, 63] [] 0 0 (by decide))
  have Z7411 := (m.poolC false [17, 20, 23] [] 0 0 (by decide))
  have Z7412 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7414 := (m.poolC false [17, 20, 29] [] 0 0 (by decide))
  have Z7415 := (m.poolC false [17, 20, 30] [] 0 0 (by decide))
  have Z7417 := (m.poolC false [17, 20, 39] [] 0 0 (by decide))
  have Z7418 := (m.poolC false [17, 20, 51] [] 0 0 (by decide))
  have Z7419 := (m.poolC false [17, 20, 53] [] 0 0 (by decide))
  have Z7420 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7422 := (m.poolC false [17, 20, 63] [] 0 0 (by decide))
  have Z7423 := (m.poolC false [17, 23, 24] [] 0 0 (by decide))
  have Z7425 := (m.poolC false [17, 23, 29] [] 0 0 (by decide))
  have Z7426 := (m.poolC false [17, 23, 30] [] 0 0 (by decide))
  have Z7427 := (m.poolC false [17, 23, 33] [] 0 0 (by decide))
  have Z7428 := (m.poolC false [17, 23, 39] [] 0 0 (by decide))
  have Z7429 := (m.poolC false [17, 23, 51] [] 0 0 (by decide))
  have Z7430 := (m.poolC false [17, 23, 53] [] 0 0 (by decide))
  have Z7431 := (m.poolC false [17, 23, 54] [] 0 0 (by decide))
  have Z7432 := (m.poolC false [17, 23, 57] [] 0 0 (by decide))
  have Z7433 := (m.poolC false [17, 23, 63] [] 0 0 (by decide))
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
  have Z7462 := (m.poolC false [17, 30, 39] [] 0 0 (by decide))
  have Z7464 := (m.poolC false [17, 30, 53] [] 0 0 (by decide))
  have Z7474 := (m.poolC false [17, 39, 51] [] 0 0 (by decide))
  have Z7475 := (m.poolC false [17, 39, 53] [] 0 0 (by decide))
  have Z7476 := (m.poolC false [17, 39, 54] [] 0 0 (by decide))
  have Z7478 := (m.poolC false [17, 39, 63] [] 0 0 (by decide))
  have Z7479 := (m.poolC false [17, 51, 53] [] 0 0 (by decide))
  have Z7480 := (m.poolC false [17, 51, 54] [] 0 0 (by decide))
  have Z7482 := (m.poolC false [17, 51, 63] [] 0 0 (by decide))
  have Z7483 := (m.poolC false [17, 53, 54] [] 0 0 (by decide))
  have Z7485 := (m.poolC false [17, 53, 63] [] 0 0 (by decide))
  have Z7487 := (m.poolC false [17, 54, 63] [] 0 0 (by decide))
  have Z7488 := (m.poolC false [17, 57, 63] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [18, 20, 23] [] 0 0 (by decide))
  have Z7490 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7492 := (m.poolC false [18, 20, 29] [] 0 0 (by decide))
  have Z7493 := (m.poolC false [18, 20, 30] [] 0 0 (by decide))
  have Z7503 := (m.poolC false [18, 23, 29] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [18, 23, 30] [] 0 0 (by decide))
  have Z7507 := (m.poolC false [18, 23, 51] [] 0 0 (by decide))
  have Z7532 := (m.poolC false [18, 29, 33] [] 0 0 (by decide))
  have Z7533 := (m.poolC false [18, 29, 39] [] 0 0 (by decide))
  have Z7534 := (m.poolC false [18, 29, 51] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [18, 29, 53] [] 0 0 (by decide))
  have Z7536 := (m.poolC false [18, 29, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [18, 29, 57] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [18, 29, 63] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [18, 30, 53] [] 0 0 (by decide))
  have Z7543 := (m.poolC false [18, 30, 54] [] 0 0 (by decide))
  have Z7553 := (m.poolC false [18, 39, 53] [] 0 0 (by decide))
  have Z7557 := (m.poolC false [18, 51, 53] [] 0 0 (by decide))
  have Z7558 := (m.poolC false [18, 51, 54] [] 0 0 (by decide))
  have Z7561 := (m.poolC false [18, 53, 54] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [20, 23, 29] [] 0 0 (by decide))
  have Z7570 := (m.poolC false [20, 23, 30] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [20, 23, 33] [] 0 0 (by decide))
  have Z7572 := (m.poolC false [20, 23, 39] [] 0 0 (by decide))
  have Z7573 := (m.poolC false [20, 23, 51] [] 0 0 (by decide))
  have Z7574 := (m.poolC false [20, 23, 53] [] 0 0 (by decide))
  have Z7576 := (m.poolC false [20, 23, 57] [] 0 0 (by decide))
  have Z7577 := (m.poolC false [20, 23, 63] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [20, 24, 29] [] 0 0 (by decide))
  have Z7581 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7583 := (m.poolC false [20, 24, 51] [] 0 0 (by decide))
  have Z7584 := (m.poolC false [20, 24, 53] [] 0 0 (by decide))
  have Z7586 := (m.poolC false [20, 24, 57] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [20, 29, 30] [] 0 0 (by decide))
  have Z7598 := (m.poolC false [20, 29, 33] [] 0 0 (by decide))
  have Z7599 := (m.poolC false [20, 29, 39] [] 0 0 (by decide))
  have Z7600 := (m.poolC false [20, 29, 51] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [20, 29, 53] [] 0 0 (by decide))
  have Z7602 := (m.poolC false [20, 29, 54] [] 0 0 (by decide))
  have Z7603 := (m.poolC false [20, 29, 57] [] 0 0 (by decide))
  have Z7604 := (m.poolC false [20, 29, 63] [] 0 0 (by decide))
  have Z7605 := (m.poolC false [20, 30, 33] [] 0 0 (by decide))
  have Z7607 := (m.poolC false [20, 30, 51] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [20, 30, 53] [] 0 0 (by decide))
  have Z7610 := (m.poolC false [20, 30, 57] [] 0 0 (by decide))
  have Z7617 := (m.poolC false [20, 33, 63] [] 0 0 (by decide))
  have Z7619 := (m.poolC false [20, 39, 53] [] 0 0 (by decide))
  have Z7623 := (m.poolC false [20, 51, 53] [] 0 0 (by decide))
  have Z7624 := (m.poolC false [20, 51, 54] [] 0 0 (by decide))
  have Z7625 := (m.poolC false [20, 51, 57] [] 0 0 (by decide))
  have Z7626 := (m.poolC false [20, 51, 63] [] 0 0 (by decide))
  have Z7627 := (m.poolC false [20, 53, 54] [] 0 0 (by decide))
  have Z7629 := (m.poolC false [20, 53, 63] [] 0 0 (by decide))
  have Z7632 := (m.poolC false [20, 57, 63] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [23, 24, 29] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [23, 29, 30] [] 0 0 (by decide))
  have Z7653 := (m.poolC false [23, 29, 33] [] 0 0 (by decide))
  have Z7654 := (m.poolC false [23, 29, 39] [] 0 0 (by decide))
  have Z7655 := (m.poolC false [23, 29, 51] [] 0 0 (by decide))
  have Z7656 := (m.poolC false [23, 29, 53] [] 0 0 (by decide))
  have Z7657 := (m.poolC false [23, 29, 54] [] 0 0 (by decide))
  have Z7658 := (m.poolC false [23, 29, 57] [] 0 0 (by decide))
  have Z7659 := (m.poolC false [23, 29, 63] [] 0 0 (by decide))
  have Z7661 := (m.poolC false [23, 30, 39] [] 0 0 (by decide))
  have Z7662 := (m.poolC false [23, 30, 51] [] 0 0 (by decide))
  have Z7664 := (m.poolC false [23, 30, 54] [] 0 0 (by decide))
  have Z7669 := (m.poolC false [23, 33, 53] [] 0 0 (by decide))
  have Z7674 := (m.poolC false [23, 39, 53] [] 0 0 (by decide))
  have Z7675 := (m.poolC false [23, 39, 54] [] 0 0 (by decide))
  have Z7676 := (m.poolC false [23, 39, 57] [] 0 0 (by decide))
  have Z7678 := (m.poolC false [23, 51, 53] [] 0 0 (by decide))
  have Z7680 := (m.poolC false [23, 51, 57] [] 0 0 (by decide))
  have Z7681 := (m.poolC false [23, 51, 63] [] 0 0 (by decide))
  have Z7683 := (m.poolC false [23, 53, 57] [] 0 0 (by decide))
  have Z7684 := (m.poolC false [23, 53, 63] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 29, 30] [] 0 0 (by decide))
  have Z7698 := (m.poolC false [24, 29, 33] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 29, 53] [] 0 0 (by decide))
  have Z7702 := (m.poolC false [24, 29, 54] [] 0 0 (by decide))
  have Z7703 := (m.poolC false [24, 29, 57] [] 0 0 (by decide))
  have Z7704 := (m.poolC false [24, 29, 63] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 30, 53] [] 0 0 (by decide))
  have Z7732 := (m.poolC false [24, 57, 63] [] 0 0 (by decide))
  have Z7769 := (m.poolC false [29, 30, 33] [] 0 0 (by decide))
  have Z7770 := (m.poolC false [29, 30, 39] [] 0 0 (by decide))
  have Z7771 := (m.poolC false [29, 30, 51] [] 0 0 (by decide))
  have Z7772 := (m.poolC false [29, 30, 53] [] 0 0 (by decide))
  have Z7773 := (m.poolC false [29, 30, 54] [] 0 0 (by decide))
  have Z7774 := (m.poolC false [29, 30, 57] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [29, 30, 63] [] 0 0 (by decide))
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
  have Z7804 := (m.poolC false [30, 39, 53] [] 0 0 (by decide))
  have Z7808 := (m.poolC false [30, 51, 53] [] 0 0 (by decide))
  have Z7812 := (m.poolC false [30, 53, 54] [] 0 0 (by decide))
  have Z7818 := (m.poolC false [33, 39, 51] [] 0 0 (by decide))
  have Z7823 := (m.poolC false [33, 51, 53] [] 0 0 (by decide))
  have Z7827 := (m.poolC false [33, 53, 54] [] 0 0 (by decide))
  have Z7829 := (m.poolC false [33, 53, 63] [] 0 0 (by decide))
  have Z7833 := (m.poolC false [39, 51, 53] [] 0 0 (by decide))
  have Z7837 := (m.poolC false [39, 53, 54] [] 0 0 (by decide))
  have Z7839 := (m.poolC false [39, 53, 63] [] 0 0 (by decide))
  have Z7841 := (m.poolC false [39, 54, 63] [] 0 0 (by decide))
  have Z7843 := (m.poolC false [51, 53, 54] [] 0 0 (by decide))
  have Z7844 := (m.poolC false [51, 53, 57] [] 0 0 (by decide))
  have Z7845 := (m.poolC false [51, 53, 63] [] 0 0 (by decide))
  have Z7846 := (m.poolC false [51, 54, 57] [] 0 0 (by decide))
  have Z7848 := (m.poolC false [51, 57, 63] [] 0 0 (by decide))
  have Z7849 := (m.poolC false [53, 54, 57] [] 0 0 (by decide))
  have Z7850 := (m.poolC false [53, 54, 63] [] 0 0 (by decide))
  have Z7851 := (m.poolC false [53, 57, 63] [] 0 0 (by decide))
  have Z7852 := (m.poolC false [54, 57, 63] [] 0 0 (by decide))
  intro h16 h22 h56 h60 h78 h84 h92 h94 h112 h120 h124
  have u16 := posOk (f:=f) (i:=16) ((cell (p:=z) (x:=15) (s:=0) (by decide) (by decide)).mpr h16)
  have u22 := posOk (f:=f) (i:=22) ((cell (p:=z) (x:=21) (s:=0) (by decide) (by decide)).mpr h22)
  have u56 := posOk (f:=f) (i:=56) ((cell (p:=z) (x:=55) (s:=0) (by decide) (by decide)).mpr h56)
  have u60 := negOk (f:=f) (i:=60) (fun eq => h60 ((cell (p:=z) (x:=59) (s:=0) (by decide) (by decide)).mp eq))
  have u78 := negOk (f:=f) (i:=78) (fun eq => h78 ((cell (p:=z) (x:=13) (s:=1) (by decide) (by decide)).mp eq))
  have u84 := negOk (f:=f) (i:=84) (fun eq => h84 ((cell (p:=z) (x:=19) (s:=1) (by decide) (by decide)).mp eq))
  have u92 := posOk (f:=f) (i:=92) ((cell (p:=z) (x:=27) (s:=1) (by decide) (by decide)).mpr h92)
  have u94 := negOk (f:=f) (i:=94) (fun eq => h94 ((cell (p:=z) (x:=29) (s:=1) (by decide) (by decide)).mp eq))
  have u112 := posOk (f:=f) (i:=112) ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mpr h112)
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u124 := negOk (f:=f) (i:=124) (fun eq => h124 ((cell (p:=z) (x:=59) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u80 := (R u16 Z777 16)
  have u86 := (R u22 Z1095 22)
  have u28 := (R u92 Z1413 92)
  have u43 := Z2208
  have u107 := Z2209
  have u45 := Z2295
  have u109 := Z2296
  have u111 := (R u112 (R u109 (R u107 Z2409 107) 109) 112)
  have u49 := Z2488
  have u113 := Z2489
  have good : Claims4 f s25386 := ⟨⟨⟨⟨⟨⟨(R u1 Z8 1),Z3680,(R u1 Z8 1),(R u1 Z8 1)⟩,⟨(R (R Z932 u84 84) u86 86),(R (R (R Z5145 u60 60) u78 78) u124 124),(R (R Z932 u84 84) u86 86),(R (R Z932 u84 84) u86 86)⟩,⟨(R u16 Z1635 16),Z6725,(R u16 Z1635 16),(R u16 Z1635 16)⟩,⟨Z2575,Z7543,Z2575,Z2575⟩⟩,⟨⟨(R Z188 u84 84),(R Z4156 u78 78),(R Z188 u84 84),(R Z188 u84 84)⟩,⟨Z1168,(R Z5350 u84 84),Z1168,Z1168⟩,⟨(R u109 Z1924 109),Z6903,(R u109 Z1924 109),(R u109 Z1924 109)⟩,⟨(R Z2837 u120 120),(R Z7703 u94 94),(R Z2837 u120 120),(R Z2837 u120 120)⟩⟩,⟨⟨Z356,Z4814,Z356,Z356⟩,⟨Z1317,Z5601,Z1317,Z1317⟩,⟨Z2088,Z7027,Z2088,Z2088⟩,(R u109 Z3150 109)⟩,⟨⟨(R u107 Z554 107),Z4978,(R u107 Z554 107),(R u107 Z554 107)⟩,⟨Z1523,(R (R Z5836 u60 60) u124 124),Z1523,Z1523⟩,⟨(R u109 Z2324 109),Z7399,(R u109 Z2324 109),(R u109 Z2324 109)⟩,Z3375⟩⟩,⟨⟨⟨(R u65 Z32 65),Z3735,(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z999,(R (R (R Z5191 u60 60) u78 78) u124 124),Z999,Z999⟩,⟨Z1755,Z6789,Z1755,Z1755⟩,⟨(R (R Z2677 u84 84) u120 120),Z7584,(R (R Z2677 u84 84) u120 120),(R (R Z2677 u84 84) u120 120)⟩⟩,⟨⟨Z244,(R (R Z4542 u60 60) u124 124),Z244,Z244⟩,⟨Z1190,(R Z5395 u84 84),Z1190,Z1190⟩,⟨Z1976,Z6940,Z1976,Z1976⟩,⟨(R u56 Z2855 56),(R Z7783 u94 94),(R u56 Z2855 56),(R u56 Z2855 56)⟩⟩,⟨⟨Z383,Z4850,Z383,Z383⟩,⟨Z1371,(R (R Z5650 u60 60) u124 124),Z1371,Z1371⟩,⟨Z2180,Z7095,Z2180,Z2180⟩,Z3198⟩,⟨⟨(R u45 Z634 45),(R (R Z5018 u60 60) u124 124),(R u45 Z634 45),(R u45 Z634 45)⟩,⟨(R u22 Z1539 22),Z6054,(R u22 Z1539 22),(R u22 Z1539 22)⟩,⟨(R u109 Z2361 109),(R Z7425 u94 94),(R u109 Z2361 109),(R u109 Z2361 109)⟩,Z3491⟩⟩,⟨⟨⟨(R u65 Z65 65),Z3848,(R u65 Z65 65),(R u65 Z65 65)⟩,⟨(R u22 Z1097 22),Z5235,(R u22 Z1097 22),(R u22 Z1097 22)⟩,⟨(R u107 Z1819 107),(R Z6820 u94 94),(R u107 Z1819 107),(R u107 Z1819 107)⟩,⟨Z2734,Z7623,Z2734,Z2734⟩⟩,⟨⟨Z300,(R (R Z4728 u60 60) u124 124),Z300,Z300⟩,⟨(R u56 (R u22 Z1214 22) 56),Z5532,(R u56 (R u22 Z1214 22) 56),(R u56 (R u22 Z1214 22) 56)⟩,⟨Z2006,Z6966,Z2006,Z2006⟩,⟨Z2942,Z7812,Z2942,Z2942⟩⟩,⟨⟨(R u65 Z437 65),(R (R Z4891 u60 60) u124 124),(R u65 Z437 65),(R u65 Z437 65)⟩,⟨(R u92 Z1440 92),Z5716,(R u92 Z1440 92),(R u92 Z1440 92)⟩,⟨(R u107 Z2229 107),Z7200,(R u107 Z2229 107),(R u107 Z2229 107)⟩,Z3239⟩,⟨⟨(R u16 Z732 16),(R Z5059 u78 78),(R u16 Z732 16),(R u16 Z732 16)⟩,⟨Z1587,Z6402,Z1587,Z1587⟩,⟨(R u113 Z2506 113),(R Z7457 u94 94),(R u113 Z2506 113),(R u113 Z2506 113)⟩,Z3559⟩⟩,⟨⟨⟨(R u65 Z127 65),Z3884,(R u65 Z127 65),(R u65 Z127 65)⟩,⟨(R u22 Z1113 22),Z5275,(R u22 Z1113 22),(R u22 Z1113 22)⟩,⟨Z1870,Z6870,Z1870,Z1870⟩,⟨(R u56 Z2790 56),Z7661,(R u56 Z2790 56),(R u56 Z2790 56)⟩⟩,⟨⟨Z335,(R (R (R Z4765 u60 60) u78 78) u124 124),Z335,Z335⟩,⟨Z1279,Z5564,Z1279,Z1279⟩,⟨Z2049,(R Z7003 u94 94),Z2049,Z2049⟩,⟨(R u107 Z3037 107),Z7851,(R u107 Z3037 107),(R u107 Z3037 107)⟩⟩,⟨⟨Z500,Z4927,Z500,Z500⟩,⟨Z1490,Z5766,Z1490,Z1490⟩,⟨(R u112 (R u107 Z2273 107) 112),Z7246,(R u112 (R u107 Z2273 107) 112),(R u112 (R u107 Z2273 107) 112)⟩,Z3294⟩,⟨⟨(R u16 Z791 16),(R Z5104 u78 78),(R u16 Z791 16),(R u16 Z791 16)⟩,⟨Z1607,(R Z6586 u94 94),Z1607,Z1607⟩,⟨(R u49 Z2525 49),Z7488,(R u49 Z2525 49),(R u49 Z2525 49)⟩,Z3615⟩⟩⟩,⟨⟨⟨⟨(R u65 Z20 65),Z3686,(R u65 Z20 65),(R u65 Z20 65)⟩,⟨Z959,(R (R (R Z5154 u60 60) u78 78) u124 124),Z959,Z959⟩,⟨(R u92 Z1658 92),(R Z6739 u94 94),(R u92 Z1658 92),(R u92 Z1658 92)⟩,⟨(R u113 Z2602 113),Z7561,(R u113 Z2602 113),(R u113 Z2602 113)⟩⟩,⟨⟨(R Z192 u84 84),Z4202,(R Z192 u84 84),(R Z192 u84 84)⟩,⟨Z1176,(R Z5364 u84 84),Z1176,Z1176⟩,⟨Z1950,(R Z6908 u94 94),Z1950,Z1950⟩,⟨(R u56 Z2843 56),(R Z7769 u94 94),(R u56 Z2843 56),(R u56 Z2843 56)⟩⟩,⟨⟨Z360,Z4824,Z360,Z360⟩,⟨Z1327,Z5609,Z1327,Z1327⟩,⟨(R u45 (R u43 Z2103 43) 45),Z7032,(R u45 (R u43 Z2103 43) 45),(R u45 (R u43 Z2103 43) 45)⟩,Z3169⟩,⟨⟨Z559,Z4983,Z559,Z559⟩,⟨(R u22 Z1527 22),(R (R Z5851 u60 60) u124 124),(R u22 Z1527 22),(R u22 Z1527 22)⟩,⟨(R (R u109 Z2328 109) u111 111),Z7408,(R (R u109 Z2328 109) u111 111),(R (R u109 Z2328 109) u111 111)⟩,Z3388⟩⟩,⟨⟨⟨(R u1 Z37 1),Z3763,(R u1 Z37 1),(R u1 Z37 1)⟩,⟨Z1008,(R Z5199 u84 84),Z1008,Z1008⟩,⟨Z1773,(R Z6797 u94 94),Z1773,Z1773⟩,⟨Z2681,(R Z7599 u94 94),Z2681,Z2681⟩⟩,⟨⟨(R u22 Z263 22),(R (R Z4580 u60 60) u124 124),(R u22 Z263 22),(R u22 Z263 22)⟩,⟨Z1195,(R (R (R Z5405 u60 60) u84 84) u124 124),Z1195,Z1195⟩,⟨Z1983,Z6944,Z1983,Z1983⟩,⟨(R u56 Z2860 56),(R Z7787 u94 94),(R u56 Z2860 56),(R u56 Z2860 56)⟩⟩,⟨⟨Z391,Z4858,Z391,Z391⟩,⟨(R u92 Z1387 92),(R (R Z5669 u60 60) u124 124),(R u92 Z1387 92),(R u92 Z1387 92)⟩,⟨Z2204,(R Z7109 u94 94),Z2204,Z2204⟩,(R Z3207 u94 94)⟩,⟨⟨(R u109 Z663 109),Z5027,(R u109 Z663 109),(R u109 Z663 109)⟩,⟨Z1575,(R Z6134 u94 94),Z1575,Z1575⟩,⟨(R u45 (R u43 Z2395 43) 45),Z7429,(R u45 (R u43 Z2395 43) 45),(R u45 (R u43 Z2395 43) 45)⟩,Z3501⟩⟩,⟨⟨⟨(R u65 Z69 65),Z3868,(R u65 Z69 65),(R u65 Z69 65)⟩,⟨(R u22 Z1101 22),Z5240,(R u22 Z1101 22),(R u22 Z1101 22)⟩,⟨Z1837,Z6825,Z1837,Z1837⟩,⟨(R u56 (R u22 Z2749 22) 56),Z7627,(R u56 (R u22 Z2749 22) 56),(R u56 (R u22 Z2749 22) 56)⟩⟩,⟨⟨Z315,Z4740,Z315,Z315⟩,⟨(R u56 Z1220 56),Z5536,(R u56 Z1220 56),(R u56 Z1220 56)⟩,⟨Z2021,Z6970,Z2021,Z2021⟩,⟨Z2979,Z7829,Z2979,Z2979⟩⟩,⟨⟨Z455,(R Z4904 u78 78),Z455,Z455⟩,⟨(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R Z5729 u60 60) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124),(R (R u92 (R Z1461 u84 84) 92) u124 124)⟩,⟨(R u107 Z2234 107),Z7215,(R u107 Z2234 107),(R u107 Z2234 107)⟩,Z3252⟩,⟨⟨(R (R Z773 u80 80) u111 111),(R Z5066 u78 78),(R (R Z773 u80 80) u111 111),(R (R Z773 u80 80) u111 111)⟩,⟨Z1591,Z6430,Z1591,Z1591⟩,⟨(R u113 Z2510 113),Z7462,(R u113 Z2510 113),(R u113 Z2510 113)⟩,Z3574⟩⟩,⟨⟨⟨Z141,Z4012,Z141,Z141⟩,⟨Z1151,Z5290,Z1151,Z1151⟩,⟨Z1879,Z6875,Z1879,Z1879⟩,⟨(R u56 Z2797 56),Z7674,(R u56 Z2797 56),(R u56 Z2797 56)⟩⟩,⟨⟨Z342,Z4770,Z342,Z342⟩,⟨Z1293,Z5570,Z1293,Z1293⟩,⟨Z2056,(R Z7007 u94 94),Z2056,Z2056⟩,(R Z3047 u124 124)⟩,⟨⟨(R Z507 u78 78),(R Z4938 u84 84),(R Z507 u78 78),(R Z507 u78 78)⟩,⟨Z1507,(R (R Z5787 u60 60) u124 124),Z1507,Z1507⟩,⟨(R u45 Z2300 45),(R Z7261 u94 94),(R u45 Z2300 45),(R u45 Z2300 45)⟩,Z3317⟩,⟨⟨(R u49 (R u1 Z849 1) 49),(R Z5113 u78 78),(R u49 (R u1 Z849 1) 49),(R u49 (R u1 Z849 1) 49)⟩,⟨Z1611,(R Z6595 u94 94),Z1611,Z1611⟩,⟨(R u49 Z2532 49),Z7493,(R u49 Z2532 49),(R u49 Z2532 49)⟩,Z3632⟩⟩⟩,⟨⟨⟨⟨(R u65 Z24 65),Z3710,(R u65 Z24 65),(R u65 Z24 65)⟩,⟨(R Z985 u84 84),(R Z5164 u78 78),(R Z985 u84 84),(R Z985 u84 84)⟩,⟨(R u49 (R u1 Z1688 1) 49),(R Z6755 u94 94),(R u49 (R u1 Z1688 1) 49),(R u49 (R u1 Z1688 1) 49)⟩,⟨(R u113 Z2614 113),Z7572,(R u113 Z2614 113),(R u113 Z2614 113)⟩⟩,⟨⟨(R u65 Z221 65),(R Z4270 u84 84),(R u65 Z221 65),(R u65 Z221 65)⟩,⟨Z1180,(R Z5372 u84 84),Z1180,Z1180⟩,⟨Z1964,Z6913,Z1964,Z1964⟩,⟨(R u56 Z2847 56),(R Z7773 u94 94),(R u56 Z2847 56),(R u56 Z2847 56)⟩⟩,⟨⟨Z365,(R (R Z4835 u60 60) u124 124),Z365,Z365⟩,⟨(R u92 Z1337 92),Z5617,(R u92 Z1337 92),(R u92 Z1337 92)⟩,⟨(R u109 (R u107 Z2139 107) 109),Z7051,(R u109 (R u107 Z2139 107) 109),(R u109 (R u107 Z2139 107) 109)⟩,Z3179⟩,⟨⟨(R u92 Z599 92),Z4996,(R u92 Z599 92),(R u92 Z599 92)⟩,⟨Z1531,Z5862,Z1531,Z1531⟩,⟨(R u45 Z2336 45),(R Z7414 u94 94),(R u45 Z2336 45),(R u45 Z2336 45)⟩,Z3455⟩⟩,⟨⟨⟨(R u1 Z41 1),Z3823,(R u1 Z41 1),(R u1 Z41 1)⟩,⟨Z1082,(R Z5206 u84 84),Z1082,Z1082⟩,⟨Z1779,Z6803,Z1779,Z1779⟩,⟨(R u113 Z2712 113),(R Z7603 u94 94),(R u113 Z2712 113),(R u113 Z2712 113)⟩⟩,⟨⟨Z277,(R (R Z4662 u60 60) u124 124),Z277,Z277⟩,⟨Z1200,(R Z5417 u84 84),Z1200,Z1200⟩,⟨Z1989,Z6954,Z1989,Z1989⟩,⟨(R u56 Z2865 56),(R Z7791 u94 94),(R u56 Z2865 56),(R u56 Z2865 56)⟩⟩,⟨⟨(R Z400 u80 80),Z4866,(R Z400 u80 80),(R Z400 u80 80)⟩,⟨(R u92 Z1391 92),Z5686,(R u92 Z1391 92),(R u92 Z1391 92)⟩,⟨(R u43 Z2216 43),Z7146,(R u43 Z2216 43),(R u43 Z2216 43)⟩,Z3211⟩,⟨⟨Z676,(R (R Z5039 u60 60) u124 124),Z676,Z676⟩,⟨Z1579,Z6218,Z1579,Z1579⟩,⟨(R u112 (R Z2482 u111 111) 112),Z7433,(R u112 (R Z2482 u111 111) 112),(R u112 (R Z2482 u111 111) 112)⟩,Z3522⟩⟩,⟨⟨⟨(R u1 Z89 1),Z3876,(R u1 Z89 1),(R u1 Z89 1)⟩,⟨(R u22 Z1105 22),(R (R Z5255 u60 60) u124 124),(R u22 Z1105 22),(R u22 Z1105 22)⟩,⟨Z1856,(R Z6851 u94 94),Z1856,Z1856⟩,⟨Z2777,(R Z7652 u94 94),Z2777,Z2777⟩⟩,⟨⟨Z323,(R (R Z4748 u60 60) u124 124),Z323,Z323⟩,⟨(R (R (R Z1250 u84 84) u86 86) u120 120),Z5544,(R (R (R Z1250 u84 84) u86 86) u120 120),(R (R (R Z1250 u84 84) u86 86) u120 120)⟩,⟨Z2035,Z6977,Z2035,Z2035⟩,⟨(R Z2993 u124 124),Z7841,(R Z2993 u124 124),(R Z2993 u124 124)⟩⟩,⟨⟨Z475,(R Z4913 u78 78),Z475,Z475⟩,⟨(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R Z5735 u60 60) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124),(R (R u92 (R Z1465 u84 84) 92) u124 124)⟩,⟨(R (R u107 Z2241 107) u111 111),Z7225,(R (R u107 Z2241 107) u111 111),(R (R u107 Z2241 107) u111 111)⟩,(R Z3262 u111 111)⟩,⟨⟨(R u16 Z778 16),(R Z5072 u78 78),(R u16 Z778 16),(R u16 Z778 16)⟩,⟨Z1599,Z6478,Z1599,Z1599⟩,⟨(R u113 Z2514 113),Z7476,(R u113 Z2514 113),(R u113 Z2514 113)⟩,Z3593⟩⟩,⟨⟨⟨Z161,(R Z4052 u78 78),Z161,Z161⟩,⟨Z1159,Z5302,Z1159,Z1159⟩,⟨Z1885,Z6883,Z1885,Z1885⟩,⟨Z2829,Z7680,Z2829,Z2829⟩⟩,⟨⟨Z347,(R (R Z4781 u60 60) u124 124),Z347,Z347⟩,⟨Z1305,Z5576,Z1305,Z1305⟩,⟨(R u56 Z2068 56),Z7012,(R u56 Z2068 56),(R u56 Z2068 56)⟩,(R u45 Z3121 45)⟩,⟨⟨(R Z511 u78 78),(R (R (R Z4949 u60 60) u84 84) u124 124),(R Z511 u78 78),(R Z511 u78 78)⟩,⟨(R Z1514 u94 94),Z5801,(R Z1514 u94 94),(R Z1514 u94 94)⟩,⟨(R u45 Z2311 45),Z7270,(R u45 Z2311 45),(R u45 Z2311 45)⟩,Z3325⟩,⟨⟨(R u113 (R u65 Z875 65) 113),(R (R (R Z5124 u60 60) u78 78) u124 124),(R u113 (R u65 Z875 65) 113),(R u113 (R u65 Z875 65) 113)⟩,⟨Z1615,Z6642,Z1615,Z1615⟩,⟨(R u113 Z2552 113),(R Z7532 u94 94),(R u113 Z2552 113),(R u113 Z2552 113)⟩,Z3653⟩⟩⟩,⟨⟨⟨⟨(R u65 Z28 65),Z3719,(R u65 Z28 65),(R u65 Z28 65)⟩,⟨Z992,(R (R (R Z5175 u60 60) u78 78) u124 124),Z992,Z992⟩,⟨Z1731,Z6781,Z1731,Z1731⟩,⟨Z2628,Z7577,Z2628,Z2628⟩⟩,⟨⟨(R u65 Z232 65),(R (R Z4458 u60 60) u124 124),(R u65 Z232 65),(R u65 Z232 65)⟩,⟨Z1185,(R (R (R Z5387 u60 60) u84 84) u124 124),Z1185,Z1185⟩,⟨Z1968,Z6934,Z1968,Z1968⟩,⟨(R u56 Z2851 56),(R Z7778 u94 94),(R u56 Z2851 56),(R u56 Z2851 56)⟩⟩,⟨⟨Z372,Z4839,Z372,Z372⟩,⟨(R u92 Z1349 92),Z5630,(R u92 Z1349 92),(R u92 Z1349 92)⟩,⟨Z2175,Z7076,Z2175,Z2175⟩,Z3184⟩,⟨⟨(R Z613 u80 80),(R (R Z5009 u60 60) u124 124),(R Z613 u80 80),(R Z613 u80 80)⟩,⟨Z1535,Z6006,Z1535,Z1535⟩,⟨(R u112 (R u109 Z2356 109) 112),Z7419,(R u112 (R u109 Z2356 109) 112),(R u112 (R u109 Z2356 109) 112)⟩,Z3464⟩⟩,⟨⟨⟨(R u1 Z45 1),Z3829,(R u1 Z45 1),(R u1 Z45 1)⟩,⟨(R Z1091 u86 86),Z5224,(R Z1091 u86 86),(R Z1091 u86 86)⟩,⟨Z1784,Z6813,Z1784,Z1784⟩,⟨(R u113 Z2719 113),Z7608,(R u113 Z2719 113),(R u113 Z2719 113)⟩⟩,⟨⟨(R Z296 u86 86),Z4691,(R Z296 u86 86),(R Z296 u86 86)⟩,⟨Z1206,Z5525,Z1206,Z1206⟩,⟨Z1993,(R Z6962 u94 94),Z1993,Z1993⟩,⟨(R u113 Z2924 113),(R Z7796 u94 94),(R u113 Z2924 113),(R u113 Z2924 113)⟩⟩,⟨⟨(R Z405 u80 80),(R (R Z4880 u60 60) u124 124),(R Z405 u80 80),(R Z405 u80 80)⟩,⟨Z1401,(R (R Z5705 u60 60) u124 124),Z1401,Z1401⟩,⟨(R u43 Z2224 43),Z7189,(R u43 Z2224 43),(R u43 Z2224 43)⟩,Z3235⟩,⟨⟨(R u16 Z685 16),Z5046,(R u16 Z685 16),(R u16 Z685 16)⟩,⟨Z1583,(R Z6314 u94 94),Z1583,Z1583⟩,⟨(R u112 (R (R Z2486 u80 80) u111 111) 112),(R Z7453 u94 94),(R u112 (R (R Z2486 u80 80) u111 111) 112),(R u112 (R (R Z2486 u80 80) u111 111) 112)⟩,Z3543⟩⟩,⟨⟨⟨(R u65 Z116 65),Z3880,(R u65 Z116 65),(R u65 Z116 65)⟩,⟨(R u22 Z1109 22),Z5267,(R u22 Z1109 22),(R u22 Z1109 22)⟩,⟨Z1863,Z6857,Z1863,Z1863⟩,⟨(R (R Z2784 u86 86) u120 120),(R Z7656 u94 94),(R (R Z2784 u86 86) u120 120),(R (R Z2784 u86 86) u120 120)⟩⟩,⟨⟨Z330,(R Z4754 u78 78),Z330,Z330⟩,⟨Z1254,Z5557,Z1254,Z1254⟩,⟨(R Z2044 u111 111),Z6981,(R Z2044 u111 111),(R Z2044 u111 111)⟩,⟨Z2997,Z7846,Z2997,Z2997⟩⟩,⟨⟨Z484,(R Z4920 u78 78),Z484,Z484⟩,⟨Z1471,(R (R Z5750 u60 60) u124 124),Z1471,Z1471⟩,⟨(R u43 Z2251 43),Z7233,(R u43 Z2251 43),(R u43 Z2251 43)⟩,Z3268⟩,⟨⟨(R u16 Z783 16),(R (R Z5082 u78 78) u84 84),(R u16 Z783 16),(R u16 Z783 16)⟩,⟨Z1603,(R Z6569 u94 94),Z1603,Z1603⟩,⟨(R u113 Z2518 113),Z7482,(R u113 Z2518 113),(R u113 Z2518 113)⟩,Z3606⟩⟩,⟨⟨⟨Z178,(R (R Z4112 u60 60) u124 124),Z178,Z178⟩,⟨Z1164,(R (R (R Z5337 u60 60) u84 84) u124 124),Z1164,Z1164⟩,⟨Z1889,(R Z6892 u94 94),Z1889,Z1889⟩,⟨Z2833,(R Z7697 u94 94),Z2833,Z2833⟩⟩,⟨⟨Z351,(R Z4789 u84 84),Z351,Z351⟩,⟨Z1313,Z5587,Z1313,Z1313⟩,⟨(R u112 Z2080 112),Z7021,(R u112 Z2080 112),(R u112 Z2080 112)⟩,(R u109 Z3141 109)⟩,⟨⟨(R u107 Z545 107),Z4967,(R u107 Z545 107),(R u107 Z545 107)⟩,⟨Z1518,(R (R Z5815 u60 60) u124 124),Z1518,Z1518⟩,⟨(R u109 Z2316 109),Z7288,(R u109 Z2316 109),(R u109 Z2316 109)⟩,Z3353⟩,⟨⟨Z907,(R Z5137 u78 78),Z907,Z907⟩,⟨Z1620,Z6717,Z1620,Z1620⟩,⟨(R u113 Z2556 113),(R Z7536 u94 94),(R u113 Z2556 113),(R u113 Z2556 113)⟩,Z3672⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3682,(R u1 Z16 1),(R u1 Z16 1)⟩,⟨(R Z933 u84 84),(R Z5146 u78 78),(R Z933 u84 84),(R Z933 u84 84)⟩,⟨(R u16 Z1641 16),Z6726,(R u16 Z1641 16),(R u16 Z1641 16)⟩,⟨(R u49 Z2576 49),Z7553,(R u49 Z2576 49),(R u49 Z2576 49)⟩⟩,⟨⟨Z189,(R (R (R Z4178 u60 60) u78 78) u124 124),Z189,Z189⟩,⟨Z1172,(R (R (R Z5360 u60 60) u84 84) u124 124),Z1172,Z1172⟩,⟨(R u109 Z1925 109),Z6904,(R u109 Z1925 109),(R u109 Z1925 109)⟩,⟨(R Z2838 u120 120),(R Z7704 u94 94),(R Z2838 u120 120),(R Z2838 u120 120)⟩⟩,⟨⟨Z357,Z4815,Z357,Z357⟩,⟨Z1324,(R (R Z5605 u60 60) u124 124),Z1324,Z1324⟩,⟨(R u112 Z2090 112),Z7028,(R u112 Z2090 112),(R u112 Z2090 112)⟩,(R u109 Z3151 109)⟩,⟨⟨(R u107 Z556 107),Z4980,(R u107 Z556 107),(R u107 Z556 107)⟩,⟨(R u22 Z1524 22),(R (R Z5840 u60 60) u124 124),(R u22 Z1524 22),(R u22 Z1524 22)⟩,⟨(R u109 Z2325 109),(R Z7402 u94 94),(R u109 Z2325 109),(R u109 Z2325 109)⟩,Z3382⟩⟩,⟨⟨⟨(R u65 Z34 65),Z3738,(R u65 Z34 65),(R u65 Z34 65)⟩,⟨Z1001,(R Z5195 u84 84),Z1001,Z1001⟩,⟨Z1756,Z6790,Z1756,Z1756⟩,⟨(R (R Z2678 u84 84) u124 124),Z7586,(R (R Z2678 u84 84) u124 124),(R (R Z2678 u84 84) u124 124)⟩⟩,⟨⟨Z247,(R (R Z4544 u60 60) u124 124),Z247,Z247⟩,⟨Z1192,(R Z5397 u84 84),Z1192,Z1192⟩,⟨Z1979,Z6941,Z1979,Z1979⟩,⟨(R u56 Z2857 56),(R Z7784 u94 94),(R u56 Z2857 56),(R u56 Z2857 56)⟩⟩,⟨⟨Z385,Z4851,Z385,Z385⟩,⟨(R Z1381 u28 28),(R (R Z5651 u60 60) u124 124),(R Z1381 u28 28),(R Z1381 u28 28)⟩,⟨Z2201,(R Z7098 u94 94),Z2201,Z2201⟩,Z3201⟩,⟨⟨(R u109 Z657 109),Z5019,(R u109 Z657 109),(R u109 Z657 109)⟩,⟨Z1572,(R Z6066 u94 94),Z1572,Z1572⟩,⟨(R u109 Z2363 109),Z7426,(R u109 Z2363 109),(R u109 Z2363 109)⟩,Z3495⟩⟩,⟨⟨⟨(R u65 Z66 65),Z3854,(R u65 Z66 65),(R u65 Z66 65)⟩,⟨(R u22 Z1098 22),Z5236,(R u22 Z1098 22),(R u22 Z1098 22)⟩,⟨(R u107 Z1827 107),Z6821,(R u107 Z1827 107),(R u107 Z1827 107)⟩,⟨(R u56 Z2746 56),Z7624,(R u56 Z2746 56),(R u56 Z2746 56)⟩⟩,⟨⟨Z308,(R Z4733 u78 78),Z308,Z308⟩,⟨(R u56 (R u22 Z1216 22) 56),Z5533,(R u56 (R u22 Z1216 22) 56),(R u56 (R u22 Z1216 22) 56)⟩,⟨Z2017,Z6967,Z2017,Z2017⟩,⟨Z2946,Z7818,Z2946,Z2946⟩⟩,⟨⟨(R u65 Z440 65),(R (R Z4901 u60 60) u124 124),(R u65 Z440 65),(R u65 Z440 65)⟩,⟨(R u92 Z1442 92),Z5719,(R u92 Z1442 92),(R u92 Z1442 92)⟩,⟨(R u107 Z2230 107),Z7201,(R u107 Z2230 107),(R u107 Z2230 107)⟩,Z3241⟩,⟨⟨Z750,(R Z5063 u78 78),Z750,Z750⟩,⟨Z1588,Z6406,Z1588,Z1588⟩,⟨(R u113 Z2507 113),(R Z7458 u94 94),(R u113 Z2507 113),(R u113 Z2507 113)⟩,Z3560⟩⟩,⟨⟨⟨(R u65 Z128 65),Z3885,(R u65 Z128 65),(R u65 Z128 65)⟩,⟨(R u22 Z1114 22),Z5276,(R u22 Z1114 22),(R u22 Z1114 22)⟩,⟨Z1875,Z6871,Z1875,Z1875⟩,⟨(R u56 Z2793 56),Z7662,(R u56 Z2793 56),(R u56 Z2793 56)⟩⟩,⟨⟨Z336,(R Z4766 u78 78),Z336,Z336⟩,⟨Z1281,Z5565,Z1281,Z1281⟩,⟨Z2050,(R Z7004 u94 94),Z2050,Z2050⟩,⟨(R u107 Z3041 107),Z7852,(R u107 Z3041 107),(R u107 Z3041 107)⟩⟩,⟨⟨Z501,Z4931,Z501,Z501⟩,⟨Z1491,(R (R Z5771 u60 60) u124 124),Z1491,Z1491⟩,⟨(R u112 (R u107 Z2275 107) 112),Z7247,(R u112 (R u107 Z2275 107) 112),(R u112 (R u107 Z2275 107) 112)⟩,(R u112 Z3300 112)⟩,⟨⟨(R u16 Z794 16),(R Z5105 u78 78),(R u16 Z794 16),(R u16 Z794 16)⟩,⟨Z1608,(R Z6590 u94 94),Z1608,Z1608⟩,⟨(R u49 Z2526 49),Z7489,(R u49 Z2526 49),(R u49 Z2526 49)⟩,Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3688,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z962,(R Z5155 u78 78),Z962,Z962⟩,⟨Z1660,Z6742,Z1660,Z1660⟩,⟨(R u113 Z2604 113),(R Z7569 u94 94),(R u113 Z2604 113),(R u113 Z2604 113)⟩⟩,⟨⟨(R Z193 u84 84),Z4216,(R Z193 u84 84),(R Z193 u84 84)⟩,⟨Z1177,(R Z5366 u84 84),Z1177,Z1177⟩,⟨Z1953,Z6909,Z1953,Z1953⟩,⟨(R u56 Z2844 56),(R Z7770 u94 94),(R u56 Z2844 56),(R u56 Z2844 56)⟩⟩,⟨⟨(R u16 Z361 16),Z4825,(R u16 Z361 16),(R u16 Z361 16)⟩,⟨(R Z1330 u28 28),Z5610,(R Z1330 u28 28),(R Z1330 u28 28)⟩,⟨(R u45 (R u43 Z2114 43) 45),Z7033,(R u45 (R u43 Z2114 43) 45),(R u45 (R u43 Z2114 43) 45)⟩,Z3171⟩,⟨⟨Z565,(R (R Z4988 u60 60) u124 124),Z565,Z565⟩,⟨(R u22 Z1528 22),Z5852,(R u22 Z1528 22),(R u22 Z1528 22)⟩,⟨Z2329,Z7410,Z2329,Z2329⟩,Z3412⟩⟩,⟨⟨⟨(R u1 Z38 1),Z3765,(R u1 Z38 1),(R u1 Z38 1)⟩,⟨Z1042,(R Z5200 u84 84),Z1042,Z1042⟩,⟨Z1774,Z6800,Z1774,Z1774⟩,⟨(R u49 Z2682 49),(R Z7600 u94 94),(R u49 Z2682 49),(R u49 Z2682 49)⟩⟩,⟨⟨Z265,(R (R Z4610 u60 60) u124 124),Z265,Z265⟩,⟨Z1196,(R Z5407 u84 84),Z1196,Z1196⟩,⟨Z1985,Z6945,Z1985,Z1985⟩,⟨(R u56 Z2861 56),(R Z7788 u94 94),(R u56 Z2861 56),(R u56 Z2861 56)⟩⟩,⟨⟨Z392,Z4860,Z392,Z392⟩,⟨(R u92 Z1388 92),(R (R Z5677 u60 60) u124 124),(R u92 Z1388 92),(R u92 Z1388 92)⟩,⟨Z2205,(R Z7119 u94 94),Z2205,Z2205⟩,(R Z3208 u94 94)⟩,⟨⟨(R u109 Z664 109),(R (R Z5033 u60 60) u124 124),(R u109 Z664 109),(R u109 Z664 109)⟩,⟨Z1576,Z6182,Z1576,Z1576⟩,⟨(R u112 Z2472 112),Z7430,(R u112 Z2472 112),(R u112 Z2472 112)⟩,Z3503⟩⟩,⟨⟨⟨(R u65 Z70 65),Z3873,(R u65 Z70 65),(R u65 Z70 65)⟩,⟨(R u22 Z1102 22),(R (R Z5244 u60 60) u124 124),(R u22 Z1102 22),(R u22 Z1102 22)⟩,⟨Z1849,Z6827,Z1849,Z1849⟩,⟨(R u56 (R u22 Z2750 22) 56),Z7629,(R u56 (R u22 Z2750 22) 56),(R u56 (R u22 Z2750 22) 56)⟩⟩,⟨⟨Z318,Z4741,Z318,Z318⟩,⟨(R u56 Z1221 56),(R (R Z5539 u60 60) u124 124),(R u56 Z1221 56),(R u56 Z1221 56)⟩,⟨Z2026,(R Z6973 u94 94),Z2026,Z2026⟩,⟨Z2990,Z7833,Z2990,Z2990⟩⟩,⟨⟨Z459,(R (R Z4905 u78 78) u84 84),Z459,Z459⟩,⟨(R (R u92 Z1462 92) u124 124),Z5730,(R (R u92 Z1462 92) u124 124),(R (R u92 Z1462 92) u124 124)⟩,⟨(R u107 Z2238 107),Z7216,(R u107 Z2238 107),(R u107 Z2238 107)⟩,(R Z3258 u111 111)⟩,⟨⟨(R (R Z774 u80 80) u111 111),(R Z5067 u78 78),(R (R Z774 u80 80) u111 111),(R (R Z774 u80 80) u111 111)⟩,⟨Z1592,Z6434,Z1592,Z1592⟩,⟨(R u113 Z2511 113),Z7464,(R u113 Z2511 113),(R u113 Z2511 113)⟩,Z3575⟩⟩,⟨⟨⟨Z158,Z4020,Z158,Z158⟩,⟨Z1154,Z5291,Z1154,Z1154⟩,⟨Z1880,Z6878,Z1880,Z1880⟩,⟨Z2807,Z7675,Z2807,Z2807⟩⟩,⟨⟨Z343,Z4771,Z343,Z343⟩,⟨Z1301,Z5571,Z1301,Z1301⟩,⟨(R u56 Z2059 56),(R Z7008 u94 94),(R u56 Z2059 56),(R u56 Z2059 56)⟩,Z3105⟩,⟨⟨(R Z508 u78 78),(R Z4939 u84 84),(R Z508 u78 78),(R Z508 u78 78)⟩,⟨Z1509,(R (R Z5793 u60 60) u124 124),Z1509,Z1509⟩,⟨(R u45 Z2306 45),(R Z7262 u94 94),(R u45 Z2306 45),(R u45 Z2306 45)⟩,Z3318⟩,⟨⟨(R u49 (R u1 Z850 1) 49),(R Z5114 u78 78),(R u49 (R u1 Z850 1) 49),(R u49 (R u1 Z850 1) 49)⟩,⟨Z1612,(R Z6597 u94 94),Z1612,Z1612⟩,⟨(R u113 Z2549 113),(R Z7503 u94 94),(R u113 Z2549 113),(R u113 Z2549 113)⟩,Z3633⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3712,(R u65 Z25 65),(R u65 Z25 65)⟩,⟨(R Z986 u84 84),(R (R (R Z5169 u60 60) u78 78) u124 124),(R Z986 u84 84),(R Z986 u84 84)⟩,⟨(R u113 (R u65 Z1714 65) 113),Z6758,(R u113 (R u65 Z1714 65) 113),(R u113 (R u65 Z1714 65) 113)⟩,⟨(R u113 Z2616 113),Z7573,(R u113 Z2616 113),(R u113 Z2616 113)⟩⟩,⟨⟨(R u65 Z225 65),(R (R (R Z4302 u60 60) u84 84) u124 124),(R u65 Z225 65),(R u65 Z225 65)⟩,⟨Z1181,(R (R (R Z5379 u60 60) u84 84) u124 124),Z1181,Z1181⟩,⟨Z1965,Z6915,Z1965,Z1965⟩,⟨(R u56 Z2848 56),(R Z7774 u94 94),(R u56 Z2848 56),(R u56 Z2848 56)⟩⟩,⟨⟨(R u16 Z368 16),Z4836,(R u16 Z368 16),(R u16 Z368 16)⟩,⟨Z1342,(R (R Z5622 u60 60) u124 124),Z1342,Z1342⟩,⟨(R u109 (R u107 Z2140 107) 109),Z7069,(R u109 (R u107 Z2140 107) 109),(R u109 (R u107 Z2140 107) 109)⟩,Z3180⟩,⟨⟨(R u92 Z605 92),(R (R Z4999 u60 60) u124 124),(R u92 Z605 92),(R u92 Z605 92)⟩,⟨Z1532,(R (R Z5872 u60 60) u124 124),Z1532,Z1532⟩,⟨(R u45 Z2337 45),Z7415,(R u45 Z2337 45),(R u45 Z2337 45)⟩,Z3456⟩⟩,⟨⟨⟨(R u1 Z42 1),Z3826,(R u1 Z42 1),(R u1 Z42 1)⟩,⟨Z1083,(R Z5207 u84 84),Z1083,Z1083⟩,⟨Z1780,Z6806,Z1780,Z1780⟩,⟨(R u113 Z2713 113),(R Z7604 u94 94),(R u113 Z2713 113),(R u113 Z2713 113)⟩⟩,⟨⟨Z286,(R (R Z4664 u60 60) u124 124),Z286,Z286⟩,⟨Z1201,(R (R Z5518 u60 60) u124 124),Z1201,Z1201⟩,⟨Z1990,Z6958,Z1990,Z1990⟩,⟨(R u56 Z2866 56),(R Z7792 u94 94),(R u56 Z2866 56),(R u56 Z2866 56)⟩⟩,⟨⟨(R Z401 u80 80),Z4870,(R Z401 u80 80),(R Z401 u80 80)⟩,⟨(R u92 Z1393 92),Z5687,(R u92 Z1393 92),(R u92 Z1393 92)⟩,⟨(R u43 Z2217 43),Z7159,(R u43 Z2217 43),(R u43 Z2217 43)⟩,Z3220⟩,⟨⟨Z679,Z5040,Z679,Z679⟩,⟨Z1580,Z6222,Z1580,Z1580⟩,⟨(R u112 (R (R Z2483 u80 80) u111 111) 112),(R Z7435 u94 94),(R u112 (R (R Z2483 u80 80) u111 111) 112),(R u112 (R (R Z2483 u80 80) u111 111) 112)⟩,Z3524⟩⟩,⟨⟨⟨(R u1 Z91 1),Z3877,(R u1 Z91 1),(R u1 Z91 1)⟩,⟨(R u22 Z1106 22),Z5262,(R u22 Z1106 22),(R u22 Z1106 22)⟩,⟨Z1858,(R Z6852 u94 94),Z1858,Z1858⟩,⟨(R Z2781 u120 120),(R Z7653 u94 94),(R Z2781 u120 120),(R Z2781 u120 120)⟩⟩,⟨⟨Z324,Z4749,Z324,Z324⟩,⟨(R (R Z1251 u86 86) u120 120),(R (R Z5548 u60 60) u124 124),(R (R Z1251 u86 86) u120 120),(R (R Z1251 u86 86) u120 120)⟩,⟨Z2038,Z6978,Z2038,Z2038⟩,⟨(R Z2994 u124 124),Z7843,(R Z2994 u124 124),(R Z2994 u124 124)⟩⟩,⟨⟨Z478,(R Z4915 u78 78),Z478,Z478⟩,⟨Z1466,(R (R Z5740 u60 60) u124 124),Z1466,Z1466⟩,⟨Z2242,Z7226,Z2242,Z2242⟩,(R Z3263 u111 111)⟩,⟨⟨(R u16 Z779 16),(R (R Z5075 u78 78) u84 84),(R u16 Z779 16),(R u16 Z779 16)⟩,⟨Z1600,(R Z6497 u94 94),Z1600,Z1600⟩,⟨(R u113 Z2515 113),Z7478,(R u113 Z2515 113),(R u113 Z2515 113)⟩,Z3594⟩⟩,⟨⟨⟨Z162,Z4070,Z162,Z162⟩,⟨Z1160,(R (R Z5310 u60 60) u124 124),Z1160,Z1160⟩,⟨Z1886,Z6886,Z1886,Z1886⟩,⟨Z2830,Z7681,Z2830,Z2830⟩⟩,⟨⟨Z348,Z4782,Z348,Z348⟩,⟨Z1306,(R (R Z5584 u60 60) u124 124),Z1306,Z1306⟩,⟨Z2076,Z7014,Z2076,Z2076⟩,(R u109 Z3134 109)⟩,⟨⟨(R u43 Z522 43),(R Z4950 u84 84),(R u43 Z522 43),(R u43 Z522 43)⟩,⟨(R Z1515 u94 94),(R (R Z5804 u60 60) u124 124),(R Z1515 u94 94),(R Z1515 u94 94)⟩,⟨(R u45 Z2312 45),Z7280,(R u45 Z2312 45),(R u45 Z2312 45)⟩,Z3326⟩,⟨⟨(R u113 (R u65 Z876 65) 113),(R Z5127 u78 78),(R u113 (R u65 Z876 65) 113),(R u113 (R u65 Z876 65) 113)⟩,⟨Z1616,Z6694,Z1616,Z1616⟩,⟨(R u113 Z2553 113),(R Z7533 u94 94),(R u113 Z2553 113),(R u113 Z2553 113)⟩,Z3654⟩⟩⟩,⟨⟨⟨⟨(R u65 Z29 65),Z3721,(R u65 Z29 65),(R u65 Z29 65)⟩,⟨Z993,(R Z5177 u78 78),Z993,Z993⟩,⟨Z1742,(R Z6784 u94 94),Z1742,Z1742⟩,⟨(R u56 Z2647 56),(R Z7579 u94 94),(R u56 Z2647 56),(R u56 Z2647 56)⟩⟩,⟨⟨(R u65 Z233 65),(R (R Z4460 u60 60) u124 124),(R u65 Z233 65),(R u65 Z233 65)⟩,⟨Z1186,(R Z5388 u84 84),Z1186,Z1186⟩,⟨Z1969,Z6935,Z1969,Z1969⟩,⟨(R u56 Z2852 56),(R Z7779 u94 94),(R u56 Z2852 56),(R u56 Z2852 56)⟩⟩,⟨⟨(R u16 Z373 16),Z4842,(R u16 Z373 16),(R u16 Z373 16)⟩,⟨Z1353,(R (R Z5635 u60 60) u124 124),Z1353,Z1353⟩,⟨Z2176,Z7078,Z2176,Z2176⟩,Z3186⟩,⟨⟨Z618,Z5010,Z618,Z618⟩,⟨(R u22 Z1536 22),Z6030,(R u22 Z1536 22),(R u22 Z1536 22)⟩,⟨(R u112 (R u109 Z2357 109) 112),Z7420,(R u112 (R u109 Z2357 109) 112),(R u112 (R u109 Z2357 109) 112)⟩,Z3465⟩⟩,⟨⟨⟨(R u65 Z62 65),Z3830,(R u65 Z62 65),(R u65 Z62 65)⟩,⟨(R Z1093 u86 86),Z5225,(R Z1093 u86 86),(R Z1093 u86 86)⟩,⟨(R u43 Z1789 43),Z6814,(R u43 Z1789 43),(R u43 Z1789 43)⟩,⟨(R u113 Z2720 113),Z7610,(R u113 Z2720 113),(R u113 Z2720 113)⟩⟩,⟨⟨(R (R Z297 u78 78) u86 86),(R (R Z4722 u60 60) u124 124),(R (R Z297 u78 78) u86 86),(R (R Z297 u78 78) u86 86)⟩,⟨(R u56 Z1208 56),Z5526,(R u56 Z1208 56),(R u56 Z1208 56)⟩,⟨Z1994,Z6963,Z1994,Z1994⟩,⟨(R u113 Z2928 113),Z7797,(R u113 Z2928 113),(R u113 Z2928 113)⟩⟩,⟨⟨Z406,Z4881,Z406,Z406⟩,⟨Z1403,(R (R Z5706 u60 60) u124 124),Z1403,Z1403⟩,⟨(R u43 Z2225 43),Z7190,(R u43 Z2225 43),(R u43 Z2225 43)⟩,Z3236⟩,⟨⟨Z688,(R (R Z5054 u60 60) u124 124),Z688,Z688⟩,⟨Z1584,Z6334,Z1584,Z1584⟩,⟨(R u49 Z2490 49),(R Z7454 u94 94),(R u49 Z2490 49),(R u49 Z2490 49)⟩,Z3553⟩⟩,⟨⟨⟨(R u65 Z117 65),Z3881,(R u65 Z117 65),(R u65 Z117 65)⟩,⟨(R u22 Z1110 22),Z5268,(R u22 Z1110 22),(R u22 Z1110 22)⟩,⟨Z1866,Z6859,Z1866,Z1866⟩,⟨(R Z2785 u86 86),(R Z7657 u94 94),(R Z2785 u86 86),(R Z2785 u86 86)⟩⟩,⟨⟨Z331,(R Z4757 u78 78),Z331,Z331⟩,⟨Z1255,Z5558,Z1255,Z1255⟩,⟨(R Z2046 u111 111),(R Z6983 u94 94),(R Z2046 u111 111),(R Z2046 u111 111)⟩,⟨(R Z2998 u124 124),Z7848,(R Z2998 u124 124),(R Z2998 u124 124)⟩⟩,⟨⟨Z488,(R Z4921 u84 84),Z488,Z488⟩,⟨Z1472,(R (R Z5751 u60 60) u124 124),Z1472,Z1472⟩,⟨(R u112 (R u107 Z2269 107) 112),Z7234,(R u112 (R u107 Z2269 107) 112),(R u112 (R u107 Z2269 107) 112)⟩,(R u56 Z3273 56)⟩,⟨⟨(R u16 Z785 16),(R (R (R (R Z5085 u60 60) u78 78) u84 84) u124 124),(R u16 Z785 16),(R u16 Z785 16)⟩,⟨Z1604,(R Z6570 u94 94),Z1604,Z1604⟩,⟨(R u113 Z2519 113),Z7483,(R u113 Z2519 113),(R u113 Z2519 113)⟩,Z3609⟩⟩,⟨⟨⟨Z180,(R Z4124 u78 78),Z180,Z180⟩,⟨Z1165,(R Z5338 u84 84),Z1165,Z1165⟩,⟨Z1890,Z6896,Z1890,Z1890⟩,⟨(R Z2834 u120 120),(R Z7698 u94 94),(R Z2834 u120 120),(R Z2834 u120 120)⟩⟩,⟨⟨Z353,(R Z4793 u84 84),Z353,Z353⟩,⟨Z1314,Z5591,Z1314,Z1314⟩,⟨Z2082,Z7022,Z2082,Z2082⟩,(R u109 Z3143 109)⟩,⟨⟨(R u107 Z547 107),Z4968,(R u107 Z547 107),(R u107 Z547 107)⟩,⟨Z1520,(R (R Z5820 u60 60) u124 124),Z1520,Z1520⟩,⟨(R u109 Z2317 109),Z7289,(R u109 Z2317 109),(R u109 Z2317 109)⟩,Z3357⟩,⟨⟨Z929,(R Z5138 u78 78),Z929,Z929⟩,⟨Z1625,Z6719,Z1625,Z1625⟩,⟨(R u113 Z2557 113),(R Z7537 u94 94),(R u113 Z2557 113),(R u113 Z2557 113)⟩,Z3674⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z18 1),Z3683,(R u1 Z18 1),(R u1 Z18 1)⟩,⟨Z941,(R Z5147 u78 78),Z941,Z941⟩,⟨(R Z1647 u28 28),Z6729,(R Z1647 u28 28),(R Z1647 u28 28)⟩,⟨(R u49 Z2579 49),Z7557,(R u49 Z2579 49),(R u49 Z2579 49)⟩⟩,⟨⟨(R Z190 u84 84),(R (R (R Z4180 u60 60) u78 78) u124 124),(R Z190 u84 84),(R Z190 u84 84)⟩,⟨Z1173,(R Z5361 u84 84),Z1173,Z1173⟩,⟨Z1939,Z6905,Z1939,Z1939⟩,⟨(R u56 Z2841 56),Z7708,(R u56 Z2841 56),(R u56 Z2841 56)⟩⟩,⟨⟨(R u16 Z358 16),Z4816,(R u16 Z358 16),(R u16 Z358 16)⟩,⟨Z1325,Z5606,Z1325,Z1325⟩,⟨(R u112 Z2093 112),Z7030,(R u112 Z2093 112),(R u112 Z2093 112)⟩,Z3153⟩,⟨⟨(R u107 Z557 107),Z4981,(R u107 Z557 107),(R u107 Z557 107)⟩,⟨Z1525,Z5842,Z1525,Z1525⟩,⟨(R u109 Z2326 109),Z7405,(R u109 Z2326 109),(R u109 Z2326 109)⟩,Z3384⟩⟩,⟨⟨⟨Z35,Z3739,Z35,Z35⟩,⟨Z1002,(R Z5197 u84 84),Z1002,Z1002⟩,⟨Z1768,Z6792,Z1768,Z1768⟩,⟨(R (R (R Z2679 u84 84) u120 120) u124 124),(R Z7597 u94 94),(R (R (R Z2679 u84 84) u120 120) u124 124),(R (R (R Z2679 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u22 Z261 22),Z4550,(R u22 Z261 22),(R u22 Z261 22)⟩,⟨Z1193,(R (R (R Z5400 u60 60) u84 84) u124 124),Z1193,Z1193⟩,⟨Z1981,Z6942,Z1981,Z1981⟩,⟨(R u56 Z2858 56),(R Z7785 u94 94),(R u56 Z2858 56),(R u56 Z2858 56)⟩⟩,⟨⟨Z386,Z4852,Z386,Z386⟩,⟨(R Z1382 u28 28),Z5657,(R Z1382 u28 28),(R Z1382 u28 28)⟩,⟨Z2202,Z7103,Z2202,Z2202⟩,Z3205⟩,⟨⟨(R u109 Z659 109),Z5023,(R u109 Z659 109),(R u109 Z659 109)⟩,⟨Z1573,Z6089,Z1573,Z1573⟩,⟨(R u45 (R u43 Z2393 43) 45),Z7427,(R u45 (R u43 Z2393 43) 45),(R u45 (R u43 Z2393 43) 45)⟩,Z3498⟩⟩,⟨⟨⟨(R u65 Z67 65),Z3861,(R u65 Z67 65),(R u65 Z67 65)⟩,⟨(R u22 Z1099 22),Z5237,(R u22 Z1099 22),(R u22 Z1099 22)⟩,⟨(R u107 Z1828 107),Z6823,(R u107 Z1828 107),(R u107 Z1828 107)⟩,⟨(R u56 (R u22 Z2747 22) 56),Z7625,(R u56 (R u22 Z2747 22) 56),(R u56 (R u22 Z2747 22) 56)⟩⟩,⟨⟨Z309,(R Z4735 u84 84),Z309,Z309⟩,⟨(R u56 (R u22 Z1217 22) 56),Z5534,(R u56 (R u22 Z1217 22) 56),(R u56 (R u22 Z1217 22) 56)⟩,⟨Z2018,Z6968,Z2018,Z2018⟩,⟨Z2965,Z7823,Z2965,Z2965⟩⟩,⟨⟨(R u65 Z446 65),(R (R Z4902 u60 60) u124 124),(R u65 Z446 65),(R u65 Z446 65)⟩,⟨(R u92 Z1445 92),(R (R Z5722 u60 60) u124 124),(R u92 Z1445 92),(R u92 Z1445 92)⟩,⟨(R u107 Z2232 107),Z7203,(R u107 Z2232 107),(R u107 Z2232 107)⟩,Z3242⟩,⟨⟨Z764,(R Z5064 u78 78),Z764,Z764⟩,⟨Z1589,(R Z6414 u94 94),Z1589,Z1589⟩,⟨(R u113 Z2508 113),(R Z7459 u94 94),(R u113 Z2508 113),(R u113 Z2508 113)⟩,Z3566⟩⟩,⟨⟨⟨(R u65 Z130 65),(R Z3980 u78 78),(R u65 Z130 65),(R u65 Z130 65)⟩,⟨(R u22 Z1115 22),(R (R Z5282 u60 60) u124 124),(R u22 Z1115 22),(R u22 Z1115 22)⟩,⟨Z1876,Z6872,Z1876,Z1876⟩,⟨(R u56 Z2795 56),Z7664,(R u56 Z2795 56),(R u56 Z2795 56)⟩⟩,⟨⟨Z340,(R Z4767 u78 78),Z340,Z340⟩,⟨Z1286,Z5566,Z1286,Z1286⟩,⟨(R u56 Z2052 56),(R Z7005 u94 94),(R u56 Z2052 56),(R u56 Z2052 56)⟩,(R u107 Z3042 107)⟩,⟨⟨Z505,(R (R Z4934 u60 60) u124 124),Z505,Z505⟩,⟨Z1504,(R (R Z5776 u60 60) u124 124),Z1504,Z1504⟩,⟨(R u107 Z2277 107),(R Z7257 u94 94),(R u107 Z2277 107),(R u107 Z2277 107)⟩,(R u112 Z3306 112)⟩,⟨⟨(R u49 (R u1 Z840 1) 49),(R Z5108 u78 78),(R u49 (R u1 Z840 1) 49),(R u49 (R u1 Z840 1) 49)⟩,⟨Z1609,(R Z6593 u94 94),Z1609,Z1609⟩,⟨(R u49 Z2530 49),Z7490,(R u49 Z2530 49),(R u49 Z2530 49)⟩,Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨(R Z983 u84 84),(R Z5156 u78 78),(R Z983 u84 84),(R Z983 u84 84)⟩,⟨(R u92 Z1669 92),Z6744,(R u92 Z1669 92),(R u92 Z1669 92)⟩,⟨(R u113 Z2605 113),Z7570,(R u113 Z2605 113),(R u113 Z2605 113)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z4244 u60 60) u124 124),(R u1 Z195 1),(R u1 Z195 1)⟩,⟨Z1178,(R (R (R Z5370 u60 60) u84 84) u124 124),Z1178,Z1178⟩,⟨Z1956,Z6910,Z1956,Z1956⟩,⟨(R u56 Z2845 56),(R Z7771 u94 94),(R u56 Z2845 56),(R u56 Z2845 56)⟩⟩,⟨⟨Z363,Z4830,Z363,Z363⟩,⟨(R u92 Z1335 92),Z5611,(R u92 Z1335 92),(R u92 Z1335 92)⟩,⟨(R u45 (R u43 Z2115 43) 45),Z7036,(R u45 (R u43 Z2115 43) 45),(R u45 (R u43 Z2115 43) 45)⟩,Z3173⟩,⟨⟨(R u16 Z576 16),Z4989,(R u16 Z576 16),(R u16 Z576 16)⟩,⟨Z1529,(R (R Z5860 u60 60) u124 124),Z1529,Z1529⟩,⟨(R u45 Z2334 45),Z7411,(R u45 Z2334 45),(R u45 Z2334 45)⟩,Z3418⟩⟩,⟨⟨⟨(R u1 Z39 1),Z3769,(R u1 Z39 1),(R u1 Z39 1)⟩,⟨(R u22 Z1044 22),(R Z5201 u84 84),(R u22 Z1044 22),(R u22 Z1044 22)⟩,⟨Z1775,Z6801,Z1775,Z1775⟩,⟨(R u49 Z2694 49),(R Z7601 u94 94),(R u49 Z2694 49),(R u49 Z2694 49)⟩⟩,⟨⟨(R u22 Z267 22),(R (R Z4612 u60 60) u124 124),(R u22 Z267 22),(R u22 Z267 22)⟩,⟨Z1198,(R (R (R Z5415 u60 60) u84 84) u124 124),Z1198,Z1198⟩,⟨Z1987,Z6947,Z1987,Z1987⟩,⟨(R u56 Z2863 56),(R Z7789 u94 94),(R u56 Z2863 56),(R u56 Z2863 56)⟩⟩,⟨⟨Z395,Z4861,Z395,Z395⟩,⟨(R u92 Z1389 92),(R (R Z5684 u60 60) u124 124),(R u92 Z1389 92),(R u92 Z1389 92)⟩,⟨Z2206,(R Z7139 u94 94),Z2206,Z2206⟩,(R Z3209 u94 94)⟩,⟨⟨(R Z665 u78 78),Z5034,(R Z665 u78 78),(R Z665 u78 78)⟩,⟨Z1577,(R Z6198 u94 94),Z1577,Z1577⟩,⟨(R u112 Z2475 112),Z7431,(R u112 Z2475 112),(R u112 Z2475 112)⟩,Z3505⟩⟩,⟨⟨⟨(R u65 Z71 65),Z3874,(R u65 Z71 65),(R u65 Z71 65)⟩,⟨(R u22 Z1103 22),Z5245,(R u22 Z1103 22),(R u22 Z1103 22)⟩,⟨Z1850,Z6833,Z1850,Z1850⟩,⟨(R u22 Z2754 22),Z7632,(R u22 Z2754 22),(R u22 Z2754 22)⟩⟩,⟨⟨Z320,Z4743,Z320,Z320⟩,⟨Z1235,Z5540,Z1235,Z1235⟩,⟨Z2029,Z6975,Z2029,Z2029⟩,⟨Z2991,Z7837,Z2991,Z2991⟩⟩,⟨⟨Z471,(R Z4910 u78 78),Z471,Z471⟩,⟨(R (R u92 (R Z1463 u84 84) 92) u124 124),Z5731,(R (R u92 (R Z1463 u84 84) 92) u124 124),(R (R u92 (R Z1463 u84 84) 92) u124 124)⟩,⟨(R u107 Z2239 107),(R Z7218 u94 94),(R u107 Z2239 107),(R u107 Z2239 107)⟩,(R Z3260 u111 111)⟩,⟨⟨(R (R Z775 u80 80) u111 111),(R (R (R Z5070 u60 60) u78 78) u124 124),(R (R Z775 u80 80) u111 111),(R (R Z775 u80 80) u111 111)⟩,⟨Z1593,Z6442,Z1593,Z1593⟩,⟨(R u113 Z2512 113),Z7474,(R u113 Z2512 113),(R u113 Z2512 113)⟩,Z3589⟩⟩,⟨⟨⟨Z159,(R (R Z4038 u60 60) u124 124),Z159,Z159⟩,⟨Z1155,(R (R Z5295 u60 60) u124 124),Z1155,Z1155⟩,⟨Z1882,Z6879,Z1882,Z1882⟩,⟨Z2827,Z7676,Z2827,Z2827⟩⟩,⟨⟨Z344,Z4772,Z344,Z344⟩,⟨Z1302,(R (R Z5574 u60 60) u124 124),Z1302,Z1302⟩,⟨(R u56 Z2061 56),Z7009,(R u56 Z2061 56),(R u56 Z2061 56)⟩,(R u45 Z3108 45)⟩,⟨⟨Z509,(R Z4941 u84 84),Z509,Z509⟩,⟨Z1510,Z5796,Z1510,Z1510⟩,⟨(R u45 Z2309 45),(R Z7263 u94 94),(R u45 Z2309 45),(R u45 Z2309 45)⟩,Z3319⟩,⟨⟨(R u113 (R u65 Z866 65) 113),(R Z5116 u78 78),(R u113 (R u65 Z866 65) 113),(R u113 (R u65 Z866 65) 113)⟩,⟨Z1613,(R Z6598 u94 94),Z1613,Z1613⟩,⟨(R u113 Z2550 113),Z7504,(R u113 Z2550 113),(R u113 Z2550 113)⟩,Z3635⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3713,(R u65 Z26 65),(R u65 Z26 65)⟩,⟨Z988,(R Z5170 u78 78),Z988,Z988⟩,⟨(R u113 (R u65 Z1720 65) 113),Z6779,(R u113 (R u65 Z1720 65) 113),(R u113 (R u65 Z1720 65) 113)⟩,⟨(R u113 Z2617 113),Z7574,(R u113 Z2617 113),(R u113 Z2617 113)⟩⟩,⟨⟨(R u65 Z226 65),(R (R (R Z4304 u60 60) u84 84) u124 124),(R u65 Z226 65),(R u65 Z226 65)⟩,⟨Z1183,(R Z5381 u84 84),Z1183,Z1183⟩,⟨Z1966,Z6916,Z1966,Z1966⟩,⟨(R u56 Z2849 56),(R Z7775 u94 94),(R u56 Z2849 56),(R u56 Z2849 56)⟩⟩,⟨⟨(R u16 Z370 16),Z4837,(R u16 Z370 16),(R u16 Z370 16)⟩,⟨(R u92 Z1347 92),Z5623,(R u92 Z1347 92),(R u92 Z1347 92)⟩,⟨(R u109 (R u107 Z2141 107) 109),Z7070,(R u109 (R u107 Z2141 107) 109),(R u109 (R u107 Z2141 107) 109)⟩,Z3181⟩,⟨⟨(R u92 Z607 92),Z5000,(R u92 Z607 92),(R u92 Z607 92)⟩,⟨(R u22 Z1533 22),Z5978,(R u22 Z1533 22),(R u22 Z1533 22)⟩,⟨(R u45 Z2338 45),Z7417,(R u45 Z2338 45),(R u45 Z2338 45)⟩,Z3458⟩⟩,⟨⟨⟨(R u1 Z43 1),Z3827,(R u1 Z43 1),(R u1 Z43 1)⟩,⟨(R Z1089 u86 86),Z5222,(R Z1089 u86 86),(R Z1089 u86 86)⟩,⟨Z1781,(R Z6809 u94 94),Z1781,Z1781⟩,⟨(R u113 Z2714 113),Z7605,(R u113 Z2714 113),(R u113 Z2714 113)⟩⟩,⟨⟨(R (R Z294 u78 78) u86 86),(R (R Z4684 u60 60) u124 124),(R (R Z294 u78 78) u86 86),(R (R Z294 u78 78) u86 86)⟩,⟨(R u22 Z1202 22),Z5521,(R u22 Z1202 22),(R u22 Z1202 22)⟩,⟨Z1991,Z6959,Z1991,Z1991⟩,⟨(R u49 Z2902 49),(R Z7793 u94 94),(R u49 Z2902 49),(R u49 Z2902 49)⟩⟩,⟨⟨(R Z403 u80 80),(R (R Z4873 u60 60) u124 124),(R Z403 u80 80),(R Z403 u80 80)⟩,⟨(R u92 Z1394 92),(R (R Z5690 u60 60) u124 124),(R u92 Z1394 92),(R u92 Z1394 92)⟩,⟨(R u43 Z2222 43),Z7160,(R u43 Z2222 43),(R u43 Z2222 43)⟩,Z3232⟩,⟨⟨(R u16 Z682 16),(R (R Z5044 u60 60) u124 124),(R u16 Z682 16),(R u16 Z682 16)⟩,⟨Z1581,Z6298,Z1581,Z1581⟩,⟨(R u112 (R (R Z2484 u80 80) u111 111) 112),Z7442,(R u112 (R (R Z2484 u80 80) u111 111) 112),(R u112 (R (R Z2484 u80 80) u111 111) 112)⟩,Z3536⟩⟩,⟨⟨⟨(R u1 Z100 1),Z3878,(R u1 Z100 1),(R u1 Z100 1)⟩,⟨(R u22 Z1107 22),(R (R Z5265 u60 60) u124 124),(R u22 Z1107 22),(R u22 Z1107 22)⟩,⟨Z1859,(R Z6854 u94 94),Z1859,Z1859⟩,⟨(R (R Z2782 u86 86) u120 120),(R Z7654 u94 94),(R (R Z2782 u86 86) u120 120),(R (R Z2782 u86 86) u120 120)⟩⟩,⟨⟨Z325,(R Z4751 u78 78),Z325,Z325⟩,⟨(R (R Z1252 u84 84) u120 120),Z5553,(R (R Z1252 u84 84) u120 120),(R (R Z1252 u84 84) u120 120)⟩,⟨Z2041,Z6979,Z2041,Z2041⟩,⟨(R Z2995 u124 124),Z7844,(R Z2995 u124 124),(R Z2995 u124 124)⟩⟩,⟨⟨Z481,(R (R (R Z4918 u60 60) u78 78) u124 124),Z481,Z481⟩,⟨Z1467,Z5741,Z1467,Z1467⟩,⟨(R u43 Z2244 43),(R Z7229 u94 94),(R u43 Z2244 43),(R u43 Z2244 43)⟩,Z3264⟩,⟨⟨(R u16 Z780 16),(R (R Z5078 u78 78) u84 84),(R u16 Z780 16),(R u16 Z780 16)⟩,⟨Z1601,(R Z6498 u94 94),Z1601,Z1601⟩,⟨(R u113 Z2516 113),Z7479,(R u113 Z2516 113),(R u113 Z2516 113)⟩,Z3595⟩⟩,⟨⟨⟨Z164,Z4078,Z164,Z164⟩,⟨Z1161,(R (R Z5311 u60 60) u124 124),Z1161,Z1161⟩,⟨Z1887,Z6888,Z1887,Z1887⟩,⟨Z2831,Z7683,Z2831,Z2831⟩⟩,⟨⟨Z349,Z4783,Z349,Z349⟩,⟨Z1307,(R (R Z5585 u60 60) u124 124),Z1307,Z1307⟩,⟨(R u112 Z2077 112),Z7018,(R u112 Z2077 112),(R u112 Z2077 112)⟩,(R u109 Z3137 109)⟩,⟨⟨(R u43 Z531 43),(R Z4951 u84 84),(R u43 Z531 43),(R u43 Z531 43)⟩,⟨(R Z1516 u94 94),Z5806,(R Z1516 u94 94),(R Z1516 u94 94)⟩,⟨(R u109 Z2314 109),Z7285,(R u109 Z2314 109),(R u109 Z2314 109)⟩,Z3337⟩,⟨⟨Z883,(R Z5128 u78 78),Z883,Z883⟩,⟨Z1617,Z6705,Z1617,Z1617⟩,⟨(R u113 Z2554 113),(R Z7534 u94 94),(R u113 Z2554 113),(R u113 Z2554 113)⟩,Z3656⟩⟩⟩,⟨⟨⟨⟨(R u65 Z30 65),Z3722,(R u65 Z30 65),(R u65 Z30 65)⟩,⟨Z995,(R (R (R Z5180 u60 60) u78 78) u124 124),Z995,Z995⟩,⟨Z1743,Z6787,Z1743,Z1743⟩,⟨(R (R Z2675 u120 120) u124 124),Z7581,(R (R Z2675 u120 120) u124 124),(R (R Z2675 u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z237 65),Z4470,(R u65 Z237 65),(R u65 Z237 65)⟩,⟨Z1187,(R Z5389 u84 84),Z1187,Z1187⟩,⟨Z1972,(R Z6937 u94 94),Z1972,Z1972⟩,⟨(R u56 Z2853 56),(R Z7781 u94 94),(R u56 Z2853 56),(R u56 Z2853 56)⟩⟩,⟨⟨Z380,(R (R Z4846 u60 60) u124 124),Z380,Z380⟩,⟨(R Z1358 u94 94),Z5636,(R Z1358 u94 94),(R Z1358 u94 94)⟩,⟨Z2177,Z7079,Z2177,Z2177⟩,Z3189⟩,⟨⟨(R u45 Z622 45),Z5011,(R u45 Z622 45),(R u45 Z622 45)⟩,⟨(R u22 Z1537 22),Z6042,(R u22 Z1537 22),(R u22 Z1537 22)⟩,⟨(R u112 (R u109 Z2358 109) 112),Z7422,(R u112 (R u109 Z2358 109) 112),(R u112 (R u109 Z2358 109) 112)⟩,Z3488⟩⟩,⟨⟨⟨(R u65 Z63 65),Z3831,(R u65 Z63 65),(R u65 Z63 65)⟩,⟨Z1094,(R (R Z5232 u60 60) u124 124),Z1094,Z1094⟩,⟨(R u107 Z1815 107),Z6816,(R u107 Z1815 107),(R u107 Z1815 107)⟩,⟨(R u113 Z2725 113),Z7617,(R u113 Z2725 113),(R u113 Z2725 113)⟩⟩,⟨⟨(R (R Z298 u78 78) u86 86),(R (R Z4724 u60 60) u124 124),(R (R Z298 u78 78) u86 86),(R (R Z298 u78 78) u86 86)⟩,⟨(R u56 Z1210 56),(R (R Z5529 u60 60) u124 124),(R u56 Z1210 56),(R u56 Z1210 56)⟩,⟨Z1995,Z6964,Z1995,Z1995⟩,⟨(R u113 Z2934 113),Z7804,(R u113 Z2934 113),(R u113 Z2934 113)⟩⟩,⟨⟨(R u1 Z414 1),Z4882,(R u1 Z414 1),(R u1 Z414 1)⟩,⟨Z1404,(R (R Z5714 u60 60) u124 124),Z1404,Z1404⟩,⟨(R u107 Z2226 107),Z7191,(R u107 Z2226 107),(R u107 Z2226 107)⟩,Z3237⟩,⟨⟨Z696,(R (R Z5055 u60 60) u124 124),Z696,Z696⟩,⟨Z1585,Z6346,Z1585,Z1585⟩,⟨(R u49 Z2495 49),(R Z7455 u94 94),(R u49 Z2495 49),(R u49 Z2495 49)⟩,Z3555⟩⟩,⟨⟨⟨(R u65 Z118 65),Z3882,(R u65 Z118 65),(R u65 Z118 65)⟩,⟨(R u22 Z1111 22),Z5270,(R u22 Z1111 22),(R u22 Z1111 22)⟩,⟨Z1867,Z6863,Z1867,Z1867⟩,⟨(R (R Z2786 u86 86) u120 120),(R Z7658 u94 94),(R (R Z2786 u86 86) u120 120),(R (R Z2786 u86 86) u120 120)⟩⟩,⟨⟨Z333,(R Z4758 u78 78),Z333,Z333⟩,⟨Z1276,Z5559,Z1276,Z1276⟩,⟨(R Z2047 u111 111),(R Z7001 u94 94),(R Z2047 u111 111),(R Z2047 u111 111)⟩,⟨Z2999,Z7849,Z2999,Z2999⟩⟩,⟨⟨Z489,Z4923,Z489,Z489⟩,⟨Z1477,(R (R Z5758 u60 60) u124 124),Z1477,Z1477⟩,⟨(R u107 Z2270 107),Z7236,(R u107 Z2270 107),(R u107 Z2270 107)⟩,(R u56 Z3279 56)⟩,⟨⟨(R u16 Z788 16),(R (R Z5087 u78 78) u84 84),(R u16 Z788 16),(R u16 Z788 16)⟩,⟨Z1605,(R Z6574 u94 94),Z1605,Z1605⟩,⟨(R u113 Z2521 113),Z7485,(R u113 Z2521 113),(R u113 Z2521 113)⟩,Z3613⟩⟩,⟨⟨⟨Z182,(R Z4146 u78 78),Z182,Z182⟩,⟨Z1166,(R Z5342 u84 84),Z1166,Z1166⟩,⟨(R u45 Z1892 45),Z6897,(R u45 Z1892 45),(R u45 Z1892 45)⟩,⟨(R Z2835 u120 120),(R Z7701 u94 94),(R Z2835 u120 120),(R Z2835 u120 120)⟩⟩,⟨⟨Z354,(R (R (R Z4796 u60 60) u84 84) u124 124),Z354,Z354⟩,⟨Z1315,(R (R Z5595 u60 60) u124 124),Z1315,Z1315⟩,⟨(R u112 Z2084 112),Z7023,(R u112 Z2084 112),(R u112 Z2084 112)⟩,(R u109 Z3145 109)⟩,⟨⟨(R u107 Z548 107),(R (R Z4976 u60 60) u124 124),(R u107 Z548 107),(R u107 Z548 107)⟩,⟨(R u22 Z1521 22),(R (R Z5825 u60 60) u124 124),(R u22 Z1521 22),(R u22 Z1521 22)⟩,⟨(R u109 Z2322 109),Z7292,(R u109 Z2322 109),(R u109 Z2322 109)⟩,Z3359⟩,⟨⟨(R (R Z930 u84 84) u86 86),(R Z5140 u78 78),(R (R Z930 u84 84) u86 86),(R (R Z930 u84 84) u86 86)⟩,⟨(R u16 Z1628 16),(R Z6722 u94 94),(R u16 Z1628 16),(R u16 Z1628 16)⟩,⟨(R u113 Z2558 113),(R Z7538 u94 94),(R u113 Z2558 113),(R u113 Z2558 113)⟩,Z3675⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z19 65),Z3684,(R u65 Z19 65),(R u65 Z19 65)⟩,⟨Z957,(R Z5149 u78 78),Z957,Z957⟩,⟨(R u92 Z1656 92),Z6730,(R u92 Z1656 92),(R u92 Z1656 92)⟩,⟨(R u49 Z2588 49),Z7558,(R u49 Z2588 49),(R u49 Z2588 49)⟩⟩,⟨⟨(R Z191 u84 84),(R Z4188 u78 78),(R Z191 u84 84),(R Z191 u84 84)⟩,⟨Z1175,(R Z5363 u84 84),Z1175,Z1175⟩,⟨Z1943,Z6906,Z1943,Z1943⟩,⟨(R u56 Z2842 56),Z7732,(R u56 Z2842 56),(R u56 Z2842 56)⟩⟩,⟨⟨Z359,(R (R Z4823 u60 60) u124 124),Z359,Z359⟩,⟨Z1326,Z5608,Z1326,Z1326⟩,⟨(R Z2098 u120 120),Z7031,(R Z2098 u120 120),(R Z2098 u120 120)⟩,Z3158⟩,⟨⟨(R u107 Z558 107),Z4982,(R u107 Z558 107),(R u107 Z558 107)⟩,⟨Z1526,(R (R Z5850 u60 60) u124 124),Z1526,Z1526⟩,⟨(R u109 Z2327 109),Z7406,(R u109 Z2327 109),(R u109 Z2327 109)⟩,Z3385⟩⟩,⟨⟨⟨(R u1 Z36 1),Z3756,(R u1 Z36 1),(R u1 Z36 1)⟩,⟨Z1005,(R Z5198 u84 84),Z1005,Z1005⟩,⟨Z1771,Z6794,Z1771,Z1771⟩,⟨(R (R (R Z2680 u84 84) u120 120) u124 124),(R Z7598 u94 94),(R (R (R Z2680 u84 84) u120 120) u124 124),(R (R (R Z2680 u84 84) u120 120) u124 124)⟩⟩,⟨⟨Z262,(R (R Z4578 u60 60) u124 124),Z262,Z262⟩,⟨Z1194,(R Z5402 u84 84),Z1194,Z1194⟩,⟨Z1982,Z6943,Z1982,Z1982⟩,⟨(R u56 Z2859 56),(R Z7786 u94 94),(R u56 Z2859 56),(R u56 Z2859 56)⟩⟩,⟨⟨Z389,(R (R Z4856 u60 60) u124 124),Z389,Z389⟩,⟨(R Z1383 u28 28),(R (R Z5660 u60 60) u124 124),(R Z1383 u28 28),(R Z1383 u28 28)⟩,⟨Z2203,Z7104,Z2203,Z2203⟩,(R Z3206 u94 94)⟩,⟨⟨(R u109 Z660 109),(R (R Z5026 u60 60) u124 124),(R u109 Z660 109),(R u109 Z660 109)⟩,⟨Z1574,Z6102,Z1574,Z1574⟩,⟨(R u45 (R u43 Z2394 43) 45),Z7428,(R u45 (R u43 Z2394 43) 45),(R u45 (R u43 Z2394 43) 45)⟩,Z3500⟩⟩,⟨⟨⟨(R u65 Z68 65),Z3866,(R u65 Z68 65),(R u65 Z68 65)⟩,⟨(R u22 Z1100 22),Z5239,(R u22 Z1100 22),(R u22 Z1100 22)⟩,⟨Z1833,Z6824,Z1833,Z1833⟩,⟨(R u56 Z2748 56),Z7626,(R u56 Z2748 56),(R u56 Z2748 56)⟩⟩,⟨⟨Z310,Z4738,Z310,Z310⟩,⟨(R u56 Z1219 56),Z5535,(R u56 Z1219 56),(R u56 Z1219 56)⟩,⟨Z2020,Z6969,Z2020,Z2020⟩,⟨Z2971,Z7827,Z2971,Z2971⟩⟩,⟨⟨(R u65 Z449 65),Z4903,(R u65 Z449 65),(R u65 Z449 65)⟩,⟨(R u92 Z1451 92),Z5724,(R u92 Z1451 92),(R u92 Z1451 92)⟩,⟨(R u107 Z2233 107),(R Z7206 u94 94),(R u107 Z2233 107),(R u107 Z2233 107)⟩,Z3246⟩,⟨⟨(R (R Z772 u80 80) u111 111),(R Z5065 u78 78),(R (R Z772 u80 80) u111 111),(R (R Z772 u80 80) u111 111)⟩,⟨Z1590,Z6422,Z1590,Z1590⟩,⟨(R u113 Z2509 113),(R Z7460 u94 94),(R u113 Z2509 113),(R u113 Z2509 113)⟩,Z3569⟩⟩,⟨⟨⟨Z139,Z4006,Z139,Z139⟩,⟨Z1148,(R (R Z5289 u60 60) u124 124),Z1148,Z1148⟩,⟨Z1877,Z6874,Z1877,Z1877⟩,⟨(R u56 Z2796 56),Z7669,(R u56 Z2796 56),(R u56 Z2796 56)⟩⟩,⟨⟨Z341,(R Z4768 u84 84),Z341,Z341⟩,⟨Z1287,(R (R Z5569 u60 60) u124 124),Z1287,Z1287⟩,⟨(R u56 Z2055 56),(R Z7006 u94 94),(R u56 Z2055 56),(R u56 Z2055 56)⟩,(R u107 Z3044 107)⟩,⟨⟨(R Z506 u78 78),Z4935,(R Z506 u78 78),(R Z506 u78 78)⟩,⟨Z1506,(R (R Z5786 u60 60) u124 124),Z1506,Z1506⟩,⟨(R u45 Z2299 45),(R Z7260 u94 94),(R u45 Z2299 45),(R u45 Z2299 45)⟩,(R (R Z3312 u120 120) u124 124)⟩,⟨⟨(R u49 (R u1 Z846 1) 49),(R (R (R Z5112 u60 60) u78 78) u124 124),(R u49 (R u1 Z846 1) 49),(R u49 (R u1 Z846 1) 49)⟩,⟨Z1610,(R Z6594 u94 94),Z1610,Z1610⟩,⟨(R u49 Z2531 49),(R Z7492 u94 94),(R u49 Z2531 49),(R u49 Z2531 49)⟩,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,⟨(R Z984 u84 84),(R (R (R Z5162 u60 60) u78 78) u124 124),(R Z984 u84 84),(R Z984 u84 84)⟩,⟨(R (R Z1675 u80 80) u94 94),Z6751,(R (R Z1675 u80 80) u94 94),(R (R Z1675 u80 80) u94 94)⟩,⟨(R u113 Z2613 113),Z7571,(R u113 Z2613 113),(R u113 Z2613 113)⟩⟩,⟨⟨(R u1 Z206 1),(R Z4259 u84 84),(R u1 Z206 1),(R u1 Z206 1)⟩,⟨Z1179,(R Z5371 u84 84),Z1179,Z1179⟩,⟨Z1962,Z6912,Z1962,Z1962⟩,⟨(R u56 Z2846 56),(R Z7772 u94 94),(R u56 Z2846 56),(R u56 Z2846 56)⟩⟩,⟨⟨(R u16 Z364 16),Z4831,(R u16 Z364 16),(R u16 Z364 16)⟩,⟨(R u92 Z1336 92),(R (R Z5614 u60 60) u124 124),(R u92 Z1336 92),(R u92 Z1336 92)⟩,⟨(R u109 (R u107 Z2129 107) 109),Z7041,(R u109 (R u107 Z2129 107) 109),(R u109 (R u107 Z2129 107) 109)⟩,Z3176⟩,⟨⟨Z593,Z4992,Z593,Z593⟩,⟨(R u22 Z1530 22),(R (R Z5861 u60 60) u124 124),(R u22 Z1530 22),(R u22 Z1530 22)⟩,⟨(R u45 Z2335 45),Z7412,(R u45 Z2335 45),(R u45 Z2335 45)⟩,Z3452⟩⟩,⟨⟨⟨(R u1 Z40 1),Z3773,(R u1 Z40 1),(R u1 Z40 1)⟩,⟨Z1068,(R (R (R Z5205 u60 60) u84 84) u124 124),Z1068,Z1068⟩,⟨Z1778,Z6802,Z1778,Z1778⟩,⟨(R u113 Z2708 113),(R Z7602 u94 94),(R u113 Z2708 113),(R u113 Z2708 113)⟩⟩,⟨⟨Z269,(R (R Z4640 u60 60) u124 124),Z269,Z269⟩,⟨Z1199,(R (R (R Z5416 u60 60) u84 84) u124 124),Z1199,Z1199⟩,⟨Z1988,(R Z6950 u94 94),Z1988,Z1988⟩,⟨(R u56 Z2864 56),(R Z7790 u94 94),(R u56 Z2864 56),(R u56 Z2864 56)⟩⟩,⟨⟨Z398,(R (R Z4865 u60 60) u124 124),Z398,Z398⟩,⟨(R u92 Z1390 92),Z5685,(R u92 Z1390 92),(R u92 Z1390 92)⟩,⟨(R u43 Z2213 43),(R Z7141 u94 94),(R u43 Z2213 43),(R u43 Z2213 43)⟩,(R Z3210 u94 94)⟩,⟨⟨(R u16 Z673 16),Z5035,(R u16 Z673 16),(R u16 Z673 16)⟩,⟨Z1578,Z6206,Z1578,Z1578⟩,⟨(R u112 Z2478 112),Z7432,(R u112 Z2478 112),(R u112 Z2478 112)⟩,Z3521⟩⟩,⟨⟨⟨Z87,Z3875,Z87,Z87⟩,⟨(R u22 Z1104 22),Z5247,(R u22 Z1104 22),(R u22 Z1104 22)⟩,⟨Z1853,(R Z6850 u94 94),Z1853,Z1853⟩,⟨Z2768,(R Z7634 u94 94),Z2768,Z2768⟩⟩,⟨⟨Z321,Z4745,Z321,Z321⟩,⟨(R (R (R Z1249 u84 84) u86 86) u120 120),Z5541,(R (R (R Z1249 u84 84) u86 86) u120 120),(R (R (R Z1249 u84 84) u86 86) u120 120)⟩,⟨Z2032,Z6976,Z2032,Z2032⟩,⟨Z2992,Z7839,Z2992,Z2992⟩⟩,⟨⟨Z472,(R Z4911 u78 78),Z472,Z472⟩,⟨(R (R u92 (R Z1464 u84 84) 92) u124 124),Z5732,(R (R u92 (R Z1464 u84 84) 92) u124 124),(R (R u92 (R Z1464 u84 84) 92) u124 124)⟩,⟨(R u107 Z2240 107),Z7219,(R u107 Z2240 107),(R u107 Z2240 107)⟩,(R Z3261 u111 111)⟩,⟨⟨(R Z776 u111 111),(R Z5071 u78 78),(R Z776 u111 111),(R Z776 u111 111)⟩,⟨Z1596,(R Z6458 u94 94),Z1596,Z1596⟩,⟨(R u113 Z2513 113),Z7475,(R u113 Z2513 113),(R u113 Z2513 113)⟩,Z3591⟩⟩,⟨⟨⟨Z160,(R (R Z4040 u60 60) u124 124),Z160,Z160⟩,⟨Z1158,(R (R Z5300 u60 60) u124 124),Z1158,Z1158⟩,⟨Z1884,Z6880,Z1884,Z1884⟩,⟨Z2828,Z7678,Z2828,Z2828⟩⟩,⟨⟨Z346,Z4774,Z346,Z346⟩,⟨Z1304,Z5575,Z1304,Z1304⟩,⟨(R u56 Z2065 56),Z7011,(R u56 Z2065 56),(R u56 Z2065 56)⟩,(R u45 Z3115 45)⟩,⟨⟨(R Z510 u78 78),(R Z4946 u84 84),(R Z510 u78 78),(R Z510 u78 78)⟩,⟨(R Z1513 u94 94),(R (R Z5799 u60 60) u124 124),(R Z1513 u94 94),(R Z1513 u94 94)⟩,⟨(R u45 Z2310 45),(R Z7264 u94 94),(R u45 Z2310 45),(R u45 Z2310 45)⟩,Z3322⟩,⟨⟨(R u113 (R u65 Z872 65) 113),(R Z5119 u78 78),(R u113 (R u65 Z872 65) 113),(R u113 (R u65 Z872 65) 113)⟩,⟨Z1614,Z6638,Z1614,Z1614⟩,⟨(R u113 Z2551 113),Z7507,(R u113 Z2551 113),(R u113 Z2551 113)⟩,Z3641⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3718,(R u65 Z27 65),(R u65 Z27 65)⟩,⟨Z990,(R Z5171 u78 78),Z990,Z990⟩,⟨(R u113 (R u65 Z1723 65) 113),Z6780,(R u113 (R u65 Z1723 65) 113),(R u113 (R u65 Z1723 65) 113)⟩,⟨Z2626,Z7576,Z2626,Z2626⟩⟩,⟨⟨(R u65 Z227 65),Z4378,(R u65 Z227 65),(R u65 Z227 65)⟩,⟨Z1184,(R Z5384 u84 84),Z1184,Z1184⟩,⟨Z1967,Z6933,Z1967,Z1967⟩,⟨(R u56 Z2850 56),(R Z7777 u94 94),(R u56 Z2850 56),(R u56 Z2850 56)⟩⟩,⟨⟨(R u16 Z371 16),Z4838,(R u16 Z371 16),(R u16 Z371 16)⟩,⟨(R u92 Z1348 92),(R (R Z5629 u60 60) u124 124),(R u92 Z1348 92),(R u92 Z1348 92)⟩,⟨Z2155,(R Z7073 u94 94),Z2155,Z2155⟩,Z3182⟩,⟨⟨(R u92 Z611 92),Z5003,(R u92 Z611 92),(R u92 Z611 92)⟩,⟨(R u22 Z1534 22),(R Z5994 u94 94),(R u22 Z1534 22),(R u22 Z1534 22)⟩,⟨(R u45 Z2339 45),Z7418,(R u45 Z2339 45),(R u45 Z2339 45)⟩,Z3462⟩⟩,⟨⟨⟨(R u1 Z44 1),Z3828,(R u1 Z44 1),(R u1 Z44 1)⟩,⟨(R Z1090 u86 86),Z5223,(R Z1090 u86 86),(R Z1090 u86 86)⟩,⟨Z1782,Z6812,Z1782,Z1782⟩,⟨(R u113 Z2718 113),Z7607,(R u113 Z2718 113),(R u113 Z2718 113)⟩⟩,⟨⟨(R Z295 u78 78),Z4689,(R Z295 u78 78),(R Z295 u78 78)⟩,⟨(R u56 (R u22 Z1205 22) 56),Z5522,(R u56 (R u22 Z1205 22) 56),(R u56 (R u22 Z1205 22) 56)⟩,⟨Z1992,Z6960,Z1992,Z1992⟩,⟨(R u113 Z2921 113),(R Z7795 u94 94),(R u113 Z2921 113),(R u113 Z2921 113)⟩⟩,⟨⟨(R Z404 u80 80),Z4875,(R Z404 u80 80),(R Z404 u80 80)⟩,⟨(R u92 Z1395 92),(R (R Z5695 u60 60) u124 124),(R u92 Z1395 92),(R u92 Z1395 92)⟩,⟨(R u43 Z2223 43),Z7167,(R u43 Z2223 43),(R u43 Z2223 43)⟩,Z3234⟩,⟨⟨(R u16 Z683 16),Z5045,(R u16 Z683 16),(R u16 Z683 16)⟩,⟨Z1582,Z6302,Z1582,Z1582⟩,⟨(R u112 (R (R Z2485 u80 80) u111 111) 112),Z7443,(R u112 (R (R Z2485 u80 80) u111 111) 112),(R u112 (R (R Z2485 u80 80) u111 111) 112)⟩,Z3540⟩⟩,⟨⟨⟨(R u65 Z115 65),Z3879,(R u65 Z115 65),(R u65 Z115 65)⟩,⟨(R u22 Z1108 22),Z5266,(R u22 Z1108 22),(R u22 Z1108 22)⟩,⟨Z1862,(R Z6855 u94 94),Z1862,Z1862⟩,⟨(R (R Z2783 u86 86) u120 120),(R Z7655 u94 94),(R (R Z2783 u86 86) u120 120),(R (R Z2783 u86 86) u120 120)⟩⟩,⟨⟨Z328,(R (R Z4752 u78 78) u84 84),Z328,Z328⟩,⟨(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R Z5556 u60 60) u124 124),(R (R (R Z1253 u84 84) u86 86) u120 120),(R (R (R Z1253 u84 84) u86 86) u120 120)⟩,⟨(R Z2043 u111 111),Z6980,(R Z2043 u111 111),(R Z2043 u111 111)⟩,⟨(R Z2996 u124 124),Z7845,(R Z2996 u124 124),(R Z2996 u124 124)⟩⟩,⟨⟨Z483,(R Z4919 u78 78),Z483,Z483⟩,⟨Z1468,Z5742,Z1468,Z1468⟩,⟨(R u43 Z2246 43),Z7232,(R u43 Z2246 43),(R u43 Z2246 43)⟩,(R u56 Z3266 56)⟩,⟨⟨(R u16 Z782 16),(R (R Z5080 u78 78) u84 84),(R u16 Z782 16),(R u16 Z782 16)⟩,⟨Z1602,(R Z6499 u94 94),Z1602,Z1602⟩,⟨(R u113 Z2517 113),Z7480,(R u113 Z2517 113),(R u113 Z2517 113)⟩,Z3596⟩⟩,⟨⟨⟨Z172,Z4098,Z172,Z172⟩,⟨Z1163,(R Z5330 u84 84),Z1163,Z1163⟩,⟨Z1888,Z6889,Z1888,Z1888⟩,⟨Z2832,Z7684,Z2832,Z2832⟩⟩,⟨⟨Z350,(R Z4788 u84 84),Z350,Z350⟩,⟨Z1312,Z5586,Z1312,Z1312⟩,⟨Z2079,Z7019,Z2079,Z2079⟩,(R u109 Z3139 109)⟩,⟨⟨(R u107 Z542 107),Z4966,(R u107 Z542 107),(R u107 Z542 107)⟩,⟨(R Z1517 u94 94),(R (R Z5814 u60 60) u124 124),(R Z1517 u94 94),(R Z1517 u94 94)⟩,⟨(R u109 Z2315 109),Z7287,(R u109 Z2315 109),(R u109 Z2315 109)⟩,Z3351⟩,⟨⟨(R u22 Z894 22),(R (R (R Z5135 u60 60) u78 78) u124 124),(R u22 Z894 22),(R u22 Z894 22)⟩,⟨Z1618,Z6714,Z1618,Z1618⟩,⟨(R u113 Z2555 113),(R Z7535 u94 94),(R u113 Z2555 113),(R u113 Z2555 113)⟩,Z3671⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3733,(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z996,(R (R (R Z5190 u60 60) u78 78) u124 124),Z996,Z996⟩,⟨Z1754,Z6788,Z1754,Z1754⟩,⟨(R (R (R Z2676 u84 84) u120 120) u124 124),Z7583,(R (R (R Z2676 u84 84) u120 120) u124 124),(R (R (R Z2676 u84 84) u120 120) u124 124)⟩⟩,⟨⟨(R u65 Z239 65),Z4490,(R u65 Z239 65),(R u65 Z239 65)⟩,⟨Z1189,(R (R (R Z5394 u60 60) u84 84) u124 124),Z1189,Z1189⟩,⟨Z1973,Z6938,Z1973,Z1973⟩,⟨(R u56 Z2854 56),(R Z7782 u94 94),(R u56 Z2854 56),(R u56 Z2854 56)⟩⟩,⟨⟨Z382,Z4848,Z382,Z382⟩,⟨Z1360,(R (R Z5640 u60 60) u124 124),Z1360,Z1360⟩,⟨Z2178,Z7091,Z2178,Z2178⟩,Z3195⟩,⟨⟨(R u45 Z628 45),Z5015,(R u45 Z628 45),(R u45 Z628 45)⟩,⟨Z1538,Z6050,Z1538,Z1538⟩,⟨(R u109 Z2360 109),Z7423,(R u109 Z2360 109),(R u109 Z2360 109)⟩,Z3489⟩⟩,⟨⟨⟨(R u65 Z64 65),Z3842,(R u65 Z64 65),(R u65 Z64 65)⟩,⟨(R u22 Z1096 22),Z5234,(R u22 Z1096 22),(R u22 Z1096 22)⟩,⟨(R u107 Z1818 107),Z6817,(R u107 Z1818 107),(R u107 Z1818 107)⟩,⟨(R u113 Z2726 113),Z7619,(R u113 Z2726 113),(R u113 Z2726 113)⟩⟩,⟨⟨(R (R Z299 u78 78) u86 86),(R (R Z4726 u60 60) u124 124),(R (R Z299 u78 78) u86 86),(R (R Z299 u78 78) u86 86)⟩,⟨(R u56 Z1211 56),Z5530,(R u56 Z1211 56),(R u56 Z1211 56)⟩,⟨Z1996,Z6965,Z1996,Z1996⟩,⟨(R u113 Z2937 113),Z7808,(R u113 Z2937 113),(R u113 Z2937 113)⟩⟩,⟨⟨(R u65 Z434 65),(R (R Z4886 u60 60) u124 124),(R u65 Z434 65),(R u65 Z434 65)⟩,⟨Z1412,Z5715,Z1412,Z1412⟩,⟨(R u107 Z2228 107),(R Z7193 u94 94),(R u107 Z2228 107),(R u107 Z2228 107)⟩,Z3238⟩,⟨⟨Z724,(R (R Z5057 u78 78) u84 84),Z724,Z724⟩,⟨Z1586,(R Z6366 u94 94),Z1586,Z1586⟩,⟨(R u49 Z2505 49),(R Z7456 u94 94),(R u49 Z2505 49),(R u49 Z2505 49)⟩,Z3557⟩⟩,⟨⟨⟨(R u65 Z126 65),Z3883,(R u65 Z126 65),(R u65 Z126 65)⟩,⟨(R u22 Z1112 22),(R (R Z5274 u60 60) u124 124),(R u22 Z1112 22),(R u22 Z1112 22)⟩,⟨Z1869,Z6869,Z1869,Z1869⟩,⟨Z2787,(R Z7659 u94 94),Z2787,Z2787⟩⟩,⟨⟨Z334,(R Z4759 u78 78),Z334,Z334⟩,⟨Z1278,(R (R Z5563 u60 60) u124 124),Z1278,Z1278⟩,⟨(R Z2048 u111 111),(R Z7002 u94 94),(R Z2048 u111 111),(R Z2048 u111 111)⟩,⟨(R u43 Z3018 43),Z7850,(R u43 Z3018 43),(R u43 Z3018 43)⟩⟩,⟨⟨Z499,Z4924,Z499,Z499⟩,⟨Z1489,(R (R Z5765 u60 60) u124 124),Z1489,Z1489⟩,⟨(R u107 Z2272 107),(R Z7239 u94 94),(R u107 Z2272 107),(R u107 Z2272 107)⟩,(R u112 Z3293 112)⟩,⟨⟨(R u16 Z789 16),(R Z5103 u78 78),(R u16 Z789 16),(R u16 Z789 16)⟩,⟨Z1606,(R Z6582 u94 94),Z1606,Z1606⟩,⟨Z2522,Z7487,Z2522,Z2522⟩,Z3614⟩⟩,⟨⟨⟨Z185,(R Z4152 u78 78),Z185,Z185⟩,⟨Z1167,(R (R (R Z5349 u60 60) u84 84) u124 124),Z1167,Z1167⟩,⟨(R u109 Z1918 109),Z6902,(R u109 Z1918 109),(R u109 Z1918 109)⟩,⟨(R Z2836 u120 120),(R Z7702 u94 94),(R Z2836 u120 120),(R Z2836 u120 120)⟩⟩,⟨⟨(R u16 Z355 16),(R Z4798 u84 84),(R u16 Z355 16),(R u16 Z355 16)⟩,⟨Z1316,Z5596,Z1316,Z1316⟩,⟨(R u112 Z2086 112),Z7024,(R u112 Z2086 112),(R u112 Z2086 112)⟩,(R u109 Z3147 109)⟩,⟨⟨(R u107 Z551 107),Z4977,(R u107 Z551 107),(R u107 Z551 107)⟩,⟨Z1522,(R (R Z5835 u60 60) u124 124),Z1522,Z1522⟩,⟨(R u109 Z2323 109),Z7398,(R u109 Z2323 109),(R u109 Z2323 109)⟩,Z3373⟩,⟨⟨(R (R Z931 u84 84) u86 86),(R Z5142 u78 78),(R (R Z931 u84 84) u86 86),(R (R Z931 u84 84) u86 86)⟩,⟨(R u16 Z1633 16),Z6724,(R u16 Z1633 16),(R u16 Z1633 16)⟩,⟨Z2574,Z7542,Z2574,Z2574⟩,Z3677⟩⟩⟩⟩⟩
  exact refute (finish_target 6 217 (init4 good) p25386 ok25386)
