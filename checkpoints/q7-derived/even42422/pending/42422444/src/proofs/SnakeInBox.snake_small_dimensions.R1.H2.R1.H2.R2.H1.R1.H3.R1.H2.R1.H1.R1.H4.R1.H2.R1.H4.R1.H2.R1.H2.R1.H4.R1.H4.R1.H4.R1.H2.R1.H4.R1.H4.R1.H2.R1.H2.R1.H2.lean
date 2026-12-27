import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1
import Mathlib
namespace Q7.Orbit333356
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
def fstPort (b : Bool) : Nat := if b then 0 else 31
def sndPort (b : Bool) : Nat := if b then 48 else 47
def common (b : Bool) : List Nat := if b then [16,32] else [15,63]
def exclL (b : Bool) : List Nat := if b then [1,2,4,8] else [23,27,29,30]
def exclR (b : Bool) : List Nat := if b then [49,50,52,56] else [39,43,45,46]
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
    (degree : ∀ p ∈ [0,31,47,48], w.countP (adjacent p) ≤ 2) (b : Bool) : PoolCut w b := by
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
end Q7.Orbit333356
namespace Q7.Orbit333356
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

end Q7.Orbit333356
namespace Cert333356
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
end Cert333356
namespace Cert333356
open Q7.Orbit333356
abbrev Assignment := Nat → Bool
def slot (x s : Nat) := 1+x+64*s
def endpoint (x : Nat) := 129+x
def digit (x i : Nat) := 193+12*(odd6 x).toNat + 2*i + (x.testBit i).toNat
def ports : List Nat := [0,31,47,48]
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
  if b then [7,11,13,14,19,21,22,25,26,28,35,37,38,41,42,44,55,59,61,62]
  else [3,5,6,9,10,12,17,18,20,24,33,34,36,40,51,53,54,57,58,60]
def which (s t x : Nat) := if x = 16 ∨ x = 15 then s else t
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
end Cert333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
variable {p : Path} {t : Cuts}

-- Three nonzero words supply bits 1, 2 and 4 of each column mask.
def encode (v x y : Nat) : List Nat :=
  (List.range 6).map fun i => (v.testBit i).toNat + 2*(x.testBit i).toNat + 4*(y.testBit i).toNat

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 4096 in
theorem tuple_digits : encode 31 47 48 = [3,3,3,3,5,6] := by decide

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
end Q7.Orbit333356
namespace Q7.Orbit333356
open Cert333356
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
    (ports : ∀ x, x ∈ Ports p a b c d e len ↔ x ∈ [0,31,47,48]) :
    let w := walk (cutsOf a b c d e len hb hc hd) p
    (∀ x, x ∈ w ↔ ∃ i, col p i = x) ∧ ∀ color : Bool, PoolCut w color := by
  have h : Trace (cutsOf a b c d e len hb hc hd) p := ⟨ord,sides p a b c d e len sh⟩
  refine ⟨h.mem,geometry _ ?_ h.nd List.length_ofFn h.pairs ?_⟩
  · intro x hx
    obtain ⟨i,rfl⟩ := (h.mem x).mp hx
    exact pack_lt (p i).2
  · intro x hx
    exact h.degree x (port_double h x ((ports x).mpr hx))
end Q7.Orbit333356
open Q7.Orbit333356 Cert333356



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
private def s13070 : Store4 := (node (node (node (node (node (lf 57349) (lf 17114325167) (lf 3219847) (lf 57349)) (node (lf 25840603766799) (lf 1531287651155116117) (lf 9002641686692668473352) (lf 25840603766799)) (node (lf 1319057) (lf 9445732885817342951584) (lf 78070291972110) (lf 1319057)) (node (lf 11879686289) (lf 3293443) (lf 606250) (lf 11879686289))) (node (node (lf 1155205) (lf 1468216364308684806) (lf 7600833256674315042832) (lf 1155205)) (node (lf 7674638256168252850316) (lf 9076798002144061571270) (lf 108860778528776) (lf 7674638256168252850316)) (node (lf 1324083581899038726) (lf 1657395039200477232) (lf 801730896981213220) (lf 1324083581899038726)) (node (lf 12685058227) (lf 3260711) (lf 97863917453362) (lf 12685058227))) (node (node (lf 1368199) (lf 44535388921869) (lf 88520081883148) (lf 1368199)) (node (lf 100066162573446) (lf 8389369941) (lf 6567779557548658819084) (lf 100066162573446)) (node (lf 12416524453) (lf 1144050661371592886) (lf 135250937036836) (lf 12416524453)) (node (lf 135801968418983) (lf 3293511) (lf 14093762642) (lf 135801968418983))) (node (node (lf 2885804043) (lf 122059683840142) (lf 1056810) (lf 2885804043)) (node (lf 1548445) (lf 17114587343) (lf 9396240396) (lf 1548445)) (node (lf 25841409253391) (lf 69827243729007) (lf 108862791794726) (lf 25841409253391)) (node (lf 104466222637234) (lf 3424599) (lf 104466222637234) (lf 104466222637234)))) (node (node (node (lf 155655) (lf 1564833) (lf 3342715) (lf 155655)) (node (lf 81605370723245044522893318) (lf 16443416787) (lf 6125057697579801018376) (lf 81605370723245044522893318)) (node (lf 2751766533) (lf 16644964552) (lf 801718806379905038) (lf 2751766533)) (node (lf 32439284441139) (lf 3514795) (lf 16509747242) (lf 32439284441139))) (node (node (lf 2617319431) (lf 117661167575174) (lf 6346391615862070296604) (lf 2617319431)) (node (lf 10537345157) (lf 14564384921) (lf 134149546344456) (lf 10537345157)) (node (lf 95668787273862) (lf 68727329169461) (lf 1107975676205809700) (lf 95668787273862)) (node (lf 12416622757) (lf 3244331) (lf 97864723054642) (lf 12416622757))) (node (node (lf 40133315338245) (lf 14832738445) (lf 17248141326) (lf 40133315338245)) (node (lf 117659959279750) (lf 14832853149) (lf 91268860657676) (lf 117659959279750)) (node (lf 1342097980676988938) (lf 9445854497302812229816) (lf 9076689887159191650340) (lf 1342097980676988938)) (node (lf 16577388711) (lf 3244363) (lf 16375513198) (lf 16577388711))) (node (node (lf 42333143965709) (lf 14027448521) (lf 17247879210) (lf 42333143965709)) (node (lf 1302671) (lf 1827025) (lf 6125057700878335901710) (lf 1302671)) (node (lf 97318524477583) (lf 1056895) (lf 134151559610406) (lf 97318524477583)) (node (lf 12685107373) (lf 3473761) (lf 12685107373) (lf 12685107373)))) (node (node (node (lf 1097860) (lf 2105533) (lf 3539327) (lf 1097860)) (node (lf 927837190414786694) (lf 12618104422856315822162) (lf 738665110645800968) (lf 927837190414786694)) (node (lf 10773132750418941878276) (lf 136355549610152) (lf 9530359822) (lf 10773132750418941878276)) (node (lf 1378133375436873746) (lf 3211535) (lf 11945984050) (lf 1378133375436873746))) (node (node (lf 4765048839) (lf 14564270279) (lf 9371873826633658515502) (lf 4765048839)) (node (lf 98966516727940) (lf 1794139) (lf 891787501197901832) (lf 98966516727940)) (node (lf 22542605918217) (lf 138555110105268) (lf 7748434241857140441124) (lf 22542605918217)) (node (lf 16443154597) (lf 3195187) (lf 134153707094086) (lf 16443154597))) (node (node (lf 84122371432583) (lf 61028197556295) (lf 91270269976614) (lf 84122371432583)) (node (lf 14698373277) (lf 6376054863) (lf 97865930522636) (lf 14698373277)) (node (lf 24741897609229) (lf 1702429936701104186) (lf 90168141365284) (lf 24741897609229)) (node (lf 16711622837) (lf 3457357) (lf 16375562356) (lf 16711622837))) (node (node (lf 80999653353768227677749252) (lf 16174948497) (lf 14093918290) (lf 80999653353768227677749252)) (node (lf 14966579343) (lf 1810641) (lf 9076536752677232869390) (lf 14966579343)) (node (lf 96768768655502) (lf 2105597) (lf 891803993067012134) (lf 96768768655502)) (node (lf 12819325111) (lf 3285391) (lf 12819325111) (lf 12819325111)))) (node (node (node (lf 2483134469) (lf 2105521) (lf 7600761199080276983824) (lf 2483134469)) (node (lf 9346855575561) (lf 14430134471) (lf 747672312316477448) (lf 9346855575561)) (node (lf 98967322140804) (lf 69826438094895) (lf 747687700915863588) (lf 98967322140804)) (node (lf 12483739827) (lf 3522847) (lf 135251876560946) (lf 12483739827))) (node (node (lf 13355786375) (lf 1486230763086635018) (lf 747686058225090572) (lf 13355786375)) (node (lf 10671562887) (lf 14832853203) (lf 639588115719241740) (lf 10671562887)) (node (lf 11879653543) (lf 1684415537855774774) (lf 108862657576996) (lf 11879653543)) (node (lf 135802102669491) (lf 3350935) (lf 901194) (lf 135802102669491))) (node (node (lf 7379454317793297612932) (lf 61028197523471) (lf 91270270238758) (lf 7379454317793297612932)) (node (lf 14631256220) (lf 17114587355) (lf 115458116829196) (lf 14631256220)) (node (lf 11611185293) (lf 14020102025498824769596) (lf 891803990382428198) (lf 11611185293)) (node (lf 34638576115755) (lf 3293523) (lf 115456908869706) (lf 34638576115755))) (node (node (lf 918828891648401540) (lf 14363033811) (lf 141300532625478) (lf 918828891648401540)) (node (lf 270353) (lf 2105561) (lf 7305658328797149446158) (lf 270353)) (node (lf 11879702701) (lf 3219847) (lf 97863917256746) (lf 11879702701)) (node (lf 12819292335) (lf 3482023) (lf 12819292335) (lf 12819292335))))) (node (node (node (node (lf 90117) (lf 1564861) (lf 3244411) (lf 90117)) (node (lf 43432789811215) (lf 134704738771155) (lf 6051171642093026263048) (lf 43432789811215)) (node (lf 1351717) (lf 958501) (lf 97866064740366) (lf 1351717)) (node (lf 11879653521) (lf 3318163) (lf 14093533226) (lf 11879653521))) (node (node (lf 11074117765) (lf 1468220762355195910) (lf 7527055287578597376016) (lf 11074117765)) (node (lf 7674638256168252850312) (lf 5973401685) (lf 9127411720) (lf 7674638256168252850312)) (node (lf 1324087979945549830) (lf 2007157) (lf 11006197796) (lf 1324087979945549830)) (node (lf 12148170917) (lf 3309863) (lf 1107983372787466290) (lf 12148170917))) (node (node (lf 1630343) (lf 51132458688525) (lf 88520215838734) (lf 1630343)) (node (lf 117658348617862) (lf 8389369885) (lf 90169349013516) (lf 117658348617862)) (node (lf 11342749833) (lf 136356019486902) (lf 11006853156) (lf 11342749833)) (node (lf 16577388723) (lf 3342663) (lf 134154512400466) (lf 16577388723))) (node (node (lf 5033287691) (lf 5436465229) (lf 108862456250410) (lf 5033287691)) (node (lf 1810589) (lf 106390194915959185433296928) (lf 945832893065281548) (lf 1810589)) (node (lf 61026049810471) (lf 115457138711704186634616894) (lf 11140677670) (lf 61026049810471)) (node (lf 8389107771) (lf 3318163) (lf 8389107771) (lf 8389107771)))) (node (node (node (lf 155659) (lf 2105535) (lf 3391869) (lf 155659)) (node (lf 87420906365063) (lf 1098999269854716114) (lf 738665108498317320) (lf 87420906365063)) (node (lf 3557138469) (lf 16644964520) (lf 108861181181966) (lf 3557138469)) (node (lf 1378133375436881971) (lf 3547567) (lf 999466) (lf 1378133375436881971))) (node (node (lf 4764803079) (lf 117661570228358) (lf 7600770212876601507868) (lf 4764803079)) (node (lf 14295441541) (lf 14564368585) (lf 135249057988616) (lf 14295441541)) (node (lf 100066833784966) (lf 7852433461) (lf 90168141103140) (lf 100066833784966)) (node (lf 16443187381) (lf 3260715) (lf 13288161350) (lf 16443187381))) (node (node (lf 40134926016521) (lf 120960239378572) (lf 88520216100878) (lf 40134926016521)) (node (lf 1253513) (lf 14832804045) (lf 7305658327697637818380) (lf 1253513)) (node (lf 1342104577746755594) (lf 69827377979483) (lf 891802894360690724) (lf 1342104577746755594)) (node (lf 12416639157) (lf 3260747) (lf 16509747310) (lf 12416639157))) (node (node (lf 42334217707533) (lf 14027448465) (lf 17248600134) (lf 42334217707533)) (node (lf 1564831) (lf 2105567) (lf 738668407033200654) (lf 1564831)) (node (lf 105015105872015) (lf 1056893) (lf 135251071254566) (lf 105015105872015)) (node (lf 12685107357) (lf 3211631) (lf 12685107357) (lf 12685107357)))) (node (node (node (lf 1089541) (lf 1515681) (lf 7600743184681767469072) (lf 1089541)) (node (lf 927837191354318991) (lf 14564384979) (lf 9076536749378697986056) (lf 927837191354318991)) (node (lf 99517413531813) (lf 1974445) (lf 134149948997646) (lf 99517413531813)) (node (lf 102266796671155) (lf 3244303) (lf 115460666966066) (lf 102266796671155))) (node (node (lf 9597689991) (lf 13490512009) (lf 747686057956655112) (lf 9597689991)) (node (lf 116558702772356) (lf 67626206978123) (lf 945830694042025992) (lf 116558702772356)) (node (lf 97318121824421) (lf 136355885252788) (lf 801730901007810596) (lf 97318121824421)) (node (lf 9002857885867424759972) (lf 3227955) (lf 135253218738246) (lf 9002857885867424759972))) (node (node (lf 110510650499207) (lf 43435743043599) (lf 141298384584742) (lf 110510650499207)) (node (lf 14698373279) (lf 8523603999) (lf 801717707673583628) (lf 14698373279)) (node (lf 11879686309) (lf 1702428837122097210) (lf 90168141660196) (lf 11879686309)) (node (lf 12416524441) (lf 3195219) (lf 16509780086) (lf 12416524441))) (node (node (lf 112711552868493) (lf 1522266157712302098) (lf 16509747233) (lf 112711552868493)) (node (lf 270367) (lf 2105565) (lf 738668412401909774) (lf 270367)) (node (lf 104465417232526) (lf 2105593) (lf 91266847686694) (lf 104465417232526)) (node (lf 12819325103) (lf 3309935) (lf 12819325103) (lf 12819325103)))) (node (node (node (lf 9463472261) (lf 9445588753034933305504) (lf 6346391609265000529936) (lf 9463472261)) (node (lf 79724190736521) (lf 16577650899) (lf 9127149576) (lf 79724190736521)) (node (lf 98967590576260) (lf 1648379043718479918) (lf 91270471270436) (lf 98967590576260)) (node (lf 1482805) (lf 3309861) (lf 11946377266) (lf 1482805))) (node (node (lf 1171591) (lf 1486237360156401674) (lf 88520081621004) (lf 1171591)) (node (lf 12282175623) (lf 14967070931) (lf 78074720927756) (lf 12282175623)) (node (lf 12416524455) (lf 136905775308983) (lf 11006459940) (lf 12416524455)) (node (lf 12416639143) (lf 3211591) (lf 16375513162) (lf 12416639143))) (node (node (lf 1006739467) (lf 122059751022790) (lf 141298385141798) (lf 1006739467)) (node (lf 14631256222) (lf 14967070879) (lf 9396142092) (lf 14631256222)) (node (lf 12684992653) (lf 16980549821) (lf 945847186716180518) (lf 12684992653)) (node (lf 67623924949035) (lf 3342675) (lf 67623924949035) (lf 67623924949035))) (node (node (lf 918828892453732493) (lf 14631469267) (lf 10805428298) (lf 918828892453732493)) (node (lf 1319071) (lf 1777825) (lf 747675608435441678) (lf 1319071)) (node (lf 11879702697) (lf 3227907) (lf 1107983372787269674) (lf 11879702697)) (node (lf 12819292319) (lf 3252619) (lf 12819292319) (lf 12819292319))))) (node (node (node (node (lf 155653) (lf 1564857) (lf 3277179) (lf 155653)) (node (lf 43433863667727) (lf 14564368595) (lf 78074452492296) (lf 43433863667727)) (node (lf 3020234789) (lf 16712081609) (lf 7305712371992677990414) (lf 3020234789)) (node (lf 16174686353) (lf 3326211) (lf 901162) (lf 16174686353))) (node (node (lf 1351813) (lf 1468220762757849094) (lf 7600842263873569800208) (lf 1351813)) (node (lf 7674638256168252833928) (lf 5973401673) (lf 115457848393736) (lf 7674638256168252833928)) (node (lf 1324087980348203014) (lf 8389566549) (lf 90164919877668) (lf 1324087980348203014)) (node (lf 134702322573477) (lf 3326247) (lf 97864722759730) (lf 134702322573477))) (node (node (lf 13356032135) (lf 1495245659191222284) (lf 141296773971982) (lf 13356032135)) (node (lf 117659959279768) (lf 14832853205) (lf 738667309669056524) (lf 117659959279768)) (node (lf 6789194545579406164104) (lf 139654554370230) (lf 891802891139465252) (lf 6789194545579406164104)) (node (lf 12819292327) (lf 3457353) (lf 135254024044626) (lf 12819292327))) (node (node (lf 5033517067) (lf 7583965201) (lf 108860308766762) (lf 5033517067)) (node (lf 1302559) (lf 1827037) (lf 76974001831948) (lf 1302559)) (node (lf 61026049810447) (lf 140754603131102) (lf 115459861659686) (lf 61026049810447)) (node (lf 8389107741) (lf 3408225) (lf 8389107741) (lf 8389107741)))) (node (node (node (lf 1161938600137375748) (lf 1548465) (lf 3416479) (lf 1161938600137375748)) (node (lf 783713206245908614) (lf 1761367) (lf 6567779555349635563528) (lf 783713206245908614)) (node (lf 3020201989) (lf 16107765928) (lf 9530064910) (lf 3020201989)) (node (lf 1378131176279400466) (lf 3211529) (lf 108856617779242) (lf 1378131176279400466))) (node (node (lf 2617368583) (lf 1646665) (lf 7600842270470639566876) (lf 2617368583)) (node (lf 14295670937) (lf 14564368537) (lf 9127804936) (lf 14295670937)) (node (lf 100067236438150) (lf 139104664330421) (lf 97867541135396) (lf 100067236438150)) (node (lf 12685058213) (lf 3309867) (lf 115462009143366) (lf 12685058213))) (node (node (lf 40134926082057) (lf 1695823) (lf 141296774234126) (lf 40134926082057)) (node (lf 1515673) (lf 16980353237) (lf 9395585036) (lf 1515673)) (node (lf 1342104577880973322) (lf 69827377979451) (lf 945846087204814884) (lf 1342104577880973322)) (node (lf 12416639145) (lf 3293515) (lf 999534) (lf 12416639145))) (node (node (lf 42334217674757) (lf 14027432081) (lf 1318986) (lf 42334217674757)) (node (lf 1826975) (lf 1826977) (lf 90169483231246) (lf 1826975)) (node (lf 855780697969049742) (lf 1056881) (lf 11141070886) (lf 855780697969049742)) (node (lf 12685058221) (lf 3244399) (lf 12685058221) (lf 12685058221)))) (node (node (node (lf 872488965) (lf 2105529) (lf 5829873768000938803216) (lf 872488965)) (node (lf 927837191354310790) (lf 14564384967) (lf 91268592222216) (lf 927837191354310790)) (node (lf 95119098552453) (lf 16174915757) (lf 135249460641806) (lf 95119098552453)) (node (lf 12215287987) (lf 3293455) (lf 11946278962) (lf 12215287987))) (node (node (lf 1122439) (lf 972891882211819656) (lf 88519813185544) (lf 1122439)) (node (lf 116560313417880) (lf 67626341195851) (lf 1098953083654324232) (lf 116560313417880)) (node (lf 101716168335525) (lf 138554908508340) (lf 9076599815166644076580) (lf 101716168335525)) (node (lf 1499191) (lf 3277107) (lf 13288554566) (lf 1499191))) (node (node (lf 6198790635083801870468) (lf 52232104534031) (lf 17248337958) (lf 6198790635083801870468)) (node (lf 12483543196) (lf 14967070935) (lf 108861046964236) (lf 12483543196)) (node (lf 11879686285) (lf 1702429936633724986) (lf 801731996492840998) (lf 11879686285)) (node (lf 16711622809) (lf 3227987) (lf 108859839037510) (lf 16711622809))) (node (node (lf 774704907479523460) (lf 1522266157846519826) (lf 108862456283206) (lf 774704907479523460)) (node (lf 270365) (lf 1810593) (lf 747675606287958030) (lf 270365)) (node (lf 104465350049934) (lf 2105585) (lf 11945787434) (lf 104465350049934)) (node (lf 12819325087) (lf 3342703) (lf 12819325087) (lf 12819325087)))) (node (node (node (lf 1122437) (lf 1630279) (lf 7526983229984559317008) (lf 1122437)) (node (lf 97316511015053) (lf 14967038151) (lf 97865662087176) (lf 97316511015053)) (node (lf 1368103) (lf 1648386740299874350) (lf 9076545771971115532324) (lf 1368103)) (node (lf 64324987412517) (lf 3211559) (lf 891810587720859698) (lf 64324987412517))) (node (node (lf 11208351879) (lf 1486237360290619402) (lf 10805673996) (lf 11208351879)) (node (lf 14429659271) (lf 122060556427474) (lf 639588117866725388) (lf 14429659271)) (node (lf 11342766217) (lf 139654621749462) (lf 115459727441956) (lf 11342766217)) (node (lf 12819292339) (lf 3227975) (lf 16509747274) (lf 12819292339))) (node (node (lf 2885787659) (lf 999913480378695822) (lf 344097) (lf 2885787659)) (node (lf 1279072875734892573) (lf 14967038159) (lf 134149814779916) (lf 1279072875734892573)) (node (lf 846773498580074636) (lf 1153060609204125884) (lf 97867675353126) (lf 846773498580074636)) (node (lf 12685107379) (lf 3391829) (lf 12685107379) (lf 12685107379))) (node (node (lf 918828892453707908) (lf 14631485651) (lf 17247879242) (lf 918828892453707908)) (node (lf 1319069) (lf 2105553) (lf 747675610851360782) (lf 1319069)) (node (lf 11879702673) (lf 3252619) (lf 97864722563114) (lf 11879702673)) (node (lf 17114325175) (lf 3277175) (lf 17114325175) (lf 17114325175))))) (node (node (node (node (lf 90119) (lf 1564849) (lf 3309947) (lf 90119)) (node (lf 81605370723237347941498886) (lf 134705007206611) (lf 7305550239107557474312) (lf 81605370723237347941498886)) (node (lf 3557105701) (lf 16711753897) (lf 801718803963985934) (lf 3557105701)) (node (lf 1466419) (lf 3350935) (lf 16375513130) (lf 1466419))) (node (node (lf 1006706695) (lf 113263121064070) (lf 7600977371862391160848) (lf 1006706695)) (node (lf 5570453523) (lf 5973401625) (lf 9127706632) (lf 5570453523)) (node (lf 819750800968704134) (lf 8389566517) (lf 90167335796772) (lf 819750800968704134)) (node (lf 16443154611) (lf 3195179) (lf 945853786470629426) (lf 16443154611))) (node (node (lf 1122313) (lf 14027432077) (lf 10805690382) (lf 1122313)) (node (lf 117659959230598) (lf 14832853197) (lf 738667312084975628) (lf 117659959230598)) (node (lf 1342104577880981547) (lf 16712130805) (lf 891802893555384356) (lf 1342104577880981547)) (node (lf 16577454263) (lf 3195211) (lf 14093860946) (lf 16577454263))) (node (node (lf 1155085) (lf 14027448525) (lf 10805133354) (lf 1155085)) (node (lf 1288081174635479071) (lf 1827033) (lf 945832894944395276) (lf 1288081174635479071)) (node (lf 61026049777679) (lf 140754602934462) (lf 11140972582) (lf 61026049777679)) (node (lf 12685107381) (lf 3440993) (lf 12685107381) (lf 12685107381)))) (node (node (node (lf 1106053) (lf 1548449) (lf 3506557) (lf 1106053)) (node (lf 927828394321764486) (lf 65426781003847) (lf 90169080578056) (lf 927828394321764486)) (node (lf 3557072901) (lf 16644636840) (lf 115458251046926) (lf 3557072901)) (node (lf 1378133375302656018) (lf 3293453) (lf 108863597101106) (lf 1378133375302656018))) (node (node (lf 4764852231) (lf 1477229061658452038) (lf 9298086850338686091310) (lf 4764852231)) (node (lf 14295474309) (lf 16711884953) (lf 891787497976676360) (lf 14295474309)) (node (lf 1384489) (lf 138555110105300) (lf 801730898591891492) (lf 1384489)) (node (lf 16443220149) (lf 3326251) (lf 13288456262) (lf 16443220149))) (node (node (lf 79791760533807327459983364) (lf 44535523139599) (lf 141296774529038) (lf 79791760533807327459983364)) (node (lf 12416393353) (lf 6376087639) (lf 76970780344332) (lf 12416393353)) (node (lf 1417261) (lf 1702429936701104218) (lf 90167336058916) (lf 1417261)) (node (lf 12416622761) (lf 3342667) (lf 135256305746036) (lf 12416622761))) (node (node (lf 42334217805837) (lf 14027399313) (lf 14093533217) (lf 42334217805837)) (node (lf 12819095695) (lf 1810649) (lf 738668409180684302) (lf 12819095695)) (node (lf 104465417232550) (lf 2105599) (lf 891803990651093030) (lf 104465417232550)) (node (lf 16980091061) (lf 3260783) (lf 16980091061) (lf 16980091061)))) (node (node (node (lf 2483101701) (lf 1450145) (lf 6420169578360718196752) (lf 2483101701)) (node (lf 1187857) (lf 14967038163) (lf 7305658325498614562824) (lf 1187857)) (node (lf 94569275629700) (lf 138554572898476) (lf 9530458126) (lf 94569275629700)) (node (lf 12483723443) (lf 3490077) (lf 134152364916786) (lf 12483723443))) (node (node (lf 11208302727) (lf 12175256455500821782538) (lf 88519813447688) (lf 11208302727)) (node (lf 116560313417860) (lf 67626072694859) (lf 6051171644292049518604) (lf 116560313417860)) (node (lf 11342766245) (lf 69826975031351) (lf 801730901813116964) (lf 11342766245)) (node (lf 65424633258023) (lf 3309875) (lf 14093533258) (lf 65424633258023))) (node (node (lf 7379454313395251101828) (lf 61028197556239) (lf 891803996489564198) (lf 7379454313395251101828)) (node (lf 14631026844) (lf 14967070927) (lf 9395847180) (lf 14631026844)) (node (lf 12684992677) (lf 2072701) (lf 11140415526) (lf 12684992677)) (node (lf 1531963) (lf 3277139) (lf 115456103563338) (lf 1531963))) (node (node (lf 918820095555379332) (lf 120410953392339) (lf 141300532330566) (lf 918820095555379332)) (node (lf 270361) (lf 1777873) (lf 91268994875406) (lf 270361)) (node (lf 7583703057) (lf 3195139) (lf 891810587452260394) (lf 7583703057)) (node (lf 17114325179) (lf 3457393) (lf 17114325179) (lf 17114325179)))) (node (node (node (lf 11074084997) (lf 47834057990151) (lf 6420241635954756255760) (lf 11074084997)) (node (lf 97316510998665) (lf 16577650887) (lf 801715508650328072) (lf 97316510998665)) (node (lf 30239724216359) (lf 1974385) (lf 747687706284572708) (lf 30239724216359)) (node (lf 12416622771) (lf 3227943) (lf 891810590136778802) (lf 12416622771))) (node (node (lf 13355835527) (lf 1679437) (lf 891801246301208588) (lf 13355835527)) (node (lf 14429905049) (lf 6241820749) (lf 738667307521572876) (lf 14429905049)) (node (lf 11879653541) (lf 139654621749430) (lf 11006754852) (lf 11879653541)) (node (lf 12282388647) (lf 3260743) (lf 999498) (lf 12282388647))) (node (node (lf 5033271307) (lf 114363102445710) (lf 1318954) (lf 5033271307)) (node (lf 1286285) (lf 17114587351) (lf 135249326424076) (lf 1286285)) (node (lf 1433647) (lf 2089087) (lf 7305712385186817523750) (lf 1433647)) (node (lf 12819325107) (lf 3473749) (lf 12819325107) (lf 12819325107))) (node (node (lf 1171471) (lf 1744981) (lf 76974940848136) (lf 1171471)) (node (lf 1319065) (lf 1712289) (lf 9529802766) (lf 1319065)) (node (lf 11879686313) (lf 3260675) (lf 13288128554) (lf 11879686313)) (node (lf 12819226783) (lf 3449251) (lf 12819226783) (lf 12819226783))))))
set_option maxRecDepth 524288 in
private def p13070 : Prog := (q (q (q (ReplayFast.packedGroup 6 0x116e201835288ab006c008445383b60fda227c29904f9113605580c6888b06fc0604079803601e21d7c04502550e6606f807c872f018404343758042037c05b4373801204921b8c041025108661b0866284171a0c0444115808a08a207ac0f50432082c08a839702dd0d2e03286288617093431742fd814e183217cc3af02990bce20283aa85d7059c0168120846b00e432941e580ca0d2a07ac0f5022b010c00883c506ea0dc417e82f30496079408a8316842b17fc1d64115822a0e6207ac235042a11e41cb845b05f2113c1b9837506120bf4175825b012203d217cc46905f1085610a823485f3114c30f423586e60dd4185830905fa0be411a814303c908561b9837506160c2417e82eb04b603d40a18091089a111410a846a889b0e5c22a421586e60dd41858219042a047430f814501221132350c03702511a7e02e81488d3b01740ed860e8d3701140964449888e11241804699845a0c3234bc095011e1a560be80a487cf057c1f345e580121792349c625029519ce0a7867283db06c408c417983da05e410d43a187e20e82348c13702511a3e0d281948d1b18241bf43b582960ed40c7468b8aca05842874689813a01d209dc13b037604aa343c045078918e611e863904e51a1609c81288d070e541d6468181be035233fc24d0cbd19f60b0802d0249088e01882228cf7032c00e80588cf3005c24a467783ae06d40cc467582c20522339c12f022d19260138382831b0e0c1db818c8c7f03a432e440184da028a1ffc1ad02350fe6053852c87cf06d409643e5847a0f8e146824d04550f860cd814f02350ee601783b881b3037c06c43b984a608921b1c36906c50d661b58358801b0ee4006438f87c60e3a1e8c3f907a10e361ff83e0870b10041c642e387ce0b8a1bbc3e505c500361c2800c81e70ddc00640e781e6039a166c3710599028608080a08c7b010c3244113839e044a0d9c1cf03650dbe012863e814b040405240a38202028a1a4c37306910d9e1b7836686cb0dbc1b2418582020612205c0350815183e0c883b502950fde0c8814d076b18f41da43e981d2023a03cc09b00f1099614782b704ca001c00483d3847a18e413a4265851e0adc132800b07a5099614782b70be90986053860e84bf059c0b2855882eb0984174825e82e305c4103817482ef099417183e907f20fdc0bb439786ea0dcc17e82f906120e5c11a4407805e17d21e6c355080e0f32226c46904a211321bfc37f001919c602080c88c9f0264043447d836a0a34317439587c60e521fec01d0c2d0e961d2823d07720f3a1bdc37b00190fc61f883fc880b0fc42024477802202ac061446988ee11f423c445388a605840b3846888a7193c229466f844a19b62f483a688ef095c12c847688fb094c23e46698cd20892303c607047919ae1b08354870300341c083a28c5f00c431743bb80760eea334c3bd07f70d841f6c3fb07da0c72333c151029519961e082248cc70d543188274877703a406443af875e0d541dc840886f3089400683bb08020dda1a6c1b706f10d2e1a6834b0c5119861b0831c815302a4060465f807603a404a43eb88020faa317c6210249181607480da8bfb0a34112442780ca17f2211c1b502491076317814a8727108c213808508390d76044800d0c0a0e4a050c18101410cb60db81db024a09c62f18146830b09c40c280a2859b0cb4166835c8cbb00ec046465b804a046232cc28904f5195e019865281eb0bf417c823481bb03d406e46558532030a1ccc37506e60c2a1c5c38b0731194e00e80108ca3010c008464f82ca116a207c0bb002110361d086090319102e06580c6878b0084008439786ea0dcc09e830a871306c4012811a86430fe41e242c3804600420bbc17704ca0c82108c40d081507961b8837505fa0bcc10c821102ba092c18b40dd8586079406e83970712103c1ac464d84ea0f5e00683d707e20dfa325c0e901ad192614c822a8c8f010c1154645856e09ca089c17f02260512320c2e30c820a02316c1610c59190e0ed81908c830f941eec40d07b906ce08981ed036511462288453043518fe0d48135023118f61f883aa8c77068c05845fd847217f40a5463987920f52203c3e3080d18de00a84cc8c6b17841e3463387f60e4a1bec39306fa0e7c090463187aa100e1fd84028c5f17f4300462d8c4e18ae30183a6888b058c0b3844487830f8c1e04629847a17f40a6462780c205840a64387870e0eba312c3ad070700341c0c3830701188e1c383a48c430e94112838707850e46200839086f30de4092461f80620dd41b98309061608b4097822102420f041f183a28c3b04bc091461b804a00421e9c275044a0eec20083d287930fec1e44619836e0642307c1b7051e183a30bc035002118360c7860d04e50f661f183d88c2b0fc41eb46138062048a308c1630291183e13a81910c1b0f641f183b6873b00b40b3812486f30e741bc83b10321182e2f083b08c130fc41da4607801a0f24302c3fb06f5024604d80330121180e2f081208c03019411d45dd80ca17722ffc5fb047917f61d685fb87c60f322fcc03f002117de12885f5847a08942f9c5e9078d17c601d80108bdf00cc00845ed8bc605322f5c3ad029917a620083ba87530fec1d445e78062179609285e3874e1786200839c8bbf094411245dd84a208f22edc0310249) (q (ReplayFast.packedGroup 6 0x1954026847508b2092c07d830f088a1954026847508b2119c0ae82ff042e082407f82dd02da112c0b08067051a01a406081b5085a18ba034c30f02ba195402682ff05ba085c104844502da1164233844b02c2019c13b800f0c19019e2258475020203ec07f843d018600d435b8437088202642168424809b19540ae830f088a019c1588213020203ec10782ff042e082407f806b08c6114417a82dd02da110c1298069046e02141e3828d0bd2178406280c308d606d401a8613086a012c026841280d3040407e823f00d201ec21d42f58412084c107830f088a085c228865508c603ec07f824b8076030c060828d036a00ec08080fb0cba0c2c047406b861e11140358217041205bc07d803b02020232035c30f02ba085c104844502da111c07d82ff0caa0b7422282b1020203f417a80ff01aa075c1be843d018a01d430b81b507ca094c1a58161086610e4125806a87cb115c1c9c3e50c4d0df632a80fb01fa0bfc07f828d02ee115c016862702c20e9c1d685e1024a17ec0da860101821b4411f8069001e05e421f408584a60ee42f9823681070df4043408182620482037c68d031d01ae08080fb00d202641c94069820203ec040806900d601bc20d8085083d01ae08080fb01fa105c042841480d303ec07e806b010601a42144081883201a40404419820203f4210806f083111b612b81650cc110b6129825908f510ae33a83e58bc619f2185c15f0615020607d80fd085a0204215434d806a186a0aec30f0c760572176c2ed05ea0af210ac215029105761f28217041e0d340ae43e5829e08fc07d80fd01ae035415881d707c9117e07d80fd01ad0f9622f841d08d909d61f2827482ff009432d817f02350b6616c827c825704ac0bd812c89f7060c05244f989f613f412884f88da300d4060417382fa05ca0d2c1a50da10a1e143827a8dc3058c09046df8216063a1f7c66106c20fba0dcc1b9033e065202cc035003a032c02c46dd8392010409546bb8236045c0cd812f0d751b6e23c829b03861ab436cc0ad01890fbe1aa840507dd1b5e1e386d587d61982369c0d503f60662368c5ef032d0d3e15b834e83eb07840fa80d68d9f037c06b46c98b0a059c2ab464f82c2059c2bc44078c66193a03ec0df00f905de031840681f303e40bb44458082111202bc01b013600cc02b469982c20fda01bc13d006d0ec60a1865a86d31b241b4436b836e19f21b4c0310bd2178411086990d6509c60188163028f09c40cd818f07620ecc2f083a9028e0482138c119023604bc0a7827102410d461b4836b06a11b360a1802287430e8419c42df85be0d92365c36105f11a6609786988d930c7c18d44bd80ba12f2363c0a3027e008a362c1650299064603281db03211b0e18c83548d830adc0ed834a8d7f019411e469b805a076c030869a8d730adc30fc0630c3d1a8616f836689eb0184350433d8d7e0cf2208c06500c613d21c5c38b08210cce1a383328d2309340c0467382c60524339812083f30d1c19e41378d2204dc08c81f9022d1a8601686b884030804350469b8c4a189a124c1b50d35091e123824880f3053c03c46b987061ae235fc34303fa1a82203c253080d01e611f80788d7b076c0a645fd849a17f2234c46906891aee20681228d730eb433a446986be0c72172c1b508d1096e17282f104b508961478224849309241804401851a1a92059c0df01650b2e17882cb02f101f603a840100f91ade07e810100e91426146834283a707c40f9869a837701040dd81d3025500de01b812a85bb097416b82dd04f90a560ad8155043508c60e081948453010c118829504510a4e149827887af0ac413e436d87ae09ca05bc0a7016d05de1b681768417018410541cd839a142220ec06508391ad600d861681bb0dac06e439980420e62359c03102411abe02086ae8cab010c32a413b808204ea358c2b1051a09f2357c1c902591ab60e181948047008c0ac81168d570b641b3433986c20ce21c6c1a7032d0c260a1811685c70d1c184429185c60e3414846a983ba065a33ac0610ce9194e0b2831a8c63029c3264269845209a4115420b8416053230fc02704ae181a05bc3b307aa063c139819b04fe02da2f7c1f10236194c08c459f803617ba224c2730c620d4a21ec0fb01fe003c061434d820203f421e40078016001c1a6430f81fa03ec10782090c3d0bee116812f061d019e236806700c60bec17682ff05ea112221ec02100ed019e01d859f00ce10f4008459f8d52167a32ac0fb01fe1952198c34706611aa6032805d0881167e21d805f08cd10f6010843c83231a340c841cb839e072c095459d8046056408d40a1846600e4113405980aa016413780a08a13072c08c42cd82ae054c10d41ef83de0b32283c041038a04b20fcc12b03f2072c07a45058a0a141c12b82590b39141e2d082530b3d1416284850504a2141a31cc2b70c711a9e02282268d4b011411546a3856e09d2350c2e106cd074e0e980c087a70adc1e94683827a1a82331c25704790fc61f883ee8ca707340bfc17f03d2086a222c0fb01fe111231dc02501fa03fc31d462980c2003230fc1e101a9183607e80ff016517fe1c0812288f30a6c13c40b1804202c20c0c043053e08aa0bcc07d00ee060405140f581ea05e2180c0f50601086e07a821a88d700bc11041478ce6051a234c15f07ed) (ReplayFast.packedGroup 6 0xae632c83030ad10a1e15c828689eb13442cf849c834b03cc1c185e109e902be2f880af0c950636098816304a2069208fc02900ca0e0c1d683a30262054408f818d029518be20f839b84261a240ae429f853e0eea0c6c1890245047e0a88111870606341cd8269023e044207dc38101f5015e09780568c570a6c2d9447d82a2085222bc04307890bee181859685a7196416982ce85d70bac17d83a3051a17ec13e82b105c10cfe07985e1036e115c1ac41f9868e07e423e833e8c47043408483e48bdf17bc2114369846a1272116c22d0601059e12c816706d100e600d80390021188618185ba8c3700b412c866508450d76030802d02c20d72195c061065503ee0b180fb0109108e1d183ad0845186618185c28c2f0c0c2c341d583aa0c4230ac029005a1212309c303095118361818512890f00a4243460b8052128227ac3ad0dc20414308439d805a13d4082839c8c070c0c2d845fd803213322f9c167048d17be2fd86be8bdb00842f841c38cb2070c167447580ca0adc1288163006208f410a8475078d17ae01485078262119a27ec279038609ea0c8c1db0321070e14681c289f70adc303421f843e1a8a22dc03d02d21a120c8c027002e06421f3c4010d450646032819107ce0212172c03705ca1a0a1e6c3cd0d7d0c9635883b885fb063c17e83b3064a116a0ccc25108d20f1c35f412b8256066223dc28d0d450cf61a3833c88eb178408286e0867b060414f833c81f7075c07d446b804217e2234c16304a20da61f5836888cf05441ea446380ca1064326824d051a191a22fc25104c91166098825102c60a3c0d24457820e06321fdc03102c6094409283fb073d015e116805688a317841ac444f805a10a209cc6dd0d5e1ab40808139039d10061268400889b005400640f7853e03da17dc25902ce0692111c02506f9065e01281a3032d082601885e90bc2088c17d8122832f065410481968897072401b43e387c61932125c2530695036e12580da841b081c10681e08893079c0f0444782a21a72222c42d0ac50cae0b28084864f029c193832b089108960178224888705441f2444180ca053221fc1310a8510f60be843b83e605ba21cc6190c160d6221bc1b70d390fa601d83e887830f0423544358c460e1c21144338866006400a848e8867130c00b847e826b15d428181610ab904ce099813502b910b62b682b70ac90a7614e82d70c8d109e12684268853018c1c1442782be197a212c28d0775108e31386770cf9101e0d086a8872700bc12c866f06110d260db81db07250b4e146834880fb008403e412784da049a04ac03b0129073e0e782d2873b01840b0860301e5025e12b8165069501c604b8070849309243214343873a059c0da84688463019435e41fd83fa101c27b41fd8d9205840b2856683830d1c0fc834303fa1aaa068c23103820342210c1c90ce10a6601d82988653081c194429580ca0a52134c05d04d1020e0168082848f018c12340f185d203c220fc1df0da5099e173826680eb008403a4237806a08da20dc0650291099e16382668833019430344078a22058c27f421580ca08520d2c031034907760a8840683870ac42fb41bb80c21a620c1c3030b9103d60f980f4824f0b1c16a816c81ef010c0e180f7020102360df804101d206ec0ee819903be05740938169030602320eec0e103ba035205ac1a7032e0b3c05a8658882f0c240b284158daa0e9a209c00b0012058c2f686e0880f00c41ea43e582c219d4016862a8253011409443d58dc2178c17a4359836e048a177c0170c910b06160835885cf0b9c17782bc865f01040df80d10329003e00781c90899072e1ad832e81a303440cc412b86860cfc0fb86a081a304ac09681cb05a502c606f80b0816b09dc06880b48717032c368437d808204da1bdc1a70d590d9e0d3819486c7069c1abc197032a075c0da839286930ac40bb434180820042198c16b0a0d07ee0f881fb01a90ca616981ff01a90c3e0ed83b48617197c2fe83ba85c3018c33140f784560d1417081f706cd031e07b80c684cf0b5c133816c824f05a4093430980c21b12180c25308d50bfe135816c85eb058c34f41ed804a07b2176c395072d0a6632e8299012909be01a867a80eb037c03a405384de014c05142dd836e0632026c04d0d1d0b3e1448278855f16d40ed857e85230b3c14841d5855e07541a442d383ce07cc0ae42cd814e182430a8405031e09cc1948352854f09440b1834a853309ac27d4295856e029c0ed863904e60f541d484030d8605320ecc0e90181039e0ec82d303b6039c1c5836280d304c400b806884d3054400c86250d3d031e1538376815701040e4829b08f2031c0558010818700ec07480c281a71b6c14d810101a609f2125c0d7045307ac0f04201808618f4227829904520b5c13482b902d904560e4829f0d4a0454022812d075e0c1c1008340848f095c36b823c846f032c061418b836e0494305818a843706d432141a58c421aca026c04d034905fe026817e842f01341234137809a04da109c04d0529083e02682cc841301342f740f5809a03d20b6c04d06010576026821a8203070c0cc40f181e21a5a07fc2bb04f903f615b823a81f7108c0cc401f803e0c22042c3830bd501ee203837a80d70d5c198406980620e04359406782a2109a026c45f05da0c3c22280fb01fe))) (q (ReplayFast.packedGroup 6 0x91e01e83c5015200f407881e5057a0bc4001422781d20a620f2c25b03c903c616b80f080ab16dc11485928037026c00d8054843b0174333421b874204920fcc065043507be1dd829b0a91071615881c483d708a42a6407b804e01ea0f2c2d7057907160ed8065038906be15b81ae838b0a5421386ca837f1514292852f09de154411a867b004e1242001c0030cbd05d603184b682e7176c0fc8227073d05c600a84c480f7016c03d413d84a213ea05fc4350bde0f0c1924005800a14fa05ac367059e02fc05a40d380760a6c23b8478800b0014291403785060a4a002c21d0a7604f40ba806504a200140df8171060a071406984fd05b200dc0b98165048e10c40f2851c806f147c01b86b103dd05ce18284f102e613a20e2c251038906fe002853b027a06fa0e2c52d0a8613b40ed863b066a025a0dfc32f04a214b42a184ed03b602ac31d419983860bea054c5f101d200ec302864b03d607840f880a8827b14ec002813d0cae123c01580d30a82150c0b9808d0a3505ce128816303de1ac4334413d8a76001429682510a8605cc09e851a82e7076c16f82a7036e0ac41128540827b17c4296854303b6003c2a08361079a034615880af815e09ea024c259082d003e14d800f08f10016002853e806f0c5c28f4005800a14f201ac1db05c9001629180050a7600d4024851b00620f8a01ac5230a7600d428d816305f100d601a844b000900d629d825101a1007600e80cb006a00dc09e8683038a05cc02a40d180ca0e041ab83d30a8501260df8036800b14fc291853b033213b40b280d106b6001402482f98a7a094417c435b891e146c015853d04a20ebc1f6837081a314ec0cc84ed02ca123c015853d04a2034417cc52d0d82150a068c04101a20d6c2a14199891e00ac03280e905f2146c1f183af0866037c06b82b103310f8e28d853d07c60fb6080854303ae0adc15343e384a20dc21d7c065070211a407942f981d2123c0158251011a0e0417c85f706f20ac4367843285f30a3421083568273059c1d340fb83ae0e32024c2f9091e150c276825900c205941ad81390a36012407d43718a36150c0b1835a85330a641b8438187f214f21afc1b508490d6e1ab86690a810d5e29e828f0a810cde01e8010866b0ac4112c29b04f907be12886bf078e17841538677044907961ab81e503de10ba18bc61b09e50c1e15b8096811701d40458680809309640b1802b086a108c1e18395044201241cb4305805e00c427442f9805e00ac241429583b60d841e6407b802a01ea10dc05d098904b61d681db029a0dfc0af8609043604b2113c35f07d908960b185da84330964112405f84b2194a001c69507d1000602181690452029c11a8001000612ac2e98029056e064402f84288007000c0b441e9878a1382001c229014e000c0148109078a1792001c1b7046a12b424d82df094d00060008003002e042425541cb88d613da0d7c063004e06461f1860682d305a42ab8065046a12543378229014e08042b6842d03b6118c01384f70bda13240a8869d029606d41d683bb07b211ea0b5c60501d20a741c041698802011411480a702d216142e585cd0322144407483c5056e076c03280a7046a136c094815102be1a740a582f9075a0cdc1ec86a282d3100411480450606029c0d785890b9e174c0c882950a2a09fc07483c50276174c053823509be04a40a8815f02d205ac34e86c102ba06d412681cb075e0c1c35341af880208a400b8303035e08642e8822904320114053823504020f14270815104d2145c09d80e90252057c0b4816b02ba0d6c070864b01aa0ac414e82bd058e0b140f4821503960c5c1268305044d086605381db043106be05382350b0e162c15b861f09fe011410083c5027603a4094816902d605741ad80e1035e192c14e82bd058a0cd2134c165004e09a2214c3c509bd100611a84ab0452029c24d84ad03b6129c10cc2b706c2086420083cc867f009c214410982120cfa1c0c2bd05920352114c20103a614f2094c2990251074e1c0806503a60804342845709ce002411481310606171c26c85c303b6054419e814b0b8a11441d344e7802e01941148131005203cc2f086e1023e08042734229840215920e9c38100ca01140c382010b8e076c08a85c5078a13640a8814b074e0eac1f5840508da143c2e0836106aa0ac4302864b03a608a2236c46d0b811a1611a820109490e06100858286d700b41c0836a828f00b40a3442b805a0dac215838084930eb41db8249046119f60da838a85bf058c16f447781d211da2f2c06500be13321b2c01300210b7e03281db046217941fb424982be092216cc2df05b20d9233dc1db0655051e0b08146885706dc0098005000210ac0a786ba8c6f18dc24d4675892a005426446738936005c29146718a5a005c24e466f8cf2146a332c4ad002a1382206c15906b30e6403a826d0d8d04260028001036e0424087840d06b1198e1d183ad0ce519561c38674835306a432d44b780be12da323c28906e90bee17d852c8973017c031806509710f5e031806509fd0ce63238542848f0ce40b2828d07ae091a324c1db012d04de01281368653081419445fd8bfa148a0e7c17b039d191e18185d087e3185c291433984ae0ce433b841686730ce41f8846c8c8714fc2a0863d82ca091a31dc53f082e150231cc257082d) (q (ReplayFast.packedGroup 6 0x162c15b8031032205dc071c03b01d2035407182bd05aa08dc07841918b1600c4302817783ae050405982cd04c207841df8589038e0c2a02cc07f00b201120b2c0a7056e076c19382cd076a0f2c1bf806d023d050e0a18164823316041288584818f0464063811a81e7126c31b8589005203cc0db82dd0bc205da0bfc5f9006505de0cd861d0cb505d6014844c818303a401d80c080b7058c1288214806700cc02d40f5814e09ca059c063004a07cc05981cf01ea045a02cc637003e050c02c417184ae16ba0b5c09902d30584331825705d9059602c81168283080c0d680b281cf00b40734129825218d4370412d8bc607aa094c2b70bb9016e25c805b0a01047e15b86008217076c15b82cd07560382073c031090d031e0a7812f07c902fe100862a8167018c0bf403380c204b200dc033003500060818000815f0084059400f801e004a01ec03d0025018e0a081a88007000c00940438032047a006c4ed001a02fc29e400d815e001429c853b0252031c11a806300860032031c6710a86148c0ed8164801b018c016800d079e039c15b82e10a4e1a6c29940e78a56154c0738536808708d401680a70a6e1234290864f0a66010c1e282b704ae042c26041658a8614fc1838522818f061c07b80c706c6149c29582b70be5039e12b816100c600b4195844f06d60d741f980e7063904a60028539005a14ec2a182b70252115c0318043046a10cc0c841298a4614ec2a182b7014e0bec07b86428217026404fc09f0d7d03860b08230818f14d41b18528810f0adc2f740838132018c129802f010e020c319812f077a08b418640bf800a05aa057c0130a3502a612980be813f0f1c1c88396811301940e14013865e004a033c09f00e900d61c383088027004c0028034808b00bc0444013803a01140098340808b0114281803500ce01140548063005e06642ca40a9806a011403385950b260bec2cd8295056e07241a3850902ed019e2c88045806a02a40228067090a00ac057850f0a220f5c0e140af8a2e029c28882b704a20f5c30340678a1a01160548035008a0b4c02280350b0216e42df81db009202ac2de4045806a02bc03080c704a6011423784710082171c1e281db09b2019c10e824304820e9c1d685e907d617ec18083b908da08f41528290808b094c01780a7008a106415b85cc818f031c05385b6818f02bc01a802f00c204ec0ed85be815f02bc0538582815f00d4017858100c6094c3038583056e162a02dc05b099d02a630680a90c420c0c30b85d103b602ac2e786390b9102a630680350c2e0c0c30c80450b910226031825309f501560ed804e808b00bc053806101e60e4431483f5078609640b2832b04320c740738088806b011401a8538808b00d42968687046a080401a8045014e02a2022c0c7040200d402280a901c2015405784c70a9e00540d7405589d6015427740af821602bc00a82b70c9212fa085c6b9037d0386248848b00ab05d402a8248818f00d42a14055856e17ec1ec83e7047900d602a858f00aa142c01a80550b6a15fc0ed85ab0c060b3c31586390b5d013e1d683b7031e042c0a5403580aa04a402a804f01c216ac03180350afd013e02a816901c216b418184a1002e009c15b8063067e003407986070c620eb41ed83cf070a093c12a864504760a8c15f828107be0f7419083d1045e091404c81eb009e119406341698baa12bc2c68017004e01840ed813b87061a4c1db86de8253029c2d6411580c2114a070c5b500ab038428180e10252080402a859b0b220adc08a85990c7a1652094c57501c304a4070850c825b019425e4129840201540b481290b9a018402280a70276005c01382ef025904ee11a813a825308d40b4820102e204a40ed8309075a018405382ef027505c60b48235040208a40538045027609a40f4416989fe08d4022820100aa029c0b4849b002e17340d7858082d3080402a80a7046a04ec00b858b0d72160209dc4a301c3045400040dd86ea0ab405840d184020152057c171092101c600c8168801f00f4001800f066d00f60388003007a08042c7403d800a000c038845b01a200f409d8331015e057415880dd078a038411380d502be075c14940dd808e1a0c0af859509ea15d4128847c80e3000c03880dd038b08042bf40dd81a201c414c80030402180c2da85af0b66071432c407180e2161406882510b161624074833101b60ac414185e5047a0f1c1f5866102be1a0c113407185320c0c0688003007a0f1432b822702be01c42e881830b9e08c4128841480e3195c19b80130606019432c82b1053a076c118834b075a0eac1268251071e101426d835302a20fa406e8070853b12b42e6802b03850a66002800302d7080429c40d18b22160401e83c50006080414c80d10b7e16f42dc84d703b605ac0f540d581d2035214cc0050a89091e00b84a28453176411485a683d7076c10e416b85e619aa0b4c05d0c4a0872001c08d000504a611485b6815307ac2984003848e08d4235811501d202a409482b1053a057c0b582bd03ae0bc4001824d02d20a6416c834b0af20fbc2bd42d98b420fbc2d142998afa0d2c2d24293852616520b4c11d053205a42dc85bd07de16fa14cc53f0a820fbc2a142958b36166422f8590852715d42cd859909a2017436542478cae091a141c03d078909ee0c180050a8d) (ReplayFast.packedGroup 6 0x16442ca806708ea164a033c2eb014a041432a405b80360054006805b0a1a0d8c310405f880e037c20f815d0426019a02dc015001a016c02f83630c05017e00a805f06c60ce202fc0a904a605840168435084617bc03783c307ea0e5415a82b306020ee41cb82a50b8203e402f405b8a1602242878015001a145c15b805b097600843068367034e103c058405b802a00340a8805b0a21022600a800d016a1832043c3030019020e311839c80df094c043401b8106006c037858f0b36164c2c882b70b2a016c08280f080df006c00a852c8037020c044801b0b5a16d408e85ab00ca0adc04585b3007616bc0b186cb03ae03a430280d503ca0b241f4865f057a05f416a806f02dd022e00d837b0c05015e1b384a8803700c408e808b01ae006c2df85bd051e015c2dc8163043600ec33481b5049a07641dd83e90cbe0aa404e82a102de0b540ef860480af022c06b801b0b7a0a3c2df803100ae16e40b1821b01d219f202bc01b09ae128c09881dd0b71006e04580d7023a00ec07080e700ae026c2e585cd04ca0934048808f019607fc0b7817b0035039e01880e70ba61734270828f02a20bd433685de81cf047415b80e709be172c0a8805a81c3035c04580e101de174c2e68459095903be08e80ef026203c42e5818304ca09341f4865f071a027421d40f1806204a2077c4ab08be129a070c031023a038414780e70b9a063425640e784ca09341f4865f087a038a070c4ab09be141c2e540d781ae0dec31040d7811604040eb801501ae0a9c15b837b0671035e1bd8182811700c42e385b7011617142e0816304a20fec1af8668811717040b182510c320d1c0b981b50255022600a80e08107195c0458083016a16442c780890b29022e32b801501c2035c073808b0789039e03286208117005407086030306020c0b18613026201a43708413073e075c1d48149029e022a06bc0c90096020c00a80d701c20544233861102620e9c251846909410386002853881af005413d40c9802a137418184c2818f06e420380df073501e6146820880af09440b1806500ae0e9c1e3841b00f208e205fc065061d02ce12983a4814b094c1e183cf07721ac435f40578bc217a4018822100ae1aca04fc03b0585020e018860a80df06f4064406d83b6018603783e10d25016602585e50b01013614d81c104f900560cb83fd0029012e032802380ba135a00ac04d0046005410080e70aea12742818061002a08042c780250b2a141402585908047005401182010a16145c036811d0a1a07f428880f10461008e00a806d0402039c0128161018e066c01182af0c4e062c1d385b3017e17841f585ab0b5e01641a1402380da005410080e70046128c25684a702720382011c061002a0804012802303b616fc2e68059009705a4175866300960f02011c161004a18b4313812f074e045c01181670626136c04185b880db126c00a82010afe13fc012811d03fa16142c082eb025e045c01183130106133202cc25302e1013601285f0802b009402c804d00b20e240ac8059002a01b41c4814f03da04bc1f280a50a1d01b62c1801580b206c41c4814f002a02cc03680d703da04bc1f280250a0617e404f858e81af0adc032832303b6029c20e814b0c1e0eb41d581b70bf60f6420286bf0d4619141a8826305a209fc15f82a3066611cc320406d80b207b409780b30712053c0d883b100da134c24f802907aa16a2036c05903620ec40f6812f002a02cc1c4814f07ca029c33280650a2e12b4014806c816715d400a80590b160adc05381b10762133424d85e502ea03cc1ed80b30665005602c8581002a138c0f6812f0712053c0d883b1096600a41ea85d6802b160402c8389029e06c41d884d70b2216fc251805d03b6029c01480150d2502ce13f80f480ff068c2ce406381be07d406c405980c601642ce81ad004604fc0ae815900fe037c1cc80ef0652035c133809480ff007c1ac406d81661a4a02cc197004a0164036858f09a2164411a817f0bf212740148575004a140c0b5859480db0164012806d00fe17e42d8407f804a01fc08585f909a9042e012810b0bf216b2085c05d004a029c08581db023e0adc16683ab0296053c08d819b05f9047e01285f90b55042e01285f90b6901fe01285f90afd01b602c806d0ba2170c2c385b109ba144c05382350d360054254406d8066016403f806d09ae1364270810b097501b608e806d0b8e16dc345850f0b5a08c40168349046a0e9c2e284a50722060404c824d072d01b6053813503b6050415b82cd07960eac08f86270296142c03682350c2a0dfa0a0c50d0b561a6c11a8015094504d605385170b6a058421582350ba612b4348807a80ff16042c1857f0b1613fc0538235056e126c31b861f0b09016602c85d10b2e170c2c385bb056e076c15385c880b30164268859b0b22164c15b807f013f15d404f80b383ae038a04fc5910b26166c15b82a70b2901fe2ba8031023a140c09a8253042a027c0a78099003e127202cc02500b2136426684e1014e076c13884da80b300c402c807f0286029607180e9028202cc0f080950cba081c0f8826b07160292071c0e30c09050e02e85170a1a0594287407f80fe029c2e385b701c21704078c469074d01fe0b0807f004a051c0ed85bf04a601ec0a184ac80b316042c1858b014e016427f85810b06)))) (q (q (ReplayFast.packedGroup 6 0x15ac072828d08f20314056859c807b061c0208137001d00de0058201055e014a00fc495003e15b201ac02500d9002e0058037004a17c400a803d09ee017c2ab856b0ada076c0248566801700dc00a803d00be014401285f109ee094c0058225056208f42b68557079e076c01a856680bf00dc01285f1002a08041be84f70152080401b8015002200941be84cb0be20ff424b84f7013215642b180090ada08c41d3839100c60e5a01ec223006f00f401b80d3001900de01e803700b7080423c82890c0500f60c3803d006e016c10083fd0ac216bc0b1808c80b7071401bc00b0012061c0078037013a01f201bc05b02be061c007805f000a0c0c2b481fd050e00dc32f863f01020bfa02fc05b02c6016c0c3800f000a060c0af800b0012196416782b1051a07f42dc867f0be9016e04a808707fa016c008848f00120c0c049847f09520544144805f08f212aa04ac3fd00b6126a043c05b030e003c0438557092a158c2b681db0cae13dc12582b10571021e00686570911016e02d8187001e155c02d80470129016e005800900b601d41cf83a9013a021c0a6409d8606161c2c281c30b01016e0c3800f00fa003429d808700b606d40db83bb0536150204ac187001e146c046800b010e05341d385e90012061c00783030ad20b3c14685630bbe159a046c08d0016021c0a683a70bc20804250800904021584100812500ea06d40db81ef0019024e0058087029a0e9c2f0820101260254049800b010e05341d385e1030e003c2b686b3087e12b204ac4b10a96023403a856c81270054111856c810f076c043856d0123088c046408783b6002c0048201010e16fc15781c30b99021e00a8338805f00bc0524081852e03fa03fc0390ab9004e10080130aed014e2b080530a1501f602b851880ef146c045852280eb00a40404073814e1572037c011099101ae12886070d620de2033c01101c5018e05084f880bf0cb401c4053837600e2028c0150ac5010e0218038808b00c4084402d80d615aa010c09d0071007618185690072185a00dc01500361482009c0390abd004600880130162031c03a806f00ce00b4340820d0bda028a008c01d0026019c1cc8075002200b406f8021058e099c0b682db0d0211241038329008a031c04a80a2808b00b40098075003a0e64010812700ce0b1c0b680df05b61a0422481fb0189007606e801d004300b406c81e700c5007600882e6802700b400e820300c6008406f802d0022004c001814f0562017c16d868103ae014411f801d03e60b5c039809300a6194400686b5008a091c2c885810b6e1434053839c808b107433984ff0aea160c2c580450afd014e2b1841100a5014600e805f05b61a040f982d505ae0ba406f81fb004201dc03e86d901620254028817880fb008406f807700fe02ba02fc01d01be008402f82f1058a0b1c057837500ee0ca403e807f80a2037c010865f02f101f601080df00be01f4235825a80fb0bc40bc823504b9017e00e820300bd014e11d841d0792155405b855a803b008435a80130bda004400180df00a6044c10980cd03a206ac05782cb05160bdc155801d02f1017e008802d00bd01be05880b90789017e15e806280a702c40668212803b0c5418840138bda1b3420640118bda0ff4009805f004200441448285005a037c00e815902b6055403182bb04ee085c03b818500a601bc10280eb03f6051434080c503ee0d140ea406f82aa056c016815d019a02c40d981d106210076016839900fa085c10382bb01da036a009c013003a02440ac820700f9019e03a826d0731017e02f80ae805b00b406781870ac600e42c0402d878a00b40ca80bb0161017e0108011017a09e2016c1a1033e037c010862f019e00b40d3856900fe021a016c1870072019c27f802d07ae01bc2c1807f0a46162c15b861700be0d9c24d81b508ae04c409180b30afd019e03781870072162c2c1846b0afe019c2c4811904c901be0c3803900fe01bc1f840cf80fe0a0c00940c98bf213da063c07500a3014422a40ab8bf60f6413a40a984be15c2050c0a10ade095c2b840a184b2094c2b9409d814e020a022c0a700890246012836f041e024408b401f8762007c0cd814f017d0236046800e813702ac01e408d811a004a048c133041e0ffa045c187007102260a88437007100be017862880af005429140398036115c01c801b06d2022401c84d1005204c423385948073006c22b801b011200e411a80570c2a0c0c04580910262110c2338510812312141b184a8811712ec1b184dc80af015c01481310116119c0c18367071a06d40eb81230bc60872045c4db0192058c370839f0752024426b4057860600fc256847f02a2129c251816305ea0adc1d383ad042a17841ec824d0456015c14681b506e61a8a01cc0890036022c01c801b011208042e084a50c32058c014813102420e7c2db83a9012303ec220408b84020244045805d02a2171c2e0861902c618440508233074e09341f5831b0cc20c7c17185c4812308042e084a50bd61362047c02d0c59022e10084d881130054296801b01120054006803f078a005429f80150a76150c15b816303f2003410080f701c615040eb86ca8113006c10080150a7901be0d3864680bf017c0cf80cf0161019e01080df083e031a02dc5e70881006e00d805b0a060054006859b0b1e) (q (ReplayFast.packedGroup 5 0x124a00dc0150865004e06580c1018606d419d8078801708d401a40098012024402b85568013001c230800b002201640818003001e006c009849b005200242c58581056e0db432682a308ba13ec16884cd02ea0f3c07e82bf04820ddc10883830746102403a83030b0a0c641a7835503c60b0200bc01100b1004e0088059000e002c08180030012003c008801b046a00d4018858b0b0204f42c240098012029c2ba40098026001c0818003001e162c0048367071a0dec0da81d70b02162415b83fd093604c4091839f080619ac2c2400f8aae00f4007803b0ac608d4032801709ee007405380450ada076c027809705de126200ec00f00fd005e007807f001e00ec01f856300ca00f405380450ada02ac02a400f860615a42b1800f006a00f41bd802f0ad5003e0c3801d0ac6003c01e802d071a075c2b682b70992005c2b3402d800e0c0c2b48557088a15b41c681a70ace075c10e83ab080a19ac0168352808b158c15b856c807700ec2b14041821a043c1da403b807600f60038564807701bc01a80730aba00ec2b682b703d60eb42fd83d9043e1afa01dc55d00e200de0ed856c806b001c01a80030ac200dc01a8538806f16ac2da801109aa15fc01c8037014e010c0f58447075a06d425083d908f6102a01bc0070b5900d604880150ac100be2b6845f0acd006e00a85fc802f025c0e54013801e005408e861700ed003e19785568017160c003c00b000e004c00781870039004e1978006801f065c03b400b816a001e003800f0016005410085608017001c100857f0036001c0078013001608042da84d50a72158404480170b65006e003800f0026080429c8561002e16cc0db85ed006d005e003805a801f088c04d4007801e00d40038004801f001c100801b0aba001c1118004800f003c00380390ae9003e081800f0aba001e01e8035000a0ff40038557092a002c01580170ace158c032806a800f00bc00380410bda0162019c05d00ca1392003c035000a0ff400580070b9a12b40b1806900ca16fa003c035005e00ec1fe8365000a00c400581db060601c4003804d0bda1372003c00b03b600c401984a70956058c00381a4806700c40ed800b026204ec03284390b7900be1fe8035000a00f4005802f006613fc24281fd0a2e01a40ed80070c1a013428a4033806a0014017800b010601040088032805f00f427b83fd006a001400585630aae19e40174041806a001400580450b12013430b4035869a005401e8557007a00d40328050806b005401e800b092a00ac2b68041013e19d401a4041802a15b40ed84950056159c00584f703fa0454024825900f6082c1c981b50992) (ReplayFast.packedGroup 4 0x76c025813a803f002401984e50033006400f401d8022003400e8025006200a401a823508fd009600780090006009403280a7004e076c05f810d0275009e00e84e0804b003c004801d00ca009401381db09c1009e00780090006029c087813a804b003c0068003033a00c40148035046a0cf4240401d801e0024001800d00ca029c021801d004a00640188035046a0cf425440198012003c001800d0032029c09d8189020e17fa012c0030012003c00680a700ca010c0a880bf003e00c401a82350959007e004800f001a000c00c8151014e044200ec30300050056006808b0011003e006803900110036048800f000500160818003800a088c00140058012000c00e859d000a068c03f4005800e005400e859d033615940538005031e0ecc00480070ac601942b68445001900760038009002a15942b1801d008e065c2ae80a7003d00760048015003a001403f81d7004a068c08d819302a6055c0e681bd02b900760038009002a125433a84c900ba159401281970aba029c030802b004e032401a400d80120ea41e48403029a08f41aa83190acd001601b80088007001c00280030a350016003853d0a7600140eb800700ce0032002c009000a00d4006803f046a0d94032801d02c614fa00ec0090072029c006808507ee00a40da81b7053e))) (q (ReplayFast.packedGroup 3 0x4b4091400b801e005c00480030002010409d4001800a00340078003006200d4000802909460034018800a800b0024001800d000e001409880130032004426c84670b8100160038019000a1292009c00d0006003c00c8031006a074c00d4005800a000c004800f002a001c006801d002200642e384d90a1e03440f5803500260e9a00ec00f001a002400380190b8e076c313808f074e04bc2f4823504de16dc11680348033007400c801b801a00c401a8235001a000c0188035060600a419e84b4803300340048003003a006c00c859f0042143200cc0090046006426b401b803a0044007800d0006002400d80a7003e) (q (ReplayFast.packedGroup 1 0xc00481db001d000e003800a8003001c00b8001001e000c084800c800f0ff400280070002003400780090006029c2e384a50b8a004409881b709b2) (ReplayFast.packedGroup 0 0x6001400085d28007)))))
set_option maxRecDepth 524288 in
set_option maxHeartbeats 2000000000 in
private theorem ok13070 : (runProg 5 (evenMask 217) (s13070,get4 s13070 0) p13070).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit333356.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1_R1_H4_R1_H2_R1_H4_R1_H2_R1_H2_R1_H4_R1_H4_R1_H4_R1_H2_R1_H4_R1_H4_R1_H2_R1_H2_R1.H2 := by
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
  have Z8 := (m.upC 0 0 [2, 4] (by decide))
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z12 := (m.upC 0 0 [4, 8] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z19 := (m.upC 0 1 [1, 2] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z38 := (m.upC 1 0 [0, 3, 17] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z63 := (m.upC 1 1 [0, 3, 9] (by decide))
  have Z64 := (m.upC 1 1 [0, 3, 17] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z69 := (m.upC 1 1 [0, 9, 17] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z91 := (m.upC 2 0 [3, 0, 18] (by decide))
  have Z92 := (m.upC 2 0 [3, 0, 34] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z104 := (m.upC 2 0 [0, 18, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z116 := (m.upC 2 1 [3, 0, 10] (by decide))
  have Z117 := (m.upC 2 1 [3, 0, 18] (by decide))
  have Z118 := (m.upC 2 1 [3, 0, 34] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z128 := (m.upC 2 1 [0, 10, 18] (by decide))
  have Z129 := (m.upC 2 1 [0, 10, 34] (by decide))
  have Z130 := (m.upC 2 1 [0, 18, 34] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z154 := (m.upC 3 0 [1, 7, 35] (by decide))
  have Z160 := (m.upC 3 0 [7, 19, 35] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z172 := (m.upC 3 1 [2, 7, 11] (by decide))
  have Z174 := (m.upC 3 1 [2, 7, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z191 := (m.lowC 3 1 [2, 1, 11, 19, 35] (by decide))
  have Z195 := (m.upC 4 0 [5, 6, 0] (by decide))
  have Z200 := (m.upC 4 0 [5, 0, 20] (by decide))
  have Z201 := (m.upC 4 0 [5, 0, 36] (by decide))
  have Z206 := (m.upC 4 0 [6, 0, 20] (by decide))
  have Z207 := (m.upC 4 0 [6, 0, 36] (by decide))
  have Z213 := (m.upC 4 0 [0, 20, 36] (by decide))
  have Z247 := (m.sepC 5 (by decide))
  have Z262 := (m.upC 5 0 [7, 13, 37] (by decide))
  have Z263 := (m.upC 5 0 [7, 21, 37] (by decide))
  have Z266 := (m.upC 5 0 [1, 21, 37] (by decide))
  have Z267 := (m.upC 5 0 [13, 21, 37] (by decide))
  have Z268 := (m.lowC 5 0 [4, 7, 1, 13, 21] (by decide))
  have Z289 := (m.upC 5 1 [7, 21, 37] (by decide))
  have Z294 := (m.lowC 5 1 [4, 7, 1, 13, 21] (by decide))
  have Z295 := (m.lowC 5 1 [4, 7, 1, 13, 37] (by decide))
  have Z296 := (m.lowC 5 1 [4, 7, 1, 21, 37] (by decide))
  have Z297 := (m.lowC 5 1 [4, 7, 13, 21, 37] (by decide))
  have Z298 := (m.lowC 5 1 [4, 1, 13, 21, 37] (by decide))
  have Z300 := (m.sepC 6 (by decide))
  have Z308 := (m.upC 6 0 [7, 14, 22] (by decide))
  have Z309 := (m.upC 6 0 [7, 14, 38] (by decide))
  have Z320 := (m.upC 6 0 [14, 22, 38] (by decide))
  have Z323 := (m.lowC 6 0 [7, 4, 2, 22, 38] (by decide))
  have Z326 := (m.lowC 6 0 [4, 2, 14, 22, 38] (by decide))
  have Z331 := (m.upC 6 1 [7, 2, 14] (by decide))
  have Z347 := (m.lowC 6 1 [7, 4, 2, 14, 22] (by decide))
  have Z348 := (m.lowC 6 1 [7, 4, 2, 14, 38] (by decide))
  have Z349 := (m.lowC 6 1 [7, 4, 2, 22, 38] (by decide))
  have Z350 := (m.lowC 6 1 [7, 4, 14, 22, 38] (by decide))
  have Z352 := (m.lowC 6 1 [4, 2, 14, 22, 38] (by decide))
  have Z353 := (m.sepC 7 (by decide))
  have Z354 := (m.upC 7 0 [6, 5, 3] (by decide))
  have Z380 := (m.upC 7 1 [6, 5, 3] (by decide))
  have Z382 := (m.upC 7 1 [6, 5, 23] (by decide))
  have Z391 := (m.upC 7 1 [5, 3, 23] (by decide))
  have Z403 := (m.lowC 7 1 [6, 5, 15, 23, 39] (by decide))
  have Z404 := (m.lowC 7 1 [6, 3, 15, 23, 39] (by decide))
  have Z405 := (m.lowC 7 1 [5, 3, 15, 23, 39] (by decide))
  have Z426 := (m.upC 8 0 [0, 24, 40] (by decide))
  have Z434 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z459 := (m.sepC 9 (by decide))
  have Z496 := (m.upC 9 1 [11, 13, 1] (by decide))
  have Z500 := (m.upC 9 1 [11, 1, 41] (by decide))
  have Z501 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z503 := (m.upC 9 1 [13, 1, 41] (by decide))
  have Z506 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z507 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z508 := (m.lowC 9 1 [8, 11, 13, 25, 41] (by decide))
  have Z510 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z512 := (m.sepC 10 (by decide))
  have Z543 := (m.upC 10 1 [11, 14, 2] (by decide))
  have Z546 := (m.upC 10 1 [11, 2, 26] (by decide))
  have Z547 := (m.upC 10 1 [11, 2, 42] (by decide))
  have Z548 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z559 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z560 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z561 := (m.lowC 10 1 [11, 8, 14, 26, 42] (by decide))
  have Z562 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z564 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z593 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z594 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z605 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z618 := (m.sepC 12 (by decide))
  have Z654 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z660 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z665 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z666 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z669 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z670 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z694 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z702 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z703 := (m.upC 13 1 [12, 9, 29] (by decide))
  have Z704 := (m.upC 13 1 [12, 9, 45] (by decide))
  have Z724 := (m.sepC 14 (by decide))
  have Z747 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z761 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z762 := (m.upC 14 1 [12, 10, 30] (by decide))
  have Z763 := (m.upC 14 1 [12, 10, 46] (by decide))
  have Z764 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z765 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z787 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z793 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z796 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z797 := (m.upC 15 0 [7, 31, 47] (by decide))
  have Z813 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z819 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z822 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z823 := (m.upC 15 1 [7, 31, 47] (by decide))
  have Z883 := (m.sepC 17 (by decide))
  have Z896 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z898 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z899 := (m.upC 17 0 [19, 1, 49] (by decide))
  have Z901 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z902 := (m.upC 17 0 [21, 1, 49] (by decide))
  have Z903 := (m.upC 17 0 [25, 1, 49] (by decide))
  have Z904 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z920 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z921 := (m.upC 17 1 [19, 21, 1] (by decide))
  have Z932 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z933 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z934 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z936 := (m.sepC 18 (by decide))
  have Z941 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z959 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z960 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z962 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z983 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z985 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z986 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z988 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z989 := (m.sepC 19 (by decide))
  have Z992 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z1016 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z1017 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z1019 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z1022 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z1024 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z1025 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z1028 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z1030 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1031 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z1036 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1064 := (m.lowC 20 0 [21, 22, 16, 28, 52] (by decide))
  have Z1065 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1067 := (m.lowC 20 0 [21, 16, 28, 4, 52] (by decide))
  have Z1068 := (m.lowC 20 0 [22, 16, 28, 4, 52] (by decide))
  have Z1095 := (m.sepC 21 (by decide))
  have Z1101 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1134 := (m.upC 21 1 [23, 17, 53] (by decide))
  have Z1137 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1139 := (m.upC 21 1 [17, 29, 53] (by decide))
  have Z1140 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1141 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1142 := (m.lowC 21 1 [20, 23, 17, 29, 5] (by decide))
  have Z1148 := (m.sepC 22 (by decide))
  have Z1160 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1161 := (m.upC 22 0 [20, 18, 54] (by decide))
  have Z1164 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1167 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1180 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1191 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1195 := (m.lowC 22 1 [23, 20, 18, 30, 6] (by decide))
  have Z1196 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1197 := (m.lowC 22 1 [23, 20, 18, 6, 54] (by decide))
  have Z1198 := (m.lowC 22 1 [23, 20, 30, 6, 54] (by decide))
  have Z1200 := (m.lowC 22 1 [20, 18, 30, 6, 54] (by decide))
  have Z1221 := (m.upC 23 0 [31, 7, 55] (by decide))
  have Z1229 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1232 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1235 := (m.upC 23 1 [22, 31, 7] (by decide))
  have Z1238 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1241 := (m.upC 23 1 [21, 31, 7] (by decide))
  have Z1244 := (m.upC 23 1 [19, 31, 7] (by decide))
  have Z1247 := (m.upC 23 1 [31, 7, 55] (by decide))
  have Z1254 := (m.sepC 24 (by decide))
  have Z1255 := (m.upC 24 0 [25, 26, 28] (by decide))
  have Z1276 := (m.lowC 24 0 [25, 26, 28, 16, 56] (by decide))
  have Z1278 := (m.lowC 24 0 [25, 26, 16, 8, 56] (by decide))
  have Z1279 := (m.lowC 24 0 [25, 28, 16, 8, 56] (by decide))
  have Z1280 := (m.lowC 24 0 [26, 28, 16, 8, 56] (by decide))
  have Z1301 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1304 := (m.lowC 24 1 [25, 26, 16, 8, 56] (by decide))
  have Z1305 := (m.lowC 24 1 [25, 28, 16, 8, 56] (by decide))
  have Z1306 := (m.lowC 24 1 [26, 28, 16, 8, 56] (by decide))
  have Z1307 := (m.sepC 25 (by decide))
  have Z1316 := (m.upC 25 0 [24, 17, 57] (by decide))
  have Z1336 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1339 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1341 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1342 := (m.upC 25 1 [24, 17, 57] (by decide))
  have Z1343 := (m.upC 25 1 [24, 9, 57] (by decide))
  have Z1347 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1349 := (m.upC 25 1 [27, 9, 57] (by decide))
  have Z1350 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1352 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1353 := (m.upC 25 1 [17, 9, 57] (by decide))
  have Z1355 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1360 := (m.sepC 26 (by decide))
  have Z1375 := (m.upC 26 0 [24, 18, 58] (by decide))
  have Z1390 := (m.upC 26 1 [27, 24, 58] (by decide))
  have Z1394 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1398 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1400 := (m.upC 26 1 [24, 18, 10] (by decide))
  have Z1401 := (m.upC 26 1 [24, 18, 58] (by decide))
  have Z1402 := (m.upC 26 1 [24, 10, 58] (by decide))
  have Z1403 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1405 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1406 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1440 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1444 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1450 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1452 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1456 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1458 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1466 := (m.sepC 28 (by decide))
  have Z1477 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1484 := (m.upC 28 0 [24, 20, 60] (by decide))
  have Z1498 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1504 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1514 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1523 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1535 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1546 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1547 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1548 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1556 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1558 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1599 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1600 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1601 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1602 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1603 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1604 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1605 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1606 := (m.upC 30 1 [31, 22, 14] (by decide))
  have Z1607 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1625 := (m.pinC 31 0 (by decide))
  have Z1626 := (m.pinC 31 1 (by decide))
  have Z1643 := (m.upC 31 1 [30, 29] (by decide))
  have Z1644 := (m.upC 31 1 [30, 27] (by decide))
  have Z1645 := (m.upC 31 1 [30, 23] (by decide))
  have Z1646 := (m.upC 31 1 [30, 15] (by decide))
  have Z1647 := (m.upC 31 1 [30, 63] (by decide))
  have Z1649 := (m.upC 31 1 [29, 23] (by decide))
  have Z1650 := (m.upC 31 1 [29, 15] (by decide))
  have Z1651 := (m.upC 31 1 [29, 63] (by decide))
  have Z1653 := (m.upC 31 1 [27, 15] (by decide))
  have Z1654 := (m.upC 31 1 [27, 63] (by decide))
  have Z1655 := (m.upC 31 1 [23, 15] (by decide))
  have Z1656 := (m.upC 31 1 [23, 63] (by decide))
  have Z1658 := (m.lowC 31 1 [30, 29, 27, 23, 15, 63] (by decide))
  have Z1765 := (m.sepC 34 (by decide))
  have Z1783 := (m.upC 34 0 [38, 42, 2] (by decide))
  have Z1788 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1789 := (m.lowC 34 0 [35, 32, 42, 50, 2] (by decide))
  have Z1791 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1814 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1815 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1817 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1818 := (m.sepC 35 (by decide))
  have Z1839 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1852 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1854 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1866 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1893 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1894 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1896 := (m.lowC 36 0 [37, 32, 44, 52, 4] (by decide))
  have Z1897 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1924 := (m.sepC 37 (by decide))
  have Z1928 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1933 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1950 := (m.lowC 37 0 [39, 33, 45, 53, 5] (by decide))
  have Z1966 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1970 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1972 := (m.lowC 37 1 [36, 39, 33, 45, 5] (by decide))
  have Z1977 := (m.sepC 38 (by decide))
  have Z1981 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1989 := (m.upC 38 0 [36, 34, 54] (by decide))
  have Z1990 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1992 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1993 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1996 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z2024 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2025 := (m.lowC 38 1 [39, 36, 34, 46, 6] (by decide))
  have Z2026 := (m.lowC 38 1 [39, 36, 34, 54, 6] (by decide))
  have Z2029 := (m.lowC 38 1 [36, 34, 46, 54, 6] (by decide))
  have Z2032 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2050 := (m.upC 39 0 [47, 55, 7] (by decide))
  have Z2058 := (m.upC 39 1 [38, 37, 47] (by decide))
  have Z2061 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2065 := (m.upC 39 1 [38, 47, 7] (by decide))
  have Z2071 := (m.upC 39 1 [37, 47, 7] (by decide))
  have Z2074 := (m.upC 39 1 [35, 47, 7] (by decide))
  have Z2076 := (m.upC 39 1 [47, 55, 7] (by decide))
  have Z2108 := (m.lowC 40 0 [41, 44, 32, 56, 8] (by decide))
  have Z2109 := (m.lowC 40 0 [42, 44, 32, 56, 8] (by decide))
  have Z2110 := (m.upC 40 1 [41, 42, 44] (by decide))
  have Z2133 := (m.lowC 40 1 [41, 42, 32, 56, 8] (by decide))
  have Z2134 := (m.lowC 40 1 [41, 44, 32, 56, 8] (by decide))
  have Z2135 := (m.lowC 40 1 [42, 44, 32, 56, 8] (by decide))
  have Z2136 := (m.sepC 41 (by decide))
  have Z2162 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2165 := (m.upC 41 1 [40, 43, 57] (by decide))
  have Z2166 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2168 := (m.upC 41 1 [40, 45, 57] (by decide))
  have Z2172 := (m.upC 41 1 [40, 57, 9] (by decide))
  have Z2183 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2189 := (m.sepC 42 (by decide))
  have Z2203 := (m.upC 42 0 [40, 34, 58] (by decide))
  have Z2212 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2219 := (m.upC 42 1 [43, 40, 10] (by decide))
  have Z2224 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2228 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2230 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2231 := (m.upC 42 1 [40, 58, 10] (by decide))
  have Z2233 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2235 := (m.upC 42 1 [34, 58, 10] (by decide))
  have Z2236 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2243 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2247 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2249 := (m.upC 43 0 [42, 47, 11] (by decide))
  have Z2275 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2279 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2281 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2287 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2295 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2309 := (m.upC 44 0 [46, 36, 60] (by decide))
  have Z2312 := (m.upC 44 0 [40, 36, 60] (by decide))
  have Z2328 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2334 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2342 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2359 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2360 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2364 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2375 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2376 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2378 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2385 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2386 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2402 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2406 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2411 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2428 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2429 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2430 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2431 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2432 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2433 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2435 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2454 := (m.pinC 47 0 (by decide))
  have Z2455 := (m.pinC 47 1 (by decide))
  have Z2471 := (m.lowC 47 0 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [46, 45] (by decide))
  have Z2473 := (m.upC 47 1 [46, 43] (by decide))
  have Z2474 := (m.upC 47 1 [46, 39] (by decide))
  have Z2475 := (m.upC 47 1 [46, 63] (by decide))
  have Z2476 := (m.upC 47 1 [46, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 43] (by decide))
  have Z2478 := (m.upC 47 1 [45, 39] (by decide))
  have Z2479 := (m.upC 47 1 [45, 63] (by decide))
  have Z2480 := (m.upC 47 1 [45, 15] (by decide))
  have Z2481 := (m.upC 47 1 [43, 39] (by decide))
  have Z2482 := (m.upC 47 1 [43, 63] (by decide))
  have Z2483 := (m.upC 47 1 [43, 15] (by decide))
  have Z2484 := (m.upC 47 1 [39, 63] (by decide))
  have Z2485 := (m.upC 47 1 [39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [46, 45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.pinC 48 0 (by decide))
  have Z2489 := (m.pinC 48 1 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50] (by decide))
  have Z2491 := (m.upC 48 0 [49, 52] (by decide))
  have Z2492 := (m.upC 48 0 [49, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 32] (by decide))
  have Z2494 := (m.upC 48 0 [49, 16] (by decide))
  have Z2507 := (m.upC 48 1 [49, 52] (by decide))
  have Z2511 := (m.upC 48 1 [50, 52] (by decide))
  have Z2515 := (m.upC 48 1 [52, 56] (by decide))
  have Z2516 := (m.upC 48 1 [52, 32] (by decide))
  have Z2517 := (m.upC 48 1 [52, 16] (by decide))
  have Z2531 := (m.upC 49 0 [48, 57, 17] (by decide))
  have Z2628 := (m.sepC 51 (by decide))
  have Z2671 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2674 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2675 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2676 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2677 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2678 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2680 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2708 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2712 := (m.upC 52 1 [53, 48, 60] (by decide))
  have Z2713 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2714 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2734 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2776 := (m.upC 53 1 [55, 37, 21] (by decide))
  have Z2786 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2807 := (m.upC 54 0 [62, 38, 22] (by decide))
  have Z2810 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2813 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2840 := (m.sepC 55 (by decide))
  have Z2866 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2946 := (m.sepC 57 (by decide))
  have Z2963 := (m.upC 57 0 [61, 49, 41] (by decide))
  have Z2964 := (m.upC 57 0 [61, 49, 25] (by decide))
  have Z2965 := (m.upC 57 0 [61, 41, 25] (by decide))
  have Z2966 := (m.upC 57 0 [49, 41, 25] (by decide))
  have Z2991 := (m.upC 57 1 [61, 41, 25] (by decide))
  have Z2993 := (m.lowC 57 1 [56, 59, 61, 49, 41] (by decide))
  have Z2994 := (m.lowC 57 1 [56, 59, 61, 49, 25] (by decide))
  have Z2996 := (m.lowC 57 1 [56, 59, 49, 41, 25] (by decide))
  have Z2997 := (m.lowC 57 1 [56, 61, 49, 41, 25] (by decide))
  have Z3018 := (m.upC 58 0 [62, 42, 26] (by decide))
  have Z3025 := (m.lowC 58 0 [56, 62, 50, 42, 26] (by decide))
  have Z3035 := (m.upC 58 1 [59, 42, 26] (by decide))
  have Z3046 := (m.lowC 58 1 [59, 56, 62, 50, 42] (by decide))
  have Z3047 := (m.lowC 58 1 [59, 56, 62, 50, 26] (by decide))
  have Z3048 := (m.lowC 58 1 [59, 56, 62, 42, 26] (by decide))
  have Z3049 := (m.lowC 58 1 [59, 56, 50, 42, 26] (by decide))
  have Z3051 := (m.lowC 58 1 [56, 62, 50, 42, 26] (by decide))
  have Z3080 := (m.upC 59 1 [58, 57, 51] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3108 := (m.upC 60 0 [61, 62, 44] (by decide))
  have Z3109 := (m.upC 60 0 [61, 62, 28] (by decide))
  have Z3126 := (m.lowC 60 0 [61, 62, 56, 52, 44] (by decide))
  have Z3127 := (m.lowC 60 0 [61, 62, 56, 52, 28] (by decide))
  have Z3130 := (m.lowC 60 0 [61, 56, 52, 44, 28] (by decide))
  have Z3131 := (m.lowC 60 0 [62, 56, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3222 := (m.upC 62 0 [60, 58, 54] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3274 := (m.upC 63 0 [62, 47, 31] (by decide))
  have Z3280 := (m.upC 63 0 [61, 47, 31] (by decide))
  have Z3284 := (m.upC 63 0 [55, 47, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3326 := (m.conC 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3525 := (m.bitC 20 5 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3560 := (m.bitC 24 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3704 := (m.bitC 40 4 (by decide))
  have Z3706 := (m.bitC 40 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3821 := (m.bitC 54 2 (by decide))
  have Z3822 := (m.bitC 54 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3855 := (m.bitC 58 3 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3869 := (m.bitC 60 2 (by decide))
  have Z3870 := (m.bitC 60 3 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z4743 := (m.poolC true [7, 11, 38] [] 0 0 (by decide))
  have Z4751 := (m.poolC true [7, 13, 14] [] 0 0 (by decide))
  have Z4754 := (m.poolC true [7, 13, 22] [] 0 0 (by decide))
  have Z4760 := (m.poolC true [7, 13, 38] [] 0 0 (by decide))
  have Z4769 := (m.poolC true [7, 14, 21] [] 0 0 (by decide))
  have Z4775 := (m.poolC true [7, 14, 37] [] 0 0 (by decide))
  have Z4799 := (m.poolC true [7, 21, 22] [] 0 0 (by decide))
  have Z4805 := (m.poolC true [7, 21, 38] [] 0 0 (by decide))
  have Z4817 := (m.poolC true [7, 22, 37] [] 0 0 (by decide))
  have Z4818 := (m.poolC true [7, 22, 38] [] 0 0 (by decide))
  have Z4868 := (m.poolC true [7, 37, 38] [] 0 0 (by decide))
  have Z5058 := (m.poolC true [13, 14, 21] [] 0 0 (by decide))
  have Z5065 := (m.poolC true [13, 14, 38] [] 0 0 (by decide))
  have Z5107 := (m.poolC true [13, 22, 38] [] 0 0 (by decide))
  have Z5564 := (m.poolC true [22, 38, 61] [] 0 0 (by decide))
  have Z5565 := (m.poolC true [22, 38, 62] [] 0 0 (by decide))
  have Z5978 := (m.poolC false [3, 18] [15] 1 0 (by decide))
  have Z5982 := (m.poolC false [3, 20] [15] 1 0 (by decide))
  have Z5998 := (m.poolC false [3, 36] [15] 1 0 (by decide))
  have Z6050 := (m.poolC false [5, 18] [15] 1 0 (by decide))
  have Z6054 := (m.poolC false [5, 20] [15] 1 0 (by decide))
  have Z6062 := (m.poolC false [5, 33] [15] 1 0 (by decide))
  have Z6066 := (m.poolC false [5, 34] [15] 1 0 (by decide))
  have Z6070 := (m.poolC false [5, 36] [15] 1 0 (by decide))
  have Z6122 := (m.poolC false [6, 20] [15] 1 0 (by decide))
  have Z6124 := (m.poolC false [6, 20] [63] 0 1 (by decide))
  have Z6130 := (m.poolC false [6, 33] [15] 1 0 (by decide))
  have Z6132 := (m.poolC false [6, 33] [63] 0 1 (by decide))
  have Z6138 := (m.poolC false [6, 36] [15] 1 0 (by decide))
  have Z6140 := (m.poolC false [6, 36] [63] 0 1 (by decide))
  have Z6156 := (m.poolC false [6, 54] [63] 0 1 (by decide))
  have Z6402 := (m.poolC false [18, 20] [15] 1 0 (by decide))
  have Z6404 := (m.poolC false [18, 20] [63] 0 1 (by decide))
  have Z6412 := (m.poolC false [18, 33] [63] 0 1 (by decide))
  have Z6414 := (m.poolC false [18, 34] [15] 1 0 (by decide))
  have Z6418 := (m.poolC false [18, 36] [15] 1 0 (by decide))
  have Z6436 := (m.poolC false [18, 54] [63] 0 1 (by decide))
  have Z6453 := (m.poolC false [20, 33] [15] 0 0 (by decide))
  have Z6454 := (m.poolC false [20, 33] [15] 1 0 (by decide))
  have Z6455 := (m.poolC false [20, 33] [63] 0 0 (by decide))
  have Z6458 := (m.poolC false [20, 34] [15] 1 0 (by decide))
  have Z6459 := (m.poolC false [20, 34] [63] 0 0 (by decide))
  have Z6462 := (m.poolC false [20, 36] [15] 1 0 (by decide))
  have Z6480 := (m.poolC false [20, 54] [63] 0 1 (by decide))
  have Z6536 := (m.poolC false [33, 34] [63] 0 1 (by decide))
  have Z6538 := (m.poolC false [33, 36] [15] 1 0 (by decide))
  have Z6541 := (m.poolC false [33, 40] [15] 0 0 (by decide))
  have Z6543 := (m.poolC false [33, 40] [63] 0 0 (by decide))
  have Z6561 := (m.poolC false [33, 58] [15] 0 0 (by decide))
  have Z6570 := (m.poolC false [34, 36] [15] 1 0 (by decide))
  have Z6572 := (m.poolC false [34, 36] [63] 0 1 (by decide))
  have Z6588 := (m.poolC false [34, 54] [63] 0 1 (by decide))
  have Z6614 := (m.poolC false [36, 54] [15] 1 0 (by decide))
  have Z6616 := (m.poolC false [36, 54] [63] 0 1 (by decide))
  have Z6721 := (m.poolC false [3, 5, 33] [] 0 0 (by decide))
  have Z6728 := (m.poolC false [3, 5, 57] [] 0 0 (by decide))
  have Z6734 := (m.poolC false [3, 6, 17] [] 0 0 (by decide))
  have Z6738 := (m.poolC false [3, 6, 33] [] 0 0 (by decide))
  have Z6739 := (m.poolC false [3, 6, 34] [] 0 0 (by decide))
  have Z6793 := (m.poolC false [3, 17, 18] [] 0 0 (by decide))
  have Z6794 := (m.poolC false [3, 17, 20] [] 0 0 (by decide))
  have Z6795 := (m.poolC false [3, 17, 24] [] 0 0 (by decide))
  have Z6796 := (m.poolC false [3, 17, 33] [] 0 0 (by decide))
  have Z6798 := (m.poolC false [3, 17, 36] [] 0 0 (by decide))
  have Z6804 := (m.poolC false [3, 17, 58] [] 0 0 (by decide))
  have Z6808 := (m.poolC false [3, 18, 33] [] 0 0 (by decide))
  have Z6809 := (m.poolC false [3, 18, 34] [] 0 0 (by decide))
  have Z6814 := (m.poolC false [3, 18, 54] [] 0 0 (by decide))
  have Z6819 := (m.poolC false [3, 20, 33] [] 0 0 (by decide))
  have Z6829 := (m.poolC false [3, 24, 33] [] 0 0 (by decide))
  have Z6838 := (m.poolC false [3, 24, 60] [] 0 0 (by decide))
  have Z6839 := (m.poolC false [3, 33, 34] [] 0 0 (by decide))
  have Z6840 := (m.poolC false [3, 33, 36] [] 0 0 (by decide))
  have Z6841 := (m.poolC false [3, 33, 40] [] 0 0 (by decide))
  have Z6844 := (m.poolC false [3, 33, 54] [] 0 0 (by decide))
  have Z6845 := (m.poolC false [3, 33, 57] [] 0 0 (by decide))
  have Z6846 := (m.poolC false [3, 33, 58] [] 0 0 (by decide))
  have Z6847 := (m.poolC false [3, 33, 60] [] 0 0 (by decide))
  have Z6848 := (m.poolC false [3, 34, 36] [] 0 0 (by decide))
  have Z6855 := (m.poolC false [3, 34, 60] [] 0 0 (by decide))
  have Z6856 := (m.poolC false [3, 36, 40] [] 0 0 (by decide))
  have Z6860 := (m.poolC false [3, 36, 57] [] 0 0 (by decide))
  have Z6887 := (m.poolC false [5, 6, 17] [] 0 0 (by decide))
  have Z6889 := (m.poolC false [5, 6, 20] [] 0 0 (by decide))
  have Z6891 := (m.poolC false [5, 6, 33] [] 0 0 (by decide))
  have Z6893 := (m.poolC false [5, 6, 36] [] 0 0 (by decide))
  have Z6947 := (m.poolC false [5, 17, 20] [] 0 0 (by decide))
  have Z6948 := (m.poolC false [5, 17, 24] [] 0 0 (by decide))
  have Z6949 := (m.poolC false [5, 17, 33] [] 0 0 (by decide))
  have Z6951 := (m.poolC false [5, 17, 36] [] 0 0 (by decide))
  have Z6955 := (m.poolC false [5, 17, 54] [] 0 0 (by decide))
  have Z6961 := (m.poolC false [5, 18, 33] [] 0 0 (by decide))
  have Z6962 := (m.poolC false [5, 18, 34] [] 0 0 (by decide))
  have Z6972 := (m.poolC false [5, 20, 33] [] 0 0 (by decide))
  have Z6974 := (m.poolC false [5, 20, 36] [] 0 0 (by decide))
  have Z6982 := (m.poolC false [5, 24, 33] [] 0 0 (by decide))
  have Z6991 := (m.poolC false [5, 24, 60] [] 0 0 (by decide))
  have Z6992 := (m.poolC false [5, 33, 34] [] 0 0 (by decide))
  have Z6993 := (m.poolC false [5, 33, 36] [] 0 0 (by decide))
  have Z6994 := (m.poolC false [5, 33, 40] [] 0 0 (by decide))
  have Z6997 := (m.poolC false [5, 33, 54] [] 0 0 (by decide))
  have Z6998 := (m.poolC false [5, 33, 57] [] 0 0 (by decide))
  have Z6999 := (m.poolC false [5, 33, 58] [] 0 0 (by decide))
  have Z7000 := (m.poolC false [5, 33, 60] [] 0 0 (by decide))
  have Z7009 := (m.poolC false [5, 36, 40] [] 0 0 (by decide))
  have Z7015 := (m.poolC false [5, 36, 60] [] 0 0 (by decide))
  have Z7018 := (m.poolC false [5, 40, 54] [] 0 0 (by decide))
  have Z7082 := (m.poolC false [6, 17, 18] [] 0 0 (by decide))
  have Z7083 := (m.poolC false [6, 17, 20] [] 0 0 (by decide))
  have Z7085 := (m.poolC false [6, 17, 33] [] 0 0 (by decide))
  have Z7087 := (m.poolC false [6, 17, 36] [] 0 0 (by decide))
  have Z7093 := (m.poolC false [6, 17, 58] [] 0 0 (by decide))
  have Z7094 := (m.poolC false [6, 17, 60] [] 0 0 (by decide))
  have Z7095 := (m.poolC false [6, 18, 20] [] 0 0 (by decide))
  have Z7097 := (m.poolC false [6, 18, 33] [] 0 0 (by decide))
  have Z7098 := (m.poolC false [6, 18, 34] [] 0 0 (by decide))
  have Z7099 := (m.poolC false [6, 18, 36] [] 0 0 (by decide))
  have Z7103 := (m.poolC false [6, 18, 54] [] 0 0 (by decide))
  have Z7108 := (m.poolC false [6, 20, 33] [] 0 0 (by decide))
  have Z7110 := (m.poolC false [6, 20, 36] [] 0 0 (by decide))
  have Z7118 := (m.poolC false [6, 24, 33] [] 0 0 (by decide))
  have Z7119 := (m.poolC false [6, 24, 34] [] 0 0 (by decide))
  have Z7120 := (m.poolC false [6, 24, 36] [] 0 0 (by decide))
  have Z7124 := (m.poolC false [6, 24, 54] [] 0 0 (by decide))
  have Z7128 := (m.poolC false [6, 33, 34] [] 0 0 (by decide))
  have Z7129 := (m.poolC false [6, 33, 36] [] 0 0 (by decide))
  have Z7130 := (m.poolC false [6, 33, 40] [] 0 0 (by decide))
  have Z7133 := (m.poolC false [6, 33, 54] [] 0 0 (by decide))
  have Z7134 := (m.poolC false [6, 33, 57] [] 0 0 (by decide))
  have Z7135 := (m.poolC false [6, 33, 58] [] 0 0 (by decide))
  have Z7136 := (m.poolC false [6, 33, 60] [] 0 0 (by decide))
  have Z7489 := (m.poolC false [17, 18, 20] [] 0 0 (by decide))
  have Z7491 := (m.poolC false [17, 18, 33] [] 0 0 (by decide))
  have Z7499 := (m.poolC false [17, 18, 58] [] 0 0 (by decide))
  have Z7500 := (m.poolC false [17, 18, 60] [] 0 0 (by decide))
  have Z7501 := (m.poolC false [17, 20, 24] [] 0 0 (by decide))
  have Z7502 := (m.poolC false [17, 20, 33] [] 0 0 (by decide))
  have Z7504 := (m.poolC false [17, 20, 36] [] 0 0 (by decide))
  have Z7508 := (m.poolC false [17, 20, 54] [] 0 0 (by decide))
  have Z7510 := (m.poolC false [17, 20, 58] [] 0 0 (by decide))
  have Z7511 := (m.poolC false [17, 20, 60] [] 0 0 (by decide))
  have Z7512 := (m.poolC false [17, 24, 33] [] 0 0 (by decide))
  have Z7514 := (m.poolC false [17, 24, 36] [] 0 0 (by decide))
  have Z7515 := (m.poolC false [17, 24, 40] [] 0 0 (by decide))
  have Z7518 := (m.poolC false [17, 24, 54] [] 0 0 (by decide))
  have Z7520 := (m.poolC false [17, 24, 58] [] 0 0 (by decide))
  have Z7521 := (m.poolC false [17, 24, 60] [] 0 0 (by decide))
  have Z7522 := (m.poolC false [17, 33, 34] [] 0 0 (by decide))
  have Z7523 := (m.poolC false [17, 33, 36] [] 0 0 (by decide))
  have Z7524 := (m.poolC false [17, 33, 40] [] 0 0 (by decide))
  have Z7527 := (m.poolC false [17, 33, 54] [] 0 0 (by decide))
  have Z7529 := (m.poolC false [17, 33, 58] [] 0 0 (by decide))
  have Z7530 := (m.poolC false [17, 33, 60] [] 0 0 (by decide))
  have Z7531 := (m.poolC false [17, 34, 36] [] 0 0 (by decide))
  have Z7535 := (m.poolC false [17, 34, 54] [] 0 0 (by decide))
  have Z7537 := (m.poolC false [17, 34, 58] [] 0 0 (by decide))
  have Z7538 := (m.poolC false [17, 34, 60] [] 0 0 (by decide))
  have Z7539 := (m.poolC false [17, 36, 40] [] 0 0 (by decide))
  have Z7542 := (m.poolC false [17, 36, 54] [] 0 0 (by decide))
  have Z7545 := (m.poolC false [17, 36, 60] [] 0 0 (by decide))
  have Z7563 := (m.poolC false [17, 54, 60] [] 0 0 (by decide))
  have Z7567 := (m.poolC false [18, 20, 24] [] 0 0 (by decide))
  have Z7568 := (m.poolC false [18, 20, 33] [] 0 0 (by decide))
  have Z7569 := (m.poolC false [18, 20, 34] [] 0 0 (by decide))
  have Z7571 := (m.poolC false [18, 20, 40] [] 0 0 (by decide))
  have Z7578 := (m.poolC false [18, 24, 33] [] 0 0 (by decide))
  have Z7579 := (m.poolC false [18, 24, 34] [] 0 0 (by decide))
  have Z7588 := (m.poolC false [18, 33, 34] [] 0 0 (by decide))
  have Z7589 := (m.poolC false [18, 33, 36] [] 0 0 (by decide))
  have Z7590 := (m.poolC false [18, 33, 40] [] 0 0 (by decide))
  have Z7593 := (m.poolC false [18, 33, 54] [] 0 0 (by decide))
  have Z7594 := (m.poolC false [18, 33, 57] [] 0 0 (by decide))
  have Z7595 := (m.poolC false [18, 33, 58] [] 0 0 (by decide))
  have Z7596 := (m.poolC false [18, 33, 60] [] 0 0 (by decide))
  have Z7597 := (m.poolC false [18, 34, 36] [] 0 0 (by decide))
  have Z7601 := (m.poolC false [18, 34, 54] [] 0 0 (by decide))
  have Z7608 := (m.poolC false [18, 36, 54] [] 0 0 (by decide))
  have Z7633 := (m.poolC false [20, 24, 33] [] 0 0 (by decide))
  have Z7634 := (m.poolC false [20, 24, 34] [] 0 0 (by decide))
  have Z7639 := (m.poolC false [20, 24, 54] [] 0 0 (by decide))
  have Z7641 := (m.poolC false [20, 24, 58] [] 0 0 (by decide))
  have Z7642 := (m.poolC false [20, 24, 60] [] 0 0 (by decide))
  have Z7643 := (m.poolC false [20, 33, 34] [] 0 0 (by decide))
  have Z7644 := (m.poolC false [20, 33, 36] [] 0 0 (by decide))
  have Z7645 := (m.poolC false [20, 33, 40] [] 0 0 (by decide))
  have Z7648 := (m.poolC false [20, 33, 54] [] 0 0 (by decide))
  have Z7649 := (m.poolC false [20, 33, 57] [] 0 0 (by decide))
  have Z7650 := (m.poolC false [20, 33, 58] [] 0 0 (by decide))
  have Z7651 := (m.poolC false [20, 33, 60] [] 0 0 (by decide))
  have Z7652 := (m.poolC false [20, 34, 36] [] 0 0 (by decide))
  have Z7688 := (m.poolC false [24, 33, 34] [] 0 0 (by decide))
  have Z7689 := (m.poolC false [24, 33, 36] [] 0 0 (by decide))
  have Z7690 := (m.poolC false [24, 33, 40] [] 0 0 (by decide))
  have Z7693 := (m.poolC false [24, 33, 54] [] 0 0 (by decide))
  have Z7694 := (m.poolC false [24, 33, 57] [] 0 0 (by decide))
  have Z7695 := (m.poolC false [24, 33, 58] [] 0 0 (by decide))
  have Z7696 := (m.poolC false [24, 33, 60] [] 0 0 (by decide))
  have Z7697 := (m.poolC false [24, 34, 36] [] 0 0 (by decide))
  have Z7701 := (m.poolC false [24, 34, 54] [] 0 0 (by decide))
  have Z7708 := (m.poolC false [24, 36, 54] [] 0 0 (by decide))
  have Z7710 := (m.poolC false [24, 36, 58] [] 0 0 (by decide))
  have Z7711 := (m.poolC false [24, 36, 60] [] 0 0 (by decide))
  have Z7717 := (m.poolC false [24, 40, 60] [] 0 0 (by decide))
  have Z7729 := (m.poolC false [24, 54, 60] [] 0 0 (by decide))
  have Z7733 := (m.poolC false [33, 34, 36] [] 0 0 (by decide))
  have Z7734 := (m.poolC false [33, 34, 40] [] 0 0 (by decide))
  have Z7737 := (m.poolC false [33, 34, 54] [] 0 0 (by decide))
  have Z7738 := (m.poolC false [33, 34, 57] [] 0 0 (by decide))
  have Z7739 := (m.poolC false [33, 34, 58] [] 0 0 (by decide))
  have Z7740 := (m.poolC false [33, 34, 60] [] 0 0 (by decide))
  have Z7741 := (m.poolC false [33, 36, 40] [] 0 0 (by decide))
  have Z7744 := (m.poolC false [33, 36, 54] [] 0 0 (by decide))
  have Z7745 := (m.poolC false [33, 36, 57] [] 0 0 (by decide))
  have Z7746 := (m.poolC false [33, 36, 58] [] 0 0 (by decide))
  have Z7747 := (m.poolC false [33, 36, 60] [] 0 0 (by decide))
  have Z7750 := (m.poolC false [33, 40, 54] [] 0 0 (by decide))
  have Z7751 := (m.poolC false [33, 40, 57] [] 0 0 (by decide))
  have Z7752 := (m.poolC false [33, 40, 58] [] 0 0 (by decide))
  have Z7753 := (m.poolC false [33, 40, 60] [] 0 0 (by decide))
  have Z7763 := (m.poolC false [33, 54, 57] [] 0 0 (by decide))
  have Z7764 := (m.poolC false [33, 54, 58] [] 0 0 (by decide))
  have Z7765 := (m.poolC false [33, 54, 60] [] 0 0 (by decide))
  have Z7766 := (m.poolC false [33, 57, 58] [] 0 0 (by decide))
  have Z7767 := (m.poolC false [33, 57, 60] [] 0 0 (by decide))
  have Z7768 := (m.poolC false [33, 58, 60] [] 0 0 (by decide))
  have Z7775 := (m.poolC false [34, 36, 60] [] 0 0 (by decide))
  have Z7799 := (m.poolC false [36, 40, 54] [] 0 0 (by decide))
  have Z7802 := (m.poolC false [36, 40, 60] [] 0 0 (by decide))
  intro h34 h50 h69 h74 h75 h77 h98 h116 h117 h118
  have u34 := negOk (f:=f) (i:=34) (fun eq => h34 ((cell (p:=z) (x:=33) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u69 := negOk (f:=f) (i:=69) (fun eq => h69 ((cell (p:=z) (x:=4) (s:=1) (by decide) (by decide)).mp eq))
  have u74 := posOk (f:=f) (i:=74) ((cell (p:=z) (x:=9) (s:=1) (by decide) (by decide)).mpr h74)
  have u75 := posOk (f:=f) (i:=75) ((cell (p:=z) (x:=10) (s:=1) (by decide) (by decide)).mpr h75)
  have u77 := posOk (f:=f) (i:=77) ((cell (p:=z) (x:=12) (s:=1) (by decide) (by decide)).mpr h77)
  have u98 := negOk (f:=f) (i:=98) (fun eq => h98 ((cell (p:=z) (x:=33) (s:=1) (by decide) (by decide)).mp eq))
  have u116 := posOk (f:=f) (i:=116) ((cell (p:=z) (x:=51) (s:=1) (by decide) (by decide)).mpr h116)
  have u117 := posOk (f:=f) (i:=117) ((cell (p:=z) (x:=52) (s:=1) (by decide) (by decide)).mpr h117)
  have u118 := posOk (f:=f) (i:=118) ((cell (p:=z) (x:=53) (s:=1) (by decide) (by decide)).mpr h118)
  have u1 := Z1
  have u65 := Z2
  have u73 := (R u75 (R u74 (R u65 Z434 65) 74) 75)
  have u10 := (R u74 Z459 74)
  have u11 := (R u75 Z512 75)
  have u13 := (R u77 Z618 77)
  have u32 := Z1625
  have u96 := Z1626
  have u48 := Z2454
  have u112 := Z2455
  have u49 := Z2488
  have u113 := Z2489
  have u51 := (R u50 (R u49 Z2490 49) 50)
  have u53 := (R u50 (R u49 Z2491 49) 50)
  have u57 := (R u50 (R u49 Z2492 49) 50)
  have u33 := (R u50 (R u49 Z2493 49) 50)
  have u17 := (R u50 (R u49 Z2494 49) 50)
  have u114 := (R u117 (R u113 Z2507 113) 117)
  have u115 := (R u117 (R u113 Z2511 113) 117)
  have u121 := (R u117 (R u113 Z2515 113) 117)
  have u97 := (R u117 (R u113 Z2516 113) 117)
  have u81 := (R u117 (R u113 Z2517 113) 117)
  have u52 := (R u116 Z2628 116)
  have u119 := (R u118 (R u117 (R u113 Z2708 113) 117) 118)
  have u125 := (R u118 (R u117 (R u113 Z2712 113) 117) 118)
  have u101 := (R u118 (R u117 (R u113 Z2713 113) 117) 118)
  have u85 := (R u118 (R u117 (R u113 Z2714 113) 117) 118)
  have u54 := (R u118 Z2734 118)
  have good : Claims4 f s13070 := ⟨⟨⟨⟨⟨(R u1 Z3 1),(R u96 Z1607 96),Z3868,(R u1 Z3 1)⟩,⟨Z308,(R (R Z2162 u10 10) u34 34),Z6728,Z308⟩,⟨(R u112 (R u96 Z823 96) 112),(R u112 Z2487 112),(R (R Z7110 u85 85) u101 101),(R u112 (R u96 Z823 96) 112)⟩,⟨(R u96 Z1241 96),Z3325,(R (R (R (R Z7644 u34 34) u85 85) u98 98) u101 101),(R u96 Z1241 96)⟩⟩,⟨⟨(R u74 (R u65 Z66 65) 74),(R (R Z1788 u33 33) u51 51),Z4805,(R u74 (R u65 Z66 65) 74)⟩,⟨Z403,Z2236,(R (R Z6839 u34 34) u98 98),Z403⟩,⟨(R (R Z959 u17 17) u51 51),(R (R Z2866 u52 52) u54 54),(R Z7501 u85 85),(R (R Z959 u17 17) u51 51)⟩,⟨(R u74 Z1339 74),Z3503,(R (R Z7708 u101 101) u119 119),(R u74 Z1339 74)⟩⟩,⟨⟨(R u75 (R u65 Z128 65) 75),Z1928,(R Z6070 u101 101),(R u75 (R u65 Z128 65) 75)⟩,⟨(R u75 (R Z559 u73 73) 75),(R u48 Z2360 48),Z6948,(R u75 (R Z559 u73 73) 75)⟩,⟨(R u116 Z1030 116),(R Z3048 u121 121),(R (R Z7529 u34 34) u98 98),(R u116 Z1030 116)⟩,⟨Z1401,Z3649,(R (R (R Z7750 u34 34) u98 98) u119 119),Z1401⟩⟩,⟨⟨(R u1 Z206 1),(R (R Z2029 u101 101) u119 119),(R (R (R Z6455 u34 34) u85 85) u98 98),(R u1 Z206 1)⟩,⟨(R u77 (R u74 Z703 74) 77),(R u112 Z2435 112),(R (R (R Z7000 u34 34) u98 98) u125 125),(R u77 (R u74 Z703 74) 77)⟩,⟨Z1160,Z3222,(R (R Z7588 u34 34) u98 98),Z1160⟩,⟨(R (R Z1514 u85 85) u125 125),Z3719,(R (R Z1514 u85 85) u125 125),(R (R Z1514 u85 85) u125 125)⟩⟩⟩,⟨⟨⟨(R u1 Z9 1),(R u96 Z1646 96),Z3872,(R u1 Z9 1)⟩,⟨Z326,(R u74 Z2172 74),Z6793,Z326⟩,⟨(R u50 Z899 50),(R u116 (R (R Z2675 u114 114) u115 115) 116),(R Z7124 u119 119),(R u50 Z899 50)⟩,⟨Z1255,Z3337,(R (R (R Z7650 u34 34) u85 85) u98 98),Z1255⟩⟩,⟨⟨(R u1 Z91 1),(R (R Z1815 u97 97) u115 115),Z5058,(R u1 Z91 1)⟩,⟨(R u74 Z496 74),(R u112 Z2275 112),(R (R Z6845 u34 34) u98 98),(R u74 Z496 74)⟩,⟨(R (R Z985 u81 81) u115 115),Z2965,(R Z7510 u85 85),(R (R Z985 u81 81) u115 115)⟩,⟨(R u74 Z1347 74),Z3521,(R (R Z7729 u119 119) u125 125),(R u74 Z1347 74)⟩⟩,⟨⟨Z154,(R u118 Z1970 118),(R (R Z6132 u34 34) u98 98),Z154⟩,⟨(R u75 (R Z564 u73 73) 75),(R u112 Z2378 112),(R (R Z6961 u34 34) u98 98),(R u75 (R Z564 u73 73) 75)⟩,⟨(R (R Z1065 u17 17) u53 53),Z3101,Z7537,(R (R Z1065 u17 17) u53 53)⟩,⟨(R u75 Z1406 75),Z3665,(R (R (R Z7763 u34 34) u98 98) u119 119),(R u75 Z1406 75)⟩⟩,⟨⟨Z262,(R u112 Z2061 112),(R (R Z6480 u85 85) u119 119),Z262⟩,⟨(R u77 (R u75 Z761 75) 77),(R u112 Z2474 112),Z7082,(R u77 (R u75 Z761 75) 77)⟩,⟨Z1180,(R u48 (R u32 Z3274 32) 48),(R (R Z7594 u34 34) u98 98),Z1180⟩,⟨(R u96 Z1547 96),Z3761,(R u96 Z1547 96),(R u96 Z1547 96)⟩⟩⟩,⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R u96 Z1651 96),Z3886,(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,⟨(R Z349 u69 69),(R Z2212 u11 11),(R Z6798 u101 101),(R Z349 u69 69)⟩,⟨(R Z904 u17 17),(R u116 (R Z2680 u114 114) 116),(R (R (R Z7133 u34 34) u98 98) u119 119),(R Z904 u17 17)⟩,⟨(R (R Z1280 u17 17) u57 57),Z3384,(R (R (R Z7689 u34 34) u98 98) u101 101),(R (R Z1280 u17 17) u57 57)⟩⟩,⟨⟨(R u1 Z104 1),(R u116 Z1852 116),Z5565,(R u1 Z104 1)⟩,⟨(R u74 (R Z506 u73 73) 74),Z2295,(R Z6855 u125 125),(R u74 (R Z506 u73 73) 74)⟩,⟨Z992,(R (R Z2994 u114 114) u121 121),Z7515,Z992⟩,⟨(R u74 Z1353 74),Z3555,(R (R Z7738 u34 34) u98 98),(R u74 Z1353 74)⟩⟩,⟨⟨Z172,Z1989,(R Z6402 u85 85),Z172⟩,⟨(R u77 Z654 77),(R u48 Z2406 48),(R (R Z6982 u34 34) u98 98),(R u77 Z654 77)⟩,⟨Z1101,(R (R Z3127 u53 53) u57 57),(R (R Z7545 u101 101) u125 125),Z1101⟩,⟨(R u96 Z1452 96),Z3675,(R (R (R Z7767 u34 34) u98 98) u125 125),(R u96 Z1452 96)⟩⟩,⟨⟨Z268,(R u112 Z2076 112),(R (R Z6543 u34 34) u98 98),Z268⟩,⟨(R u77 Z765 77),(R u112 Z2478 112),Z7093,(R u77 Z765 77)⟩,⟨(R (R Z1197 u85 85) u119 119),(R u112 (R u96 Z3306 96) 112),(R Z7601 u119 119),(R (R Z1197 u85 85) u119 119)⟩,⟨(R u96 Z1599 96),Z3823,(R u96 Z1599 96),(R u96 Z1599 96)⟩⟩⟩,⟨⟨⟨(R u1 Z41 1),(R u96 Z1656 96),Z4760,(R u1 Z41 1)⟩,⟨Z354,(R u75 Z2230 75),(R Z6814 u119 119),Z354⟩,⟨(R (R Z933 u81 81) u114 114),Z2807,(R Z7489 u85 85),(R (R Z933 u81 81) u114 114)⟩,⟨(R (R (R Z1306 u73 73) u81 81) u121 121),Z3467,(R (R Z7695 u34 34) u98 98),(R (R (R Z1306 u73 73) u81 81) u121 121)⟩⟩,⟨⟨(R u65 Z118 65),(R (R Z1894 u33 33) u53 53),Z6050,(R u65 Z118 65)⟩,⟨(R u75 Z543 75),(R u77 Z2328 77),(R Z6889 u85 85),(R u75 Z543 75)⟩,⟨(R u116 Z1022 116),(R (R Z3025 u51 51) u57 57),(R (R Z7522 u34 34) u98 98),(R u116 Z1022 116)⟩,⟨Z1390,Z3613,(R (R (R (R Z7744 u34 34) u98 98) u101 101) u119 119),Z1390⟩⟩,⟨⟨Z191,Z1996,(R Z6418 u101 101),Z191⟩,⟨(R u77 (R (R Z669 u69 69) u73 73) 77),(R u112 Z2430 112),(R (R Z6994 u34 34) u98 98),(R u77 (R (R Z669 u69 69) u73 73) 77)⟩,⟨(R u118 Z1140 118),(R Z3184 u54 54),(R Z7569 u85 85),(R u118 Z1140 118)⟩,⟨Z1477,Z3704,(R (R Z7802 u101 101) u125 125),Z1477⟩⟩,⟨⟨(R Z296 u69 69),(R (R (R Z2133 u73 73) u97 97) u121 121),(R Z6588 u119 119),(R Z296 u69 69)⟩,⟨(R u48 (R u32 Z797 32) 48),(R u112 Z2482 112),Z7098,(R u48 (R u32 Z797 32) 48)⟩,⟨(R u96 Z1229 96),Z3320,(R (R Z7639 u85 85) u119 119),(R u96 Z1229 96)⟩,⟨(R u96 Z1603 96),Z3830,(R u96 Z1603 96),(R u96 Z1603 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z4 1),(R u96 Z1643 96),Z3869,(R u1 Z4 1)⟩,⟨Z309,Z2165,Z6734,Z309⟩,⟨Z883,(R u50 (R u49 Z2531 49) 50),(R (R Z7118 u34 34) u98 98),Z883⟩,⟨(R u96 Z1244 96),Z3326,(R (R (R Z7645 u34 34) u85 85) u98 98),(R u96 Z1244 96)⟩⟩,⟨⟨(R u65 Z67 65),(R (R Z1789 u33 33) u51 51),Z4817,(R u65 Z67 65)⟩,⟨Z404,(R u48 Z2243 48),(R (R (R Z6840 u34 34) u98 98) u101 101),Z404⟩,⟨(R (R Z960 u17 17) u51 51),Z2946,(R (R (R Z7502 u34 34) u85 85) u98 98),(R (R Z960 u17 17) u51 51)⟩,⟨(R u74 Z1341 74),Z3505,(R Z7710 u101 101),(R u74 Z1341 74)⟩⟩,⟨⟨(R u75 (R u65 Z129 65) 75),Z1933,(R Z6122 u85 85),(R u75 (R u65 Z129 65) 75)⟩,⟨(R u75 (R Z560 u73 73) 75),(R u48 Z2364 48),(R (R Z6949 u34 34) u98 98),(R u75 (R Z560 u73 73) 75)⟩,⟨(R u116 Z1031 116),(R (R Z3049 u115 115) u121 121),(R (R (R Z7530 u34 34) u98 98) u125 125),(R u116 Z1031 116)⟩,⟨(R u75 Z1402 75),Z3651,(R (R Z7751 u34 34) u98 98),(R u75 Z1402 75)⟩⟩,⟨⟨(R u1 Z207 1),(R u48 Z2032 48),(R Z6458 u85 85),(R u1 Z207 1)⟩,⟨(R u77 (R u74 Z704 74) 77),(R u48 Z2471 48),(R Z7009 u101 101),(R u77 (R u74 Z704 74) 77)⟩,⟨Z1161,Z3234,(R (R (R Z7589 u34 34) u98 98) u101 101),Z1161⟩,⟨(R u32 Z1523 32),Z3756,(R u32 Z1523 32),(R u32 Z1523 32)⟩⟩⟩,⟨⟨⟨(R u1 Z12 1),(R u96 Z1647 96),Z3874,(R u1 Z12 1)⟩,⟨Z331,(R Z2183 u98 98),(R Z6794 u85 85),Z331⟩,⟨(R u50 Z901 50),(R u116 (R (R Z2676 u114 114) u115 115) 116),(R (R Z7128 u34 34) u98 98),(R u50 Z901 50)⟩,⟨(R (R Z1276 u17 17) u57 57),Z3339,(R (R (R (R Z7651 u34 34) u85 85) u98 98) u125 125),(R (R Z1276 u17 17) u57 57)⟩⟩,⟨⟨(R u1 Z92 1),(R (R Z1817 u97 97) u115 115),Z5065,(R u1 Z92 1)⟩,⟨(R u74 Z500 74),(R u112 Z2279 112),(R (R Z6846 u34 34) u98 98),(R u74 Z500 74)⟩,⟨(R (R Z986 u81 81) u115 115),(R u50 Z2966 50),(R (R Z7511 u85 85) u125 125),(R (R Z986 u81 81) u115 115)⟩,⟨(R u74 Z1349 74),Z3522,(R (R (R Z7733 u34 34) u98 98) u101 101),(R u74 Z1349 74)⟩⟩,⟨⟨Z160,(R (R Z1972 u98 98) u101 101),(R Z6138 u101 101),Z160⟩,⟨(R u75 (R u74 Z593 74) 75),(R u112 Z2385 112),Z6962,(R u75 (R u74 Z593 74) 75)⟩,⟨(R (R Z1067 u17 17) u53 53),Z3108,(R Z7538 u125 125),(R (R Z1067 u17 17) u53 53)⟩,⟨(R u96 Z1440 96),Z3666,(R (R (R Z7764 u34 34) u98 98) u119 119),(R u96 Z1440 96)⟩⟩,⟨⟨Z263,(R u112 Z2065 112),(R (R Z6536 u34 34) u98 98),Z263⟩,⟨(R u77 (R u75 Z762 75) 77),(R u112 Z2475 112),(R Z7083 u85 85),(R u77 (R u75 Z762 75) 77)⟩,⟨Z1191,(R u48 (R u32 Z3280 32) 48),(R (R Z7595 u34 34) u98 98),Z1191⟩,⟨(R u96 Z1548 96),Z3820,(R u96 Z1548 96),(R u96 Z1548 96)⟩⟩⟩,⟨⟨⟨Z35,(R u96 Z1653 96),Z4743,Z35⟩,⟨(R Z350 u69 69),(R u75 Z2219 75),Z6804,(R Z350 u69 69)⟩,⟨Z920,(R u118 (R u117 Z2764 117) 118),(R (R Z7134 u34 34) u98 98),Z920⟩,⟨(R (R Z1301 u73 73) u81 81),Z3385,(R (R Z7690 u34 34) u98 98),(R (R Z1301 u73 73) u81 81)⟩⟩,⟨⟨(R u65 Z115 65),(R u116 Z1854 116),Z5978,(R u65 Z115 65)⟩,⟨(R u74 (R Z507 u73 73) 74),Z2303,(R Z6856 u101 101),(R u74 (R Z507 u73 73) 74)⟩,⟨Z1016,(R (R Z2996 u114 114) u121 121),(R Z7518 u119 119),Z1016⟩,⟨Z1355,Z3557,(R (R Z7739 u34 34) u98 98),Z1355⟩⟩,⟨⟨Z174,Z1990,(R Z6404 u85 85),Z174⟩,⟨(R u77 Z660 77),(R u48 Z2411 48),(R Z6991 u125 125),(R u77 Z660 77)⟩,⟨(R u118 Z1134 118),(R (R Z3130 u53 53) u57 57),(R (R Z7563 u119 119) u125 125),(R u118 Z1134 118)⟩,⟨(R u96 Z1456 96),Z3699,(R (R (R Z7768 u34 34) u98 98) u125 125),(R u96 Z1456 96)⟩⟩,⟨⟨Z289,(R (R Z2108 u33 33) u57 57),(R (R Z6561 u34 34) u98 98),Z289⟩,⟨(R u48 (R u32 Z787 32) 48),(R u112 Z2479 112),(R Z7094 u125 125),(R u48 (R u32 Z787 32) 48)⟩,⟨(R (R Z1198 u85 85) u119 119),(R u112 (R u96 Z3309 96) 112),(R (R Z7608 u101 101) u119 119),(R (R Z1198 u85 85) u119 119)⟩,⟨(R u96 Z1600 96),Z3824,(R u96 Z1600 96),(R u96 Z1600 96)⟩⟩⟩,⟨⟨⟨(R u65 Z62 65),(R u96 Z1658 96),Z4769,(R u65 Z62 65)⟩,⟨Z380,(R u75 Z2231 75),(R (R (R Z6819 u34 34) u85 85) u98 98),Z380⟩,⟨(R (R Z934 u81 81) u114 114),(R (R Z2810 u51 51) u53 53),(R (R Z7491 u34 34) u98 98),(R (R Z934 u81 81) u114 114)⟩,⟨Z1307,Z3495,(R (R (R Z7696 u34 34) u98 98) u125 125),Z1307⟩⟩,⟨⟨(R u75 (R u65 Z125 65) 75),(R (R Z1896 u33 33) u53 53),(R Z6054 u85 85),(R u75 (R u65 Z125 65) 75)⟩,⟨(R u75 Z546 75),(R u77 Z2334 77),(R (R Z6891 u34 34) u98 98),(R u75 Z546 75)⟩,⟨(R u116 Z1024 116),Z3035,(R (R (R Z7523 u34 34) u98 98) u101 101),(R u116 Z1024 116)⟩,⟨(R u75 Z1394 75),Z3644,(R (R (R Z7745 u34 34) u98 98) u101 101),(R u75 Z1394 75)⟩⟩,⟨⟨(R u1 Z195 1),(R (R Z2024 u101 101) u119 119),(R Z6436 u119 119),(R u1 Z195 1)⟩,⟨(R u77 (R (R Z670 u69 69) u73 73) 77),(R u112 Z2431 112),(R (R (R Z6997 u34 34) u98 98) u119 119),(R u77 (R (R Z670 u69 69) u73 73) 77)⟩,⟨(R u118 Z1141 118),(R u118 Z3202 118),(R Z7571 u85 85),(R u118 Z1141 118)⟩,⟨Z1484,Z3706,Z1484,Z1484⟩⟩,⟨⟨(R Z297 u69 69),(R (R (R Z2134 u73 73) u97 97) u121 121),(R (R Z6614 u101 101) u119 119),(R Z297 u69 69)⟩,⟨(R u112 (R u96 Z813 96) 112),(R u112 Z2483 112),(R Z7099 u101 101),(R u112 (R u96 Z813 96) 112)⟩,⟨(R u96 Z1232 96),Z3321,(R Z7641 u85 85),(R u96 Z1232 96)⟩,⟨(R u96 Z1604 96),Z3854,(R u96 Z1604 96),(R u96 Z1604 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z5 1),(R u96 Z1644 96),Z3870,(R u1 Z5 1)⟩,⟨Z320,(R u74 Z2166 74),(R (R Z6738 u34 34) u98 98),Z320⟩,⟨(R u50 Z896 50),(R u116 Z2671 116),Z7119,(R u50 Z896 50)⟩,⟨(R u96 Z1247 96),Z3327,(R (R (R (R Z7648 u34 34) u85 85) u98 98) u119 119),(R u96 Z1247 96)⟩⟩,⟨⟨(R u74 (R u65 Z69 65) 74),(R (R Z1791 u33 33) u51 51),Z4818,(R u74 (R u65 Z69 65) 74)⟩,⟨Z405,(R u48 Z2247 48),(R (R Z6841 u34 34) u98 98),Z405⟩,⟨(R (R Z962 u17 17) u51 51),(R u50 Z2963 50),(R (R Z7504 u85 85) u101 101),(R (R Z962 u17 17) u51 51)⟩,⟨Z1342,Z3506,(R (R Z7711 u101 101) u125 125),Z1342⟩⟩,⟨⟨(R u65 Z130 65),(R (R Z1950 u34 34) u54 54),(R Z6124 u85 85),(R u65 Z130 65)⟩,⟨(R u75 (R Z561 u73 73) 75),(R u112 Z2375 112),(R Z6951 u101 101),(R u75 (R Z561 u73 73) 75)⟩,⟨Z1036,(R (R Z3051 u115 115) u121 121),(R Z7531 u101 101),Z1036⟩,⟨(R u75 Z1403 75),Z3656,(R (R Z7752 u34 34) u98 98),(R u75 Z1403 75)⟩⟩,⟨⟨(R u1 Z213 1),(R u48 Z2050 48),(R Z6459 u85 85),(R u1 Z213 1)⟩,⟨Z724,(R u112 Z2472 112),(R (R Z7015 u101 101) u125 125),Z724⟩,⟨Z1164,(R (R Z3258 u119 119) u125 125),(R (R Z7590 u34 34) u98 98),Z1164⟩,⟨(R u32 Z1535 32),Z3759,(R u32 Z1535 32),(R u32 Z1535 32)⟩⟩⟩,⟨⟨⟨(R (R (R u1 Z18 1) u17 17) u33 33),(R u96 Z1649 96),Z3875,(R (R (R u1 Z18 1) u17 17) u33 33)⟩,⟨(R Z347 u69 69),Z2189,Z6795,(R Z347 u69 69)⟩,⟨(R u50 Z902 50),(R u116 (R (R Z2677 u114 114) u115 115) 116),(R (R (R Z7129 u34 34) u98 98) u101 101),(R u50 Z902 50)⟩,⟨(R (R Z1278 u17 17) u57 57),Z3352,(R (R Z7652 u85 85) u101 101),(R (R Z1278 u17 17) u57 57)⟩⟩,⟨⟨(R u1 Z100 1),Z1818,Z5107,(R u1 Z100 1)⟩,⟨(R u74 Z501 74),(R u112 Z2281 112),(R (R (R Z6847 u34 34) u98 98) u125 125),(R u74 Z501 74)⟩,⟨(R (R Z988 u81 81) u115 115),Z2991,(R (R Z7512 u34 34) u98 98),(R (R Z988 u81 81) u115 115)⟩,⟨(R u74 Z1350 74),Z3524,(R (R Z7734 u34 34) u98 98),(R u74 Z1350 74)⟩⟩,⟨⟨Z161,Z1977,(R Z6140 u101 101),Z161⟩,⟨(R u75 (R u74 Z594 74) 75),(R u112 Z2386 112),(R (R (R Z6972 u34 34) u85 85) u98 98),(R u75 (R u74 Z594 74) 75)⟩,⟨(R (R Z1068 u17 17) u53 53),Z3109,(R Z7539 u101 101),(R (R Z1068 u17 17) u53 53)⟩,⟨(R u96 Z1444 96),Z3668,(R (R (R (R Z7765 u34 34) u98 98) u119 119) u125 125),(R u96 Z1444 96)⟩⟩,⟨⟨Z266,(R u112 Z2071 112),(R (R (R Z6538 u34 34) u98 98) u101 101),Z266⟩,⟨(R u77 (R u75 Z763 75) 77),(R u112 Z2476 112),(R (R Z7085 u34 34) u98 98),(R u77 (R u75 Z763 75) 77)⟩,⟨(R Z1195 u85 85),(R u48 (R u32 Z3284 32) 48),(R (R (R Z7596 u34 34) u98 98) u125 125),(R Z1195 u85 85)⟩,⟨(R u96 Z1556 96),Z3821,(R u96 Z1556 96),(R u96 Z1556 96)⟩⟩⟩,⟨⟨⟨(R u1 Z36 1),(R u96 Z1654 96),Z4751,(R u1 Z36 1)⟩,⟨(R Z352 u69 69),(R u75 Z2224 75),(R (R Z6808 u34 34) u98 98),(R Z352 u69 69)⟩,⟨Z921,(R u118 Z2776 118),(R (R Z7135 u34 34) u98 98),Z921⟩,⟨(R (R (R Z1304 u73 73) u81 81) u121 121),Z3388,(R (R (R Z7693 u34 34) u98 98) u119 119),(R (R (R Z1304 u73 73) u81 81) u121 121)⟩⟩,⟨⟨(R u75 (R u65 Z116 65) 75),(R Z1866 u98 98),(R Z5982 u85 85),(R u75 (R u65 Z116 65) 75)⟩,⟨(R u74 (R Z508 u73 73) 74),Z2309,(R Z6860 u101 101),(R u74 (R Z508 u73 73) 74)⟩,⟨Z1017,(R (R Z2997 u114 114) u121 121),Z7520,Z1017⟩,⟨Z1360,Z3559,(R (R (R Z7740 u34 34) u98 98) u125 125),Z1360⟩⟩,⟨⟨Z188,Z1992,(R (R Z6412 u34 34) u98 98),Z188⟩,⟨(R u77 (R (R Z665 u69 69) u73 73) 77),(R u112 Z2428 112),(R (R Z6992 u34 34) u98 98),(R u77 (R (R Z665 u69 69) u73 73) 77)⟩,⟨(R u118 Z1137 118),(R (R Z3131 u53 53) u57 57),(R Z7567 u85 85),(R u118 Z1137 118)⟩,⟨(R u96 Z1458 96),Z3701,(R (R Z7775 u101 101) u125 125),(R u96 Z1458 96)⟩⟩,⟨⟨(R Z294 u69 69),(R (R Z2109 u33 33) u57 57),(R Z6570 u101 101),(R Z294 u69 69)⟩,⟨(R u48 (R u32 Z793 32) 48),(R u112 Z2480 112),(R Z7095 u85 85),(R u48 (R u32 Z793 32) 48)⟩,⟨(R (R Z1200 u85 85) u119 119),(R u112 (R u96 Z3310 96) 112),(R (R (R Z7633 u34 34) u85 85) u98 98),(R (R Z1200 u85 85) u119 119)⟩,⟨(R u96 Z1601 96),Z3825,(R u96 Z1601 96),(R u96 Z1601 96)⟩⟩⟩,⟨⟨⟨(R u74 (R u65 Z63 65) 74),Z1765,Z4775,(R u74 (R u65 Z63 65) 74)⟩,⟨Z382,(R u75 Z2233 75),(R (R Z6829 u34 34) u98 98),Z382⟩,⟨Z936,(R (R Z2813 u51 51) u53 53),Z7499,Z936⟩,⟨Z1316,Z3500,(R Z7697 u101 101),Z1316⟩⟩,⟨⟨(R u65 Z126 65),(R (R Z1897 u33 33) u53 53),(R (R Z6062 u34 34) u98 98),(R u65 Z126 65)⟩,⟨(R u75 Z547 75),(R (R Z2342 u101 101) u125 125),(R Z6893 u101 101),(R u75 Z547 75)⟩,⟨(R u116 Z1025 116),(R (R Z3046 u115 115) u121 121),(R (R Z7524 u34 34) u98 98),(R u116 Z1025 116)⟩,⟨(R u75 Z1398 75),Z3645,(R (R (R Z7746 u34 34) u98 98) u101 101),(R u75 Z1398 75)⟩⟩,⟨⟨(R u1 Z200 1),(R Z2025 u101 101),(R (R (R Z6453 u34 34) u85 85) u98 98),(R u1 Z200 1)⟩,⟨(R (R Z694 u10 10) u13 13),(R u112 Z2432 112),(R (R Z6998 u34 34) u98 98),(R (R Z694 u10 10) u13 13)⟩,⟨(R Z1142 u85 85),(R Z3207 u125 125),(R (R Z7578 u34 34) u98 98),(R Z1142 u85 85)⟩,⟨(R u77 Z1498 77),Z3708,(R u77 Z1498 77),(R u77 Z1498 77)⟩⟩,⟨⟨(R Z298 u69 69),(R (R (R Z2135 u73 73) u97 97) u121 121),(R (R Z6616 u101 101) u119 119),(R Z298 u69 69)⟩,⟨(R u112 (R u96 Z819 96) 112),(R u112 Z2484 112),(R Z7103 u119 119),(R u112 (R u96 Z819 96) 112)⟩,⟨(R u96 Z1235 96),Z3322,(R (R Z7642 u85 85) u125 125),(R u96 Z1235 96)⟩,⟨(R u96 Z1605 96),Z3855,(R u96 Z1605 96),(R u96 Z1605 96)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z8 1),(R u96 Z1645 96),Z3871,(R u1 Z8 1)⟩,⟨Z323,Z2168,Z6739,Z323⟩,⟨(R u50 Z898 50),(R u116 Z2674 116),(R Z7120 u101 101),(R u50 Z898 50)⟩,⟨Z1254,Z3328,(R (R (R Z7649 u34 34) u85 85) u98 98),Z1254⟩⟩,⟨⟨(R u1 Z89 1),(R (R Z1814 u97 97) u115 115),Z4868,(R u1 Z89 1)⟩,⟨(R u1 Z426 1),(R u48 Z2249 48),(R (R (R Z6844 u34 34) u98 98) u119 119),(R u1 Z426 1)⟩,⟨(R Z983 u81 81),(R u50 Z2964 50),(R (R Z7508 u85 85) u119 119),(R Z983 u81 81)⟩,⟨(R u74 Z1343 74),Z3519,(R Z7717 u125 125),(R u74 Z1343 74)⟩⟩,⟨⟨Z141,(R u118 Z1966 118),(R (R Z6130 u34 34) u98 98),Z141⟩,⟨(R u75 (R Z562 u73 73) 75),(R u112 Z2376 112),(R Z6955 u119 119),(R u75 (R Z562 u73 73) 75)⟩,⟨(R (R Z1064 u17 17) u53 53),(R u116 Z3080 116),(R Z7535 u119 119),(R (R Z1064 u17 17) u53 53)⟩,⟨(R u75 Z1405 75),Z3663,(R (R (R Z7753 u34 34) u98 98) u125 125),(R u75 Z1405 75)⟩⟩,⟨⟨Z247,(R u112 Z2058 112),(R (R Z6462 u85 85) u101 101),Z247⟩,⟨(R (R Z747 u11 11) u13 13),(R u112 Z2473 112),(R Z7018 u119 119),(R (R Z747 u11 11) u13 13)⟩,⟨Z1167,(R (R Z3261 u119 119) u125 125),(R (R (R Z7593 u34 34) u98 98) u119 119),Z1167⟩,⟨(R u96 Z1546 96),Z3760,(R u96 Z1546 96),(R u96 Z1546 96)⟩⟩⟩,⟨⟨⟨(R u65 Z19 65),(R u96 Z1650 96),Z3878,(R u65 Z19 65)⟩,⟨(R Z348 u69 69),Z2203,(R (R Z6796 u34 34) u98 98),(R Z348 u69 69)⟩,⟨(R u50 Z903 50),(R u116 (R (R Z2678 u114 114) u115 115) 116),(R (R Z7130 u34 34) u98 98),(R u50 Z903 50)⟩,⟨(R (R Z1279 u17 17) u57 57),Z3378,(R (R Z7688 u34 34) u98 98),(R (R Z1279 u17 17) u57 57)⟩⟩,⟨⟨(R u1 Z101 1),(R (R Z1839 u34 34) u52 52),Z5564,(R u1 Z101 1)⟩,⟨(R u74 Z503 74),(R u112 Z2287 112),(R Z6848 u101 101),(R u74 Z503 74)⟩,⟨Z989,(R (R Z2993 u114 114) u121 121),(R Z7514 u101 101),Z989⟩,⟨(R u74 Z1352 74),Z3525,(R (R (R Z7737 u34 34) u98 98) u119 119),(R u74 Z1352 74)⟩⟩,⟨⟨Z163,Z1981,(R Z6156 u119 119),Z163⟩,⟨(R u74 Z605 74),(R u48 Z2402 48),(R (R Z6974 u85 85) u101 101),(R u74 Z605 74)⟩,⟨Z1095,(R (R Z3126 u53 53) u57 57),(R (R Z7542 u101 101) u119 119),Z1095⟩,⟨(R u96 Z1450 96),Z3670,(R (R Z7766 u34 34) u98 98),(R u96 Z1450 96)⟩⟩,⟨⟨Z267,(R u112 Z2074 112),(R (R Z6541 u34 34) u98 98),Z267⟩,⟨(R u77 Z764 77),(R u112 Z2477 112),(R Z7087 u101 101),(R u77 Z764 77)⟩,⟨(R (R Z1196 u85 85) u119 119),(R u112 (R u96 Z3300 96) 112),(R Z7597 u101 101),(R (R Z1196 u85 85) u119 119)⟩,⟨(R u96 Z1558 96),Z3822,(R u96 Z1558 96),(R u96 Z1558 96)⟩⟩⟩,⟨⟨⟨(R u1 Z38 1),(R u96 Z1655 96),Z4754,(R u1 Z38 1)⟩,⟨Z353,(R u75 Z2228 75),Z6809,Z353⟩,⟨(R (R Z932 u81 81) u114 114),(R u118 (R Z2786 u114 114) 118),(R (R (R Z7136 u34 34) u98 98) u125 125),(R (R Z932 u81 81) u114 114)⟩,⟨(R (R (R Z1305 u73 73) u81 81) u121 121),Z3456,(R (R Z7694 u34 34) u98 98),(R (R (R Z1305 u73 73) u81 81) u121 121)⟩⟩,⟨⟨(R u65 Z117 65),(R Z1893 u33 33),(R Z5998 u101 101),(R u65 Z117 65)⟩,⟨(R u74 (R Z510 u73 73) 74),Z2312,Z6887,(R u74 (R Z510 u73 73) 74)⟩,⟨(R u116 Z1019 116),Z3018,(R Z7521 u125 125),(R u116 Z1019 116)⟩,⟨Z1375,Z3560,(R (R (R Z7741 u34 34) u98 98) u101 101),Z1375⟩⟩,⟨⟨Z190,Z1993,Z6414,Z190⟩,⟨(R u77 (R (R Z666 u69 69) u73 73) 77),(R u112 Z2429 112),(R (R (R Z6993 u34 34) u98 98) u101 101),(R u77 (R (R Z666 u69 69) u73 73) 77)⟩,⟨(R u118 Z1139 118),Z3158,(R (R (R Z7568 u34 34) u85 85) u98 98),(R u118 Z1139 118)⟩,⟨Z1466,Z3703,(R (R Z7799 u101 101) u119 119),Z1466⟩⟩,⟨⟨(R Z295 u69 69),Z2110,(R Z6572 u101 101),(R Z295 u69 69)⟩,⟨(R u48 (R u32 Z796 32) 48),(R u112 Z2481 112),(R (R Z7097 u34 34) u98 98),(R u48 (R u32 Z796 32) 48)⟩,⟨(R u32 Z1221 32),Z3319,(R Z7634 u85 85),(R u32 Z1221 32)⟩,⟨(R u96 Z1602 96),Z3829,(R u96 Z1602 96),(R u96 Z1602 96)⟩⟩⟩,⟨⟨⟨(R u65 Z64 65),Z1783,Z4799,(R u65 Z64 65)⟩,⟨Z391,(R u75 Z2235 75),(R Z6838 u125 125),Z391⟩,⟨Z941,Z2840,(R Z7500 u125 125),Z941⟩,⟨(R u74 Z1336 74),Z3501,(R Z7701 u119 119),(R u74 Z1336 74)⟩⟩,⟨⟨(R u65 Z127 65),Z1924,Z6066,(R u65 Z127 65)⟩,⟨(R u75 Z548 75),(R u48 Z2359 48),(R Z6947 u85 85),(R u75 Z548 75)⟩,⟨(R u116 Z1028 116),(R (R Z3047 u115 115) u121 121),(R (R (R Z7527 u34 34) u98 98) u119 119),(R u116 Z1028 116)⟩,⟨(R u75 Z1400 75),Z3647,(R (R (R (R Z7747 u34 34) u98 98) u101 101) u125 125),(R u75 Z1400 75)⟩⟩,⟨⟨(R u1 Z201 1),(R (R Z2026 u101 101) u119 119),(R (R (R Z6454 u34 34) u85 85) u98 98),(R u1 Z201 1)⟩,⟨(R u77 (R u74 Z702 74) 77),(R u112 Z2433 112),(R (R Z6999 u34 34) u98 98),(R u77 (R u74 Z702 74) 77)⟩,⟨Z1148,Z3211,Z7579,Z1148⟩,⟨(R u77 Z1504 77),Z3712,(R u77 Z1504 77),(R u77 Z1504 77)⟩⟩,⟨⟨Z300,Z2136,(R (R Z6721 u34 34) u98 98),Z300⟩,⟨(R u112 (R u96 Z822 96) 112),(R u112 Z2485 112),(R (R (R Z7108 u34 34) u85 85) u98 98),(R u112 (R u96 Z822 96) 112)⟩,⟨(R u96 Z1238 96),Z3323,(R (R (R Z7643 u34 34) u85 85) u98 98),(R u96 Z1238 96)⟩,⟨(R u96 Z1606 96),Z3861,(R u96 Z1606 96),(R u96 Z1606 96)⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p13070 ok13070)
